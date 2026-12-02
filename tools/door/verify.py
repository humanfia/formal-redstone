#!/usr/bin/env python3
"""Verify a Redstone Bench submission as a smallest semi seamless 3x3 piston door."""

import argparse
from dataclasses import asdict
import hashlib
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from experiment import Experiment, Protocol
from judge import SURROUND_REVIEW, evaluate
from model import AIR, QUARTZ, TASK, Box, Build, Review
from server import SHA1, VERSION, default_cache, prepare, record


def write_json(path, obj):
    path.write_text(json.dumps(obj, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def candidates(build, reference, search):
    if build.claim:
        return [build.claim]
    box = Box.parse(reference["candidate_box"])
    hitboxes = Box.parse(reference.get("with_entity_hitboxes", reference["candidate_box"]))
    if not search:
        return list(dict.fromkeys((box, hitboxes)))
    boxes = {hitboxes}
    for sides in product(range(2), repeat=6):
        lo = tuple(v - n for v, n in zip(box.lo, sides[:3]))
        hi = tuple(v + n for v, n in zip(box.hi, sides[3:]))
        boxes.add(Box(lo, hi))
    return sorted(boxes, key=lambda b: (b.report()["volume"], b.lo, b.hi))


def placement_error(build, box):
    if not box.contains(build.support):
        return {"rule": "input_block_outside", "pos": build.support}
    for p, state in build.cells.items():
        if p == build.input or box.contains(p) or state == AIR:
            continue
        if build.door.in_passage(p) or (build.door.in_wall(p) and state == QUARTZ):
            continue
        return {"rule": "initial_wiring_outside", "pos": p, "actual": state}
    return None


class Runner:
    def __init__(self, cache, folder, replay, expected_hashes=None):
        self.cache = cache.resolve()
        self.folder = folder.resolve()
        self.replay = replay
        self.runtime = None
        self.expected_hashes = expected_hashes or {}
        self.hashes = {}

    def fingerprint(self, path):
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        if self.replay and self.expected_hashes.get(path.name) != digest:
            raise ValueError(f"evidence SHA-256 mismatch: {path.name}")
        self.hashes[path.name] = digest

    def run(self, experiments):
        jobs = []
        for name, ex in experiments.items():
            scenario = ex.scenario(name)
            source = self.folder / f"{name}.scenario.json"
            trace = self.folder / f"{name}.trace.json"
            if self.replay:
                expected = json.loads(json.dumps(scenario))
                if json.loads(source.read_text(encoding="utf-8")) != expected:
                    raise ValueError(f"recorded scenario differs from the generated scenario: {name}")
            else:
                write_json(source, scenario)
            self.fingerprint(source)
            jobs.append((source, trace))
        errors = {}
        if not self.replay:
            if self.runtime is None:
                self.runtime = prepare(self.cache)
            errors = record(self.runtime, jobs, self.folder)
        results = {}
        for (name, ex), (source, path) in zip(experiments.items(), jobs):
            diagnostic = self.folder / f"{name}.failure.json"
            if source in errors:
                write_json(diagnostic, {"rule": "server_scenario", "detail": errors[source]})
            if diagnostic.exists():
                self.fingerprint(diagnostic)
                results[name] = {"passed": False, "failure": json.loads(diagnostic.read_bytes())}
                continue
            self.fingerprint(path)
            trace = json.loads(path.read_bytes())
            if trace["scenario"] != name:
                raise ValueError(f"wrong scenario in {path}")
            results[name] = evaluate(ex, trace)
        return results


def verify(build, protocol, runner, search):
    report = {"category": "smallest semi seamless 3x3 piston door", "minecraft": VERSION,
              "server_sha1": SHA1, "protocol": asdict(protocol), "status": "failed",
              "evidence": "offline_replay" if runner.replay else "vanilla_run",
              "survival_evidence": build.evidence, "record_eligibility": "finite_test_only"}
    reference = runner.run({"reference": Experiment(build, protocol)})["reference"]
    report["reference"] = reference
    if not reference["passed"]:
        return report
    report["trials"] = []
    pending = None
    for index, box in enumerate(candidates(build, reference, search)):
        name = f"cavity-{index}"
        trial = {"box": box.report()}
        report["trials"].append(trial)
        issue = placement_error(build, box)
        if issue:
            trial.update(passed=False, failure=issue)
            continue
        direct = Experiment(build, protocol, box)
        observed = runner.run({name: direct})[name]
        trial.update(observed)
        if not observed["passed"]:
            continue
        checks = {"idle": Experiment(build, protocol, box, idle=True)}
        adapters = {}
        for kind in ("dust", "repeater"):
            try:
                checks[kind] = Experiment(build, protocol, box, remote=kind)
            except ValueError as exc:
                adapters[kind] = {"status": "untested", "reason": str(exc)}
        results = runner.run({f"{name}-{k}": v for k, v in checks.items()})
        trial["no_input"] = results[f"{name}-idle"]
        if not trial["no_input"]["passed"]:
            trial["passed"] = False
            continue
        review = set(observed["review"]) | set(trial["no_input"].get("review", []))
        active_ai = set(observed.get("active_mob_ai", [])) | set(trial["no_input"].get("active_mob_ai", []))
        if active_ai:
            controls = {"cycles": Experiment(build, protocol, box, disable_mob_ai=True),
                        "idle": Experiment(build, protocol, box, idle=True, disable_mob_ai=True)}
            probes = runner.run({f"{name}-without-ai-{k}": ex for k, ex in controls.items()})
            trial["without_mob_ai"] = {k: probes[f"{name}-without-ai-{k}"] for k in controls}
            if any(not v["passed"] or v.get("active_mob_ai") for v in trial["without_mob_ai"].values()):
                review.add("verify reliability of the mob AI used by the door: " + ", ".join(sorted(active_ai)))
        tested = [k for k in ("dust", "repeater") if k in checks]
        for kind in tested:
            observation = results[f"{name}-{kind}"]
            if observation["passed"]:
                adapters[kind] = {"status": "passed",
                                  "elapsed_ticks": [p["elapsed_ticks"] for p in observation["phases"]
                                                    if p["input_tick"] is not None]}
            else:
                adapters[kind] = {"status": "failed", "failure": observation["failure"]}
        bonus = "untested"
        if tested:
            bonus = "bonus" if any(adapters[k]["status"] == "passed" for k in tested) else "input_bug"
        result = dict(status="passed", contained_box=box.report(), open_layout=observed["open_layout"],
                      open_wiring=observed["open_wiring"], swept_wiring=observed["swept_wiring"],
                      alternative_input={"status": bonus, "adapters": adapters}, review=sorted(review))
        if not build.claim and not build.review and SURROUND_REVIEW in review:
            # A tight box may need the placement exception; a larger box can score outright.
            if pending is None:
                pending = result
            continue
        if not review or pending is None:
            report.update(result)
            return report
    if pending:
        report.update(pending)
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("submission", type=Path)
    parser.add_argument("--cycles", type=int, default=TASK["cycles"])
    parser.add_argument("--deadline", type=int, default=TASK["timeout_ticks"], help="game ticks per transition")
    parser.add_argument("--hold", type=int, default=40, help="consecutive endpoint ticks")
    parser.add_argument("--cache", type=Path, default=default_cache(), help="26.3 server.jar and compiled recorder")
    parser.add_argument("--search", action="store_true", help="also try one extra cell on each combination of cavity faces, in volume order")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--evidence", type=Path, help="create a new directory for the submission, scenarios, traces and verdict")
    group.add_argument("--replay", type=Path, help="rescore a local evidence directory using its recorded protocol")
    args = parser.parse_args(argv)
    bundle = None
    try:
        raw = args.submission.read_bytes()
        fingerprint = hashlib.sha256(raw).hexdigest()
        if args.evidence:
            args.evidence.mkdir(parents=True, exist_ok=False)
            bundle = args.evidence
            (bundle / "submission.json").write_bytes(raw)
        protocol = Protocol(args.cycles, args.deadline, args.hold)
        search = args.search
        expected_hashes = {}
        if args.replay:
            previous = json.loads((args.replay / "verdict.json").read_bytes())
            if fingerprint != previous["submission_sha256"]:
                raise ValueError("submission bytes do not match the recorded input")
            protocol = Protocol(**previous["protocol"])
            search = previous["search"]
            expected_hashes = previous["artifacts_sha256"]
        build = Build(json.loads(raw))
        with tempfile.TemporaryDirectory(prefix="redstone-door-") as temp:
            runner = Runner(args.cache, args.replay or bundle or Path(temp), bool(args.replay), expected_hashes)
            result = verify(build, protocol, runner, search)
            if bundle or args.replay:
                result["artifacts_sha256"] = runner.hashes
        result.update(submission_sha256=fingerprint, search=search)
        if args.replay:
            recorded = dict(previous, evidence="offline_replay")
            if json.loads(json.dumps(result)) != recorded:
                raise ValueError("recorded verdict differs from the verdict recomputed from its traces")
    except Review as exc:
        result = {"status": "needs_review", "reason": str(exc)}
    except (KeyError, TypeError, ValueError) as exc:
        result = {"status": "invalid", "reason": str(exc)}
    except (OSError, RuntimeError, subprocess.SubprocessError) as exc:
        result = {"status": "error", "reason": str(exc)}
    if bundle:
        write_json(bundle / "verdict.json", result)
    print(json.dumps(result, indent=2, ensure_ascii=True))
    return {"passed": 0, "failed": 1}.get(result["status"], 2)


if __name__ == "__main__":
    sys.exit(main())
