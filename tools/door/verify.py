#!/usr/bin/env python3
"""Verify a regular semi-seamless 3x3 piston door in vanilla Minecraft."""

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
from initial_data import plain_nbt
from judge import evaluate
from model import AIR, QUARTZ, TASK, Box, Build, RecorderLimit
from server import SHA1, VERSION, default_cache, prepare, record


EVIDENCE_VERSION = 3


def write_json(path, obj):
    path.write_text(json.dumps(obj, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def candidates(build, reference, search):
    if build.claim:
        box = build.claim
        if entity_box := reference.get("entity_box"):
            extent = Box.parse(entity_box)
            box = Box.around((box.lo, box.hi, extent.lo, extent.hi))
        boxes = [box]
        if raw_box := reference.get("raw_entity_box"):
            raw = Box.parse(raw_box)
            full = Box.around((box.lo, box.hi, raw.lo, raw.hi))
            if full != box:
                boxes.append(full)
        return boxes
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

    def initial_data(self, data):
        strings = list(dict.fromkeys(entry["nbt"] for group in ("blocks", "entities")
                                     for entry in data.get(group, []) if isinstance(entry, dict)
                                     and isinstance(entry.get("nbt"), str)))
        if not strings:
            return {}
        path = self.folder / "initial-nbt.json"
        if not self.replay:
            self.runtime = prepare(self.cache)
            decoded = subprocess.run(["java", "-Xmx256m", "-Dfile.encoding=UTF-8", "-cp", self.runtime[1],
                                      "rsharness.DoorNbt"], input=json.dumps(strings), capture_output=True,
                                     encoding="utf-8", cwd=self.folder)
            if decoded.returncode:
                raise ValueError("invalid native SNBT: " + decoded.stderr.strip())
            write_json(path, json.loads(decoded.stdout))
        self.fingerprint(path)
        return {raw: plain_nbt(tag) for raw, tag in zip(strings, json.loads(path.read_bytes()), strict=True)}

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


def cycle_and_idle(build, protocol, box, **settings):
    return {key: Experiment(build, protocol, box, idle=idle, resume=bool(idle), **settings)
            for key, idle in (("cycles", False), ("idle", True), ("opposite-idle", "opposite"))}


def adapter_result(observation):
    if not observation["passed"]:
        return {"status": "failed", "failure": observation["failure"]}
    return {"status": "passed", "elapsed_ticks": [p["elapsed_ticks"] for p in observation["phases"]
                                                  if p["input_tick"] is not None]}


def other_repeater_faces(build, protocol, box, name, runner):
    attempts, tests = {}, {}
    for side in ("north", "south", "east", "west"):
        if side == build.door.front:
            continue
        try:
            tests[side] = Experiment(build, protocol, box, remote="repeater", approach=side)
        except ValueError as exc:
            attempts[side] = {"status": "untested", "reason": str(exc)}
    results = runner.run({f"{name}-repeater-{side}": ex for side, ex in tests.items()}) if tests else {}
    for side in tests:
        attempts[side] = adapter_result(results[f"{name}-repeater-{side}"])
    return attempts


def observe_cycles(build, protocol, box, name, runner):
    observed = runner.run({name: Experiment(build, protocol, box)})[name]
    target = observed.get("test_through_depletion_cycles", 0)
    # Exercise as much of the predicted drawdown as fits this supplementary run.
    max_cycles = (12000 // (protocol.deadline + protocol.hold + 2) - 1) // 2
    cycles = min(target, max_cycles)
    if cycles > protocol.cycles:
        longer = Protocol(cycles, protocol.deadline, protocol.hold)
        label = name + "-through-depletion"
        extended = runner.run({label: Experiment(build, longer, box)})[label]
        extended["depletion_test"] = {"cycles": cycles, "projected_cycles": target,
                                      "initial_observations": observed.get("observations", [])}
        return extended
    return observed


def verify(build, protocol, runner, search):
    report = {"category": "semi seamless 3x3 piston door", "minecraft": VERSION,
              "server_sha1": SHA1, "protocol": asdict(protocol), "status": "failed",
              "evidence": "offline_replay" if runner.replay else "vanilla_run",
              "record_eligibility": "finite_test_only"}
    reference = observe_cycles(build, protocol, None, "reference", runner)
    report["reference"] = reference
    if not reference["passed"]:
        return report
    report["trials"] = []
    pending = set(candidates(build, reference, search))
    tested_boxes = set()

    def retry_entity_extent(results):
        # An enclosed run or idle period can move entities differently from the reference.
        extents = [Box.parse(rule["required_box"]) for run in results
                   if (rule := run.get("failure", {})).get("rule") == "entity_hitbox_outside"]
        if extents:
            larger = Box.around(p for extent in extents for p in (extent.lo, extent.hi))
            if larger not in tested_boxes:
                pending.add(larger)

    while pending:
        box = min(pending, key=lambda b: (b.report()["volume"], b.lo, b.hi))
        pending.remove(box)
        name = f"cavity-{len(tested_boxes)}"
        tested_boxes.add(box)
        trial = {"box": box.report()}
        report["trials"].append(trial)
        issue = placement_error(build, box)
        if issue:
            trial.update(passed=False, failure=issue)
            continue
        observed = observe_cycles(build, protocol, box, name, runner)
        trial.update(observed)
        if not observed["passed"]:
            retry_entity_extent((observed,))
            continue
        wait_ticks = 6001 if observed.get("loose_entity_at_rest") else 0
        checks = {k: Experiment(build, protocol, box, idle=state, resume=True, wait_ticks=wait_ticks)
                  for k, state in (("idle", True), ("opposite-idle", "opposite"))}
        adapters = {}
        for kind in ("dust", "repeater"):
            try:
                checks[kind] = Experiment(build, protocol, box, remote=kind)
            except ValueError as exc:
                adapters[kind] = {"status": "untested", "reason": str(exc)}
        results = runner.run({f"{name}-{k}": v for k, v in checks.items()})
        trial["no_input"] = results[f"{name}-idle"]
        trial["opposite_idle"] = results[f"{name}-opposite-idle"]
        if not trial["no_input"]["passed"] or not trial["opposite_idle"]["passed"]:
            trial["passed"] = False
            retry_entity_extent((trial["no_input"], trial["opposite_idle"]))
            continue
        stable_runs = (observed, trial["no_input"], trial["opposite_idle"])
        timing_sensitive = False
        active_ai = set().union(*(v.get("active_mob_ai", []) for v in stable_runs))
        if active_ai:
            controls = cycle_and_idle(build, protocol, box, disable_mob_ai=True, wait_ticks=wait_ticks)
            probes = runner.run({f"{name}-without-ai-{k}": ex for k, ex in controls.items()})
            trial["without_mob_ai"] = {k: probes[f"{name}-without-ai-{k}"] for k in controls}
            timing_sensitive = any(not v["passed"] for v in trial["without_mob_ai"].values())
        if any(v.get("randomly_ticking_blocks") for v in stable_runs):
            controls = cycle_and_idle(build, protocol, box, random_tick_speed=0, wait_ticks=wait_ticks)
            probes = runner.run({f"{name}-without-random-ticks-{k}": ex for k, ex in controls.items()})
            trial["without_random_ticks"] = {k: probes[f"{name}-without-random-ticks-{k}"] for k in controls}
            timing_sensitive |= any(not v["passed"] for v in trial["without_random_ticks"].values())
        if timing_sensitive:
            timings = {f"{name}-delay-{delay}": Experiment(build, protocol, box, use_delay=delay)
                       for delay in (31, 79)}
            trial["normal_timing"] = runner.run(timings)
            if any(not v["passed"] for v in trial["normal_timing"].values()):
                retry_entity_extent(trial["normal_timing"].values())
                trial.update(passed=False, failure={"rule": "input_timing_dependence"})
                continue
        sources = sorted({tuple(p) for v in stable_runs for p in v.get("visit_sources", [])})
        if sources:
            dwell = max(wait_ticks, protocol.deadline + protocol.hold + 24 * len(sources) + 40)
            visits = {f"{name}-visitor-{state}": Experiment(build, protocol, box, idle=state,
                     resume=True, wait_ticks=dwell, visit_sources=sources) for state in (True, "opposite")}
            trial["passage_visitor"] = runner.run(visits)
            if any(not v["passed"] for v in trial["passage_visitor"].values()):
                retry_entity_extent(trial["passage_visitor"].values())
                trial.update(passed=False, failure={"rule": "passage_visitor_disturbance"})
                continue
        if any(v.get("exposed_daylight_detectors") for v in stable_runs):
            daylight_checks = {f"{time}-{kind}": ex for time in (0, 12000, 18000) for kind, ex in
                               cycle_and_idle(build, protocol, box, day_time=time, wait_ticks=wait_ticks).items()}
            daylight_results = runner.run({f"{name}-day-{k}": ex for k, ex in daylight_checks.items()})
            trial["daylight"] = {k: daylight_results[f"{name}-day-{k}"] for k in daylight_checks}
            if any(not v["passed"] for v in trial["daylight"].values()):
                retry_entity_extent(trial["daylight"].values())
                trial.update(passed=False, failure={"rule": "time_of_day_dependence"})
                continue
        tested = [k for k in ("dust", "repeater") if k in checks]
        for kind in tested:
            adapters[kind] = adapter_result(results[f"{name}-{kind}"])
        if build.outward in ("up", "down") and adapters["repeater"]["status"] != "passed":
            approaches = {build.door.front: adapters["repeater"],
                          **other_repeater_faces(build, protocol, box, name, runner)}
            best = next((v for v in approaches.values() if v["status"] == "passed"), adapters["repeater"])
            adapters["repeater"] = dict(best, approaches=approaches)
        statuses = {v["status"] for v in adapters.values()}
        bonus = "bonus" if "passed" in statuses else "input_bug" if "failed" in statuses else "untested"
        report.update(status="passed", contained_box=box.report(), open_layout=observed["open_layout"],
                      open_wiring=observed["open_wiring"], swept_wiring=observed["swept_wiring"],
                      alternative_input={"status": bonus, "adapters": adapters},
                      record_repeater_input=adapters["repeater"]["status"])
        return report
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
            if previous.get("evidence_version") != EVIDENCE_VERSION:
                raise ValueError("evidence version mismatch: use the recorder that produced this bundle "
                                 "for offline replay, or record the submission with this version")
            if fingerprint != previous["submission_sha256"]:
                raise ValueError("submission bytes do not match the recorded input")
            protocol = Protocol(**previous["protocol"])
            search = previous["search"]
            expected_hashes = previous["artifacts_sha256"]
        data = json.loads(raw)
        if not isinstance(data, dict):
            raise ValueError("expected a submission object")
        with tempfile.TemporaryDirectory(prefix="redstone-door-") as temp:
            runner = Runner(args.cache, args.replay or bundle or Path(temp), bool(args.replay), expected_hashes)
            build = Build(data, runner.initial_data(data))
            if not args.replay:
                protocol = protocol.for_build(build)
            result = verify(build, protocol, runner, search)
            if bundle or args.replay:
                result["evidence_version"] = EVIDENCE_VERSION
                result["artifacts_sha256"] = runner.hashes
        result.update(submission_sha256=fingerprint, search=search)
        if args.replay:
            recorded = dict(previous, evidence="offline_replay")
            if json.loads(json.dumps(result)) != recorded:
                raise ValueError("recorded verdict differs from the verdict recomputed from its traces")
    except RecorderLimit as exc:
        result = {"status": "resource_limit", "reason": str(exc)}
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
