#!/usr/bin/env python3
"""Runs the scenarios recorded from the real server through the Lean model, and sums up.

    python3 conformance/driver/driver.py [options] [scenario.json | directory]...

Without paths it runs every scenario under conformance/data/scenarios (or under scenarios of the
directory CONFORMANCE_DATA names, relative to the root of the repository). It calls the runner
(conformance/runner/.lake/build/bin/runner; build it with `cd conformance/runner && lake build`)
on batches of scenarios in parallel processes, and prints:

* `FAIL <path>: ...` for every scenario whose outcome is not the expected one, with the first
  differences, or that could not be run;
* last, `K of N scenarios agree with the server (M of them leave the subset, as expected)`.

A scenario is expected to pass: the model agrees with every frame of its trace. A scenario that
says `"expect": "outOfSubset"` checks that the model refuses to answer where the game does
something the subset does not reproduce (`formal/Redstone/DESIGN.md`, §1.2): it agrees when the
runner reports `outOfSubset`. A scenario that leaves the subset without saying so fails, and so
does one that says so and passes.

With `--allow-out-of-subset`, a scenario that leaves the subset without saying so is accepted
too: only a scenario that diverges, one that cannot be run, and one that says
`"expect": "outOfSubset"` and passes fail. The summary line then also counts the scenarios that
left the subset unexpectedly. This is for CI while the components of the model are being
completed.

The exit code is 0 when every scenario has its expected (or, with `--allow-out-of-subset`, an
accepted) outcome, 1 otherwise, and 2 when the runner cannot be run.

Options:

  -j N             processes at once (default: the number of processors)
  --runner PATH    the runner executable
  --max-diffs N    the differences shown for a failing scenario (default 8)
  --json FILE      also write every result to FILE, as {"results": [...]}, one result per
                   scenario as the runner prints it, with the expected status added
  --allow-out-of-subset
                   accept a scenario that leaves the subset although it expects to pass

The standard library only; `python3 -I` runs it.
"""
import argparse
import concurrent.futures
import json
import os
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
RUNNER = ROOT / "conformance" / "runner" / ".lake" / "build" / "bin" / "runner"
DATA = ROOT / os.environ.get("CONFORMANCE_DATA", "conformance/data")
SCENARIOS = DATA / "scenarios"


class RunnerError(Exception):
    pass


def discover(paths):
    """The scenario files under the paths, in the order of their paths within each argument."""
    out = []
    for p in paths:
        p = pathlib.Path(p)
        if p.is_dir():
            out.extend(sorted(q for q in p.rglob("*.json") if q.is_file()))
        elif p.is_file() and p.suffix == ".json":
            out.append(p)
        elif p.is_file():
            raise RunnerError(f"not a scenario (a .json file): {p}")
        else:
            raise RunnerError(f"no such file or directory: {p}")
    return out


def shown(path):
    """A path as the runner is given it: relative to the root of the repository when it is
    inside it (the runner finds the trace by the component `scenarios` of the path, which the
    path of the repository itself should not take part in), absolute otherwise."""
    path = path.resolve()
    try:
        return str(path.relative_to(ROOT))
    except ValueError:
        return str(path)


def run_runner(runner, args):
    proc = subprocess.run([str(runner), *args], cwd=ROOT, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RunnerError(f"{runner} {' '.join(args[:3])}{' ...' if len(args) > 3 else ''} "
                          f"exited with {proc.returncode}: {proc.stderr.strip()}")
    return [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]


def run_batch(runner, max_diffs, batch):
    results = run_runner(runner, ["--max-diffs", str(max_diffs), *batch])
    if len(results) != len(batch):
        raise RunnerError(f"the runner gave {len(results)} results for {len(batch)} scenarios")
    return results


def expected_status(path):
    """The outcome a scenario expects: `pass`, or `outOfSubset` if it says so."""
    p = pathlib.Path(path)
    if not p.is_absolute():
        p = ROOT / p
    try:
        with open(p) as f:
            return json.load(f).get("expect", "pass")
    except (OSError, ValueError):
        return "pass"


def describe(d):
    where = ""
    if d.get("pos") is not None:
        where = " at ({}, {}, {})".format(*d["pos"])
    elif d.get("entity") is not None:
        where = f" {d['entity']}"
    return f"{d['field']}{where}: expected {d['expected']}, got {d['got']}"


def failure_lines(r):
    status = r["status"]
    if status == "error":
        return [f"FAIL {r['scenario']}: {r['error']}"]
    if status == "outOfSubset":
        return [f"FAIL {r['scenario']}: leaves the subset at tick {r['tick']}"]
    if status == "pass":
        return [f"FAIL {r['scenario']}: agrees with the server, but should leave the subset"]
    else:
        head = f"FAIL {r['scenario']}: first difference at tick {r['tick']}"
    lines = [head] + [f"  {describe(d)}" for d in r["divergences"]]
    more = r["totalDivergences"] - len(r["divergences"])
    if more > 0:
        lines.append(f"  ... and {more} more")
    return lines


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("paths", nargs="*")
    ap.add_argument("-j", "--jobs", type=int, default=os.cpu_count() or 1)
    ap.add_argument("--runner", default=str(RUNNER))
    ap.add_argument("--max-diffs", type=int, default=8)
    ap.add_argument("--json", dest="json_out")
    ap.add_argument("--allow-out-of-subset", action="store_true")
    a = ap.parse_args(argv)

    runner = pathlib.Path(a.runner)
    if not os.access(runner, os.X_OK):
        print(f"no runner at {runner}: build it with `cd conformance/runner && lake build`",
              file=sys.stderr)
        return 2
    try:
        files = discover(a.paths or [SCENARIOS])
    except RunnerError as e:
        print(e, file=sys.stderr)
        return 2
    if not files:
        print("no scenarios found", file=sys.stderr)
        return 2
    names = [shown(f) for f in files]
    jobs = max(1, a.jobs)
    size = max(1, min(200, -(-len(names) // (jobs * 4))))
    batches = [names[i:i + size] for i in range(0, len(names), size)]

    results = [None] * len(batches)
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            futures = {pool.submit(run_batch, runner, a.max_diffs, b): i
                       for i, b in enumerate(batches)}
            for fut in concurrent.futures.as_completed(futures):
                results[futures[fut]] = fut.result()
    except RunnerError as e:
        print(e, file=sys.stderr)
        return 2
    results = [r for batch in results for r in batch]

    for r in results:
        r["expect"] = expected_status(r["scenario"])
    agree = [r for r in results if r["status"] == r["expect"]]
    refused = [r for r in agree if r["status"] == "outOfSubset"]
    unexpected = [r for r in results if r["status"] == "outOfSubset" and r["expect"] == "pass"]

    def accepted(r):
        return r["status"] == r["expect"] or (
            a.allow_out_of_subset and r["status"] == "outOfSubset" and r["expect"] == "pass")
    if a.json_out:
        with open(a.json_out, "w") as f:
            json.dump({"results": results}, f, indent=1)
            f.write("\n")
    for r in results:
        if not accepted(r):
            print("\n".join(failure_lines(r)))
    summary = (f"{len(agree)} of {len(results)} scenarios agree with the server "
               f"({len(refused)} of them leave the subset, as expected)")
    if a.allow_out_of_subset:
        summary += f"; {len(unexpected)} more leave the subset unexpectedly (allowed)"
    print(summary)
    return 0 if all(accepted(r) for r in results) else 1

if __name__ == "__main__":
    sys.exit(main())
