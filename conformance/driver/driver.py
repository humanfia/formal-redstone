#!/usr/bin/env python3
"""Runs the scenarios recorded from the real server through the Lean model, and sums up.

    python3 conformance/driver/driver.py [options] [scenario.json | directory]...

Without paths it runs every scenario under conformance/data/scenarios (or under scenarios of the
directory CONFORMANCE_DATA names, relative to the root of the repository). It calls the runner
(conformance/runner/.lake/build/bin/runner; build it with `cd conformance/runner && lake build`)
on batches of scenarios in parallel processes, and prints:

* `FAIL <path>: ...` for every scenario on which the model differs from the server, with the
  first differences, or that could not be run;
* `container signal: N of M cases agree with Float32`, the self-check of the runner
  (`runner --self-check`);
* last, `K of N scenarios agree with the server`.

The exit code is 0 when every scenario agrees and the self-check is clean, 1 otherwise, and 2
when the runner cannot be run.

Options:

  -j N             processes at once (default: the number of processors)
  --runner PATH    the runner executable
  --max-diffs N    the differences shown for a failing scenario (default 8)
  --json FILE      also write every result to FILE, as {"selfCheck": ..., "results": [...]},
                   one result per scenario as the runner prints it
  --pending        run the scenarios on which the model and the server are known to disagree
                   (conformance/data/pending/scenarios, unless paths are given) and list those
                   that agree now; the exit code is then 0 whatever they do
  --no-self-check  leave out the self-check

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
PENDING = DATA / "pending" / "scenarios"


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
    if status == "overflow":
        head = (f"FAIL {r['scenario']}: the model reached one of its bounds (Level.overflow) "
                f"at tick {r['tick']}")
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
    ap.add_argument("--pending", action="store_true")
    ap.add_argument("--no-self-check", action="store_true")
    a = ap.parse_args(argv)

    runner = pathlib.Path(a.runner)
    if not os.access(runner, os.X_OK):
        print(f"no runner at {runner}: build it with `cd conformance/runner && lake build`",
              file=sys.stderr)
        return 2
    try:
        files = discover(a.paths or [PENDING if a.pending else SCENARIOS])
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
    self_check = not a.pending and not a.no_self_check

    results = [None] * len(batches)
    check = None
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            check_future = pool.submit(run_runner, runner, ["--self-check"]) if self_check else None
            futures = {pool.submit(run_batch, runner, a.max_diffs, b): i
                       for i, b in enumerate(batches)}
            for fut in concurrent.futures.as_completed(futures):
                results[futures[fut]] = fut.result()
            if check_future is not None:
                check = check_future.result()[0]
    except RunnerError as e:
        print(e, file=sys.stderr)
        return 2
    results = [r for batch in results for r in batch]

    passed = [r for r in results if r["status"] == "pass"]
    if a.json_out:
        with open(a.json_out, "w") as f:
            json.dump({"selfCheck": check, "results": results}, f, indent=1)
            f.write("\n")
    if a.pending:
        for r in passed:
            print(f"agrees now: {r['scenario']}")
        print(f"{len(passed)} of {len(results)} pending scenarios agree with the server")
        return 0
    for r in results:
        if r["status"] != "pass":
            print("\n".join(failure_lines(r)))
    bad = []
    if check is not None:
        bad = check["bad"]
        for b in bad[:8]:
            print(f"FAIL container signal: {b}")
        print(f"container signal: {check['cases'] - len(bad)} of {check['cases']} cases "
              "agree with Float32")
    print(f"{len(passed)} of {len(results)} scenarios agree with the server")
    return 0 if len(passed) == len(results) and not bad else 1


if __name__ == "__main__":
    sys.exit(main())
