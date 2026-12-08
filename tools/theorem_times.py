#!/usr/bin/env python3
"""Measures what every proof file costs to check, and writes docs/theorem-build-times.md.

A proof file is a tracked `.lean` file under `Redstone/Props/Theorems`, `Redstone/Props/Lemmas`,
`Redstone/Defs/Spec`, `Redstone/Props/Problems` or `Redstone/Props/Proof`. Each one is checked by a `lean` process of its
own, with the options of `lakefile.toml` and the profiler on, and nothing is written to the
build directory. So every import must be built already: run `lake build` first.

    lake build
    python3 tools/theorem_times.py measure --jobs 8 --out .lake/logs/times.jsonl
    python3 tools/theorem_times.py table .lake/logs/times.jsonl --into docs/theorem-build-times.md

    # only some files (paths or prefixes of paths):
    python3 tools/theorem_times.py measure --out x.jsonl Redstone/Props/Theorems/Memory

    # a table with the numbers of an earlier measurement next to the new ones:
    python3 tools/theorem_times.py table new.jsonl --before old.jsonl

    # the proof files in three groups of about equal cost, for the proof jobs of CI:
    python3 tools/theorem_times.py shard --of 3            # a summary
    python3 tools/theorem_times.py shard --of 3 --index 0  # the modules of the first group

What is measured, per file:

* `cpu`: user plus system time of the `lean` process, in seconds. It includes loading the
  imports (2 to 4 s) and elaboration.
* `kernel`: the profiler's cumulative `type checking` time, the time the kernel spent. For a
  file of `checkpoints` this is the evaluation of the game ticks.
* `rss`: the peak resident memory of the process (`ru_maxrss`), in MB.
* `wall`: wall time, in seconds; on a shared file system it varies with the node's cache.

`--jobs N` checks N files at a time. The kernel is single-threaded for these files
(`set_option Elab.async false`), so N files on N idle cores disturb each other little, but
for numbers to quote use a quiet allocation with more cores than jobs. On the cluster this
goes through Slurm like every build:

    srun -p cpu -c 32 --mem 120G python3 tools/theorem_times.py measure --jobs 12 --out ...

A file that fails is reported with `ok: false` and makes `measure` exit with status 1.
"""
import argparse
import concurrent.futures
import json
import os
import re
import resource
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DIRS = ["Redstone/Props/Theorems", "Redstone/Props/Lemmas", "Redstone/Defs/Spec", "Redstone/Props/Problems",
        "Redstone/Props/Proof"]
# The `[leanOptions]` of lakefile.toml.
LEAN_OPTIONS = [
    "-Dpp.unicode.fun=true",
    "-DrelaxedAutoImplicit=false",
    "-Dweak.linter.mathlibStandardSet=true",
    "-Dweak.linter.style.header=false",
    "-DmaxSynthPendingDepth=3",
]
UNITS = {"ms": 1e-3, "s": 1.0, "us": 1e-6, "µs": 1e-6, "μs": 1e-6, "ns": 1e-9}


def proof_files(selection):
    out = subprocess.run(["git", "ls-files", "--"] + [d + "/*.lean" for d in DIRS] ,
                         cwd=ROOT, check=True, capture_output=True, text=True).stdout
    files = sorted(f for f in out.splitlines() if f)
    if selection:
        files = [f for f in files if any(f == s or f.startswith(s.rstrip("/") + "/")
                                         or f.startswith(s) for s in selection)]
    return files


def lean_env():
    """The environment `lake env` gives a command, read once."""
    out = subprocess.run(["lake", "env", "env", "-0"], cwd=ROOT, check=True,
                         capture_output=True).stdout
    env = {}
    for item in out.split(b"\0"):
        if b"=" in item:
            key, value = item.split(b"=", 1)
            env[key.decode()] = value.decode(errors="replace")
    return env


def kernel_seconds(output):
    """The cumulative `type checking` time of the profiler, or None."""
    found = None
    for match in re.finditer(r"^\s*type checking\s+([0-9.]+)\s*([a-zµμ]+)\s*$", output, re.M):
        found = float(match.group(1)) * UNITS.get(match.group(2), 1.0)
    return found


def measure_one(path, env_json):
    """Runs in a process of its own, so that `RUSAGE_CHILDREN` is this one `lean`."""
    env = json.loads(env_json)
    start = time.time()
    done = subprocess.run(["lean", "-Dprofiler=true"] + LEAN_OPTIONS + [path], cwd=ROOT, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                          errors="replace")
    wall = time.time() - start
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    errors = [line for line in done.stdout.splitlines() if ": error" in line][:5]
    print(json.dumps({
        "file": path,
        "ok": done.returncode == 0,
        "cpu": round(usage.ru_utime + usage.ru_stime, 1),
        "kernel": kernel_seconds(done.stdout),
        "rss": round(usage.ru_maxrss / 1024),
        "wall": round(wall, 1),
        "errors": errors,
    }))


def spawn(path, env_json):
    done = subprocess.run([sys.executable, os.path.abspath(__file__), "one", path],
                          input=env_json, capture_output=True, text=True)
    try:
        return json.loads(done.stdout.strip().splitlines()[-1])
    except (IndexError, ValueError):
        return {"file": path, "ok": False, "cpu": 0, "kernel": None, "rss": 0, "wall": 0,
                "errors": [done.stderr[-500:]]}


def cmd_measure(args):
    files = proof_files(args.files)
    env_json = json.dumps(lean_env())
    failed = 0
    with open(args.out, "a" if args.append else "w") as out, \
            concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for row in pool.map(lambda f: spawn(f, env_json), files):
            failed += not row["ok"]
            out.write(json.dumps(row) + "\n")
            out.flush()
            print(f"{row['cpu']:8.1f} s {row['rss']:6d} MB  {'ok  ' if row['ok'] else 'FAIL'} "
                  f"{row['file']}", flush=True)
    return 1 if failed else 0


def read_rows(path):
    rows = {}
    with open(path) as handle:
        for line in handle:
            if line.strip():
                row = json.loads(line)
                rows[row["file"]] = row      # a later line replaces an earlier one
    return rows


def gb(mb):
    return f"{mb / 1024:.1f}"


def short(path):
    return path[len("Redstone/"):-len(".lean")]


def cmd_table(args):
    rows = read_rows(args.rows)
    before = read_rows(args.before) if args.before else {}
    order = sorted(rows.values(), key=lambda r: -r["cpu"])
    total = sum(r["cpu"] for r in order)
    kernel = sum(r["kernel"] or 0 for r in order)
    lines = []
    put = lines.append
    put(f"| Files | {len(order)} |")
    put("|---|---|")
    put(f"| CPU time of all files | {total:.0f} s ({total / 60:.0f} min) |")
    put(f"| of which kernel (`type checking`) | {kernel:.0f} s |")
    put(f"| Slowest file | {order[0]['cpu']:.0f} s (`{short(order[0]['file'])}`) |")
    worst = max(order, key=lambda r: r["rss"])
    put(f"| Largest file | {gb(worst['rss'])} GB (`{short(worst['file'])}`) |")
    put(f"| Files above 180 s | {sum(r['cpu'] > 180 for r in order)} |")
    put(f"| Files above 8 GB | {sum(r['rss'] > 8 * 1024 for r in order)} |")
    if before:
        common = [f for f in rows if f in before]
        gone = sorted(f for f in before if f not in rows)
        new = sorted(f for f in rows if f not in before)
        b_total = sum(r["cpu"] for r in before.values())
        b_kernel = sum(r["kernel"] or 0 for r in before.values())
        put(f"| Before: files, CPU time, kernel | {len(before)}, {b_total:.0f} s "
            f"({b_total / 60:.0f} min), {b_kernel:.0f} s |")
        put(f"| Before: slowest, largest | {max(r['cpu'] for r in before.values()):.0f} s, "
            f"{gb(max(r['rss'] for r in before.values()))} GB |")
        put(f"| Files in both measurements | {len(common)} |")
        if gone:
            put("| Files only in the measurement before | " + ", ".join(f"`{short(f)}`" for f in gone) + " |")
        if new:
            put("| Files only in this measurement | " + ", ".join(f"`{short(f)}`" for f in new) + " |")
    put("")
    head = "| File | CPU (s) | Kernel (s) | Peak memory (GB) |"
    rule = "|---|---:|---:|---:|"
    if before:
        head += " CPU before (s) | Memory before (GB) |"
        rule += "---:|---:|"
    put(head)
    put(rule)
    for r in order:
        k = "" if r["kernel"] is None else f"{r['kernel']:.1f}"
        line = f"| `{short(r['file'])}`{'' if r['ok'] else ' **(failed)**'} | {r['cpu']:.1f} | {k} | {gb(r['rss'])} |"
        if before:
            b = before.get(r["file"])
            line += f" {b['cpu']:.1f} | {gb(b['rss'])} |" if b else " | |"
        put(line)
    text = "\n".join(lines)
    if args.into:
        # replace what is between the two markers of the document
        with open(args.into) as handle:
            doc = handle.read()
        begin, end = "<!-- table:begin -->", "<!-- table:end -->"
        if begin not in doc or end not in doc:
            sys.exit(f"{args.into}: no '{begin}' ... '{end}'")
        head, rest = doc.split(begin, 1)
        tail = rest.split(end, 1)[1]
        with open(args.into, "w") as handle:
            handle.write(head + begin + "\n" + text + "\n" + end + tail)
    else:
        print(text)
    return 0


IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(Redstone\.\S+)", re.M)
HEAVY = re.compile(r"^-- Heavy chain:.*\n(?:--.*\n)*"
                   r"(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(Redstone\.\S+)", re.M)
ROW = re.compile(r"^\| `([^`]+)`[^|]*\| ([0-9.]+) \|", re.M)
# What a file that is not in the table is taken to cost, in seconds.
DEFAULT_WEIGHT = 15.0


def module_of(path):
    return path[:-len(".lean")].replace("/", ".")


def shards(count, table):
    """The proof files in `count` groups, as `(cost, files)`.

    A job that builds a group also builds every proof file the group imports, in its own
    group or not, so the cost of a group is the CPU time (the table of
    docs/theorem-build-times.md) of its files and of all the proof files they import. Files
    linked on the heavy chain (tools/check_heavy_chain.py) are kept in one group: the chain
    is built in one job, one file after the other. The chains and the other files are then
    dealt out, the most expensive first, each to the group whose cost with it is the least;
    a file that is imported from two groups is built in both, and the costs say so. The
    groups depend only on the tracked files and on the table.
    """
    files = proof_files([])
    weight = {}
    if table and os.path.exists(os.path.join(ROOT, table)):
        with open(os.path.join(ROOT, table)) as handle:
            for name, cpu in ROW.findall(handle.read()):
                weight["Redstone/" + name + ".lean"] = float(cpu)
    cost = {f: weight.get(f, DEFAULT_WEIGHT) for f in files}
    by_module = {module_of(f): f for f in files}
    imports, parent = {}, {f: f for f in files}

    def find(f):
        while parent[f] != f:
            parent[f] = parent[parent[f]]
            f = parent[f]
        return f

    for f in files:
        with open(os.path.join(ROOT, f)) as handle:
            text = handle.read()
        imports[f] = [by_module[m] for m in IMPORT.findall(text) if m in by_module]
        for m in HEAVY.findall(text):
            if m in by_module:
                parent[find(f)] = find(by_module[m])

    closures = {}

    def closure(f):
        """`f` and the proof files it imports, directly or not."""
        if f not in closures:
            closures[f] = {f}       # an import cycle would not build; this only ends the walk
            for g in imports[f]:
                closures[f] |= closure(g)
        return closures[f]

    units = {}
    for f in files:
        units.setdefault(find(f), []).append(f)
    units = [(sorted(members), set().union(*(closure(f) for f in members)))
             for members in units.values()]
    bins = [(set(), []) for _ in range(count)]
    total = lambda built: sum(cost[f] for f in built)
    # the most expensive first, each where the group stays cheapest
    for members, needs in sorted(units, key=lambda u: (-total(u[0]), u[0])):
        built, chosen = min(bins, key=lambda b: total(b[0] | needs))
        built |= needs
        chosen += members
    return [(total(built), sorted(chosen)) for built, chosen in bins]


def cmd_shard(args):
    parts = shards(args.of, args.times)
    if args.index is None:
        for i, (total, members) in enumerate(parts):
            print(f"group {i}: {len(members)} files, {total:.0f} s with what they import")
        return 0
    if not 0 <= args.index < len(parts) or not parts[args.index][1]:
        sys.exit(f"there is no group {args.index} of {args.of} with a file in it")
    print(" ".join(module_of(f) for f in parts[args.index][1]))
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest="command", required=True)
    m = sub.add_parser("measure", help="check every proof file alone and record what it costs")
    m.add_argument("--out", required=True, help="JSON lines file to write")
    m.add_argument("--append", action="store_true", help="add to --out instead of replacing it")
    m.add_argument("--jobs", type=int, default=1, help="files checked at a time")
    m.add_argument("files", nargs="*", help="files or directories; default: all proof files")
    t = sub.add_parser("table", help="print the Markdown tables for a measurement")
    t.add_argument("rows")
    t.add_argument("--before", help="an earlier measurement to compare with")
    t.add_argument("--into", help="a document: the tables replace what is between its lines "
                   "'<!-- table:begin -->' and '<!-- table:end -->'")
    h = sub.add_parser("shard", help="print the modules of one of N groups of about equal cost")
    h.add_argument("--of", type=int, required=True, help="the number of groups")
    h.add_argument("--index", type=int, help="the group to print, from 0; default: a summary")
    h.add_argument("--times", default="docs/theorem-build-times.md",
                   help="the table the costs are read from")
    o = sub.add_parser("one", help=argparse.SUPPRESS)
    o.add_argument("path")
    args = parser.parse_args()
    if args.command == "one":
        measure_one(args.path, sys.stdin.read())
        return 0
    if args.command == "measure":
        return cmd_measure(args)
    if args.command == "shard":
        return cmd_shard(args)
    return cmd_table(args)


if __name__ == "__main__":
    sys.exit(main())
