#!/usr/bin/env python3
"""Writes conformance/data/scenarios/theorems/README.md: every run of a theorem with its scenario
and whether the model agrees with the real server on it.

    python3 conformance/driver/driver.py --json conformance/export/.lake/theorems/driver.json \
        conformance/data/scenarios/theorems
    python3 conformance/export/readme.py [driver JSON]

It reads `INDEX.tsv` (written by conformance/export/export.sh), looks where each scenario is
(`scenarios/theorems`: the driver runs it, and the driver's JSON has to say `pass` for it;
`pending/scenarios/theorems`: the model and the server disagree), compares the two traces
of every level's `settle` pair, and
takes the explanations from conformance/export/notes.tsv (`kind`, `key`, `text`, tab separated):

* `diverges <scenario>`: why the model and the server disagree on a scenario in `pending`;
* `poke <level>`: why a level reacts to a block update (the key is the level column of the index);
* `frame0 <scenario>`: why frame 0 of the trace is not the theorem's level.

A scenario in `pending`, a level that reacts to a poke, or a frame 0 that differs, without
a note makes the script fail: every finding is to be explained.

The data are under conformance/data, or under the directory CONFORMANCE_DATA names (relative to
the root of the repository).
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "..", "..")
DATA = os.path.join(ROOT, os.environ.get("CONFORMANCE_DATA", os.path.join("conformance", "data")))
GOOD = os.path.join(DATA, "scenarios", "theorems")
PENDING = os.path.join(DATA, "pending", "scenarios", "theorems")
NOTES = os.path.join(HERE, "notes.tsv")


TRACES = {GOOD: os.path.join(DATA, "traces", "theorems"),
          PENDING: os.path.join(DATA, "pending", "traces", "theorems")}


def trace_path(scenario_dir, name):
    return os.path.join(TRACES[scenario_dir], name + ".trace.json")


def frames(path):
    with open(path) as f:
        return json.load(f)["frames"]


def poke_result(idle, poke):
    """How the poked run differs from the run that was left alone: None when it does not."""
    a, b = frames(idle), frames(poke)
    if len(a) != len(b):
        sys.exit(f"{idle} and {poke} have different numbers of frames")
    for fa, fb in zip(a, b):
        if fa != fb:
            where = sorted(set(fa["blocks"]) ^ set(fb["blocks"])
                           | {k for k in fa["blocks"] if fb["blocks"].get(k) != fa["blocks"][k]})
            what = "blocks at " + "; ".join(where[:3]) if where else "scheduled ticks or block entities"
            return fb["tick"], what
    return None


def moves(idle):
    """The first game tick in which the level that is left alone changes a block, or None."""
    for f in frames(idle)[1:]:
        if f["blocks"]:
            return f["tick"]
    return None


def main():
    log = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, ".lake", "theorems", "driver.json")
    if not os.path.exists(log):
        sys.exit(f"no driver JSON at {log}: run\n"
                 f"  python3 conformance/driver/driver.py --json {log} {GOOD}")
    notes = {}
    if os.path.exists(NOTES):
        with open(NOTES) as f:
            for line in f:
                line = line.rstrip("\n")
                if not line or line.startswith("#"):
                    continue
                kind, key, text = line.split("\t", 2)
                notes[(kind, key)] = text
    rows = []
    with open(os.path.join(GOOD, "INDEX.tsv")) as f:
        header = f.readline().rstrip("\n").split("\t")
        for line in f:
            rows.append(dict(zip(header, line.rstrip("\n").split("\t"))))
    missing = []
    used = set()
    # What the driver said: a scenario under scenarios/theorems has to be one that passes.
    with open(log) as f:
        results = json.load(f)["results"]
    agreed = {os.path.basename(r["scenario"])[:-len(".json")]
              for r in results if r["status"] == "pass"}
    failing = []

    def note(kind, key):
        used.add((kind, key))
        if (kind, key) not in notes:
            missing.append(f"{kind}\t{key}")
            return "NOT EXPLAINED"
        return notes[(kind, key)]

    for r in rows:
        name = r["scenario"]
        if os.path.exists(os.path.join(GOOD, name + ".json")):
            r["dir"] = GOOD
            r["result"] = "agrees"
            if name not in agreed:
                failing.append(name)
        elif os.path.exists(os.path.join(PENDING, name + ".json")):
            r["dir"] = PENDING
            r["result"] = "**diverges**: " + note("diverges", name)
        else:
            sys.exit(f"no scenario {name}: run conformance/export/export.sh")
        if not os.path.exists(trace_path(r["dir"], name)):
            sys.exit(f"no trace of {name}: record it with conformance/recorder/record.sh")
        if r["frame 0"] != "same":
            r["result"] += f"; frame 0 {r['frame 0']}: " + note("frame0", name)

    if failing:
        print("the driver does not say `pass` for these scenarios of scenarios/theorems; move a")
        print("scenario on which the model and the server disagree, with its trace, to pending")
        print("and explain it in conformance/export/notes.tsv:")
        for name in failing:
            print("  " + name)
        sys.exit(1)

    # The settle pairs.
    pairs = {}
    for r in rows:
        if r["note"].startswith("settle "):
            pairs.setdefault(r["note"], {})[r["schedule"]] = r
    levels = []
    for key in sorted(pairs, key=lambda k: int(k.split()[1])):
        idle, poke = pairs[key]["settle-idle"], pairs[key]["settle-poke"]
        idle_trace = trace_path(idle["dir"], idle["scenario"])
        reacts = poke_result(idle_trace, trace_path(poke["dir"], poke["scenario"]))
        levels.append((idle["level"], moves(idle_trace), reacts, idle, poke))

    runs = [r for r in rows if not r["note"].startswith("settle ")]
    agree = sum(1 for r in rows if r["result"] == "agrees")
    out = []
    w = out.append
    w("# The proved circuits on the real server")
    w("")
    w("The theorems of `formal/RedstoneProps` are statements about the model. The scenarios here")
    w("put every run that a theorem talks about before the real Minecraft 26.3 server: the blocks")
    w("of the theorem's initial level, the theorem's inputs in their game ticks, and as many game")
    w("ticks as the theorem covers. The conformance driver replays them like every other scenario, so a")
    w("change of the model that makes a proved circuit behave unlike the game fails the tests.")
    w("")
    w("Nothing here is written by hand. `conformance/export/export.sh` finds the runs in the")
    w("statements of the theorems and writes the scenarios and `INDEX.tsv` (how it reads a")
    w("statement is described in `conformance/export/Export.lean`); `conformance/recorder/record.sh` records them;")
    w("`conformance/export/readme.py` writes this file. To bring everything up to date after theorems")
    w("were added or changed:")
    w("")
    w("```")
    w("srun -c 4 --mem 32G conformance/export/export.sh      # names the scenarios to record")
    w("conformance/recorder/record.sh conformance/data/scenarios/theorems   # or only the files named")
    w("srun -c 4 --mem 32G conformance/export/export.sh      # compares frame 0 of the traces")
    w("python3 conformance/driver/driver.py --json conformance/export/.lake/theorems/driver.json \\")
    w("    conformance/data/scenarios/theorems")
    w("python3 conformance/export/readme.py                  # fails unless every scenario here passes")
    w("```")
    w("")
    w("A scenario on which the model and the server disagree is moved by hand, with its trace, to")
    w("`conformance/data/pending/scenarios/theorems` and `conformance/data/pending/traces/theorems`, and explained in")
    w("`conformance/export/notes.tsv`; the export keeps it there.")
    w("")
    w("## What the comparison covers")
    w("")
    w("* **The run.** The runner starts the model from frame 0 of the trace and compares, after")
    w("  every game tick, the blocks, block entities, ticking order, scheduled ticks and block")
    w("  events in the box with the server.")
    w("* **Frame 0.** The export compares frame 0 of each trace with the level of the theorem")
    w("  (blocks, saved data of the block entities, ticking order, nothing pending): column")
    w("  `frame 0` of `INDEX.tsv`. Together: the model, started from the theorem's level with the")
    w("  theorem's inputs, does what the server does. A scenario places its blocks silently, as")
    w("  `Level.ofCells` does, so a level the game could not be in is not corrected on loading.")
    w("* **At rest.** For that reason every initial level has two more scenarios: one leaves it")
    w("  alone for 30 game ticks (`settle-idle`), the other first gives every block a block update")
    w("  from each free side (`settle-poke`: every air cell next to a block is set to glass and to")
    w("  air again before game tick 1). The two server traces are compared with each other, not")
    w("  with the model. A level whose poked run is the same as its idle run is a state the game")
    w("  stays in; the others are listed below with the reason.")
    w("* A statement about every number of ticks (`rules.steps n`) is recorded for 20 ticks; a")
    w("  cycle certificate (`Rules.Cycle l period dc`) for two periods.")
    w("* Not covered: what a theorem says about values the game does not save and a trace does")
    w("  not show (the level's random number generator, counters of the model).")
    w("* One block entity is compared up to a detail: the book on a lectern is compared without")
    w("  its data components. `ComparatorReadsBlockEntitySources.lean` writes a written book of fifteen pages as the")
    w("  number of pages alone; the scenario gives the book fifteen pages as a component.")
    w("")
    w("## Result")
    w("")
    w(f"* {len(rows)} scenarios: {len(runs)} runs of theorems and {len(rows) - len(runs)} "
      f"settle scenarios for {len(levels)} initial levels.")
    w(f"* {agree} agree with the server tick by tick; {len(rows) - agree} do not.")
    w(f"* Frame 0 is the theorem's level in "
      f"{sum(1 for r in rows if r['frame 0'] == 'same')} of {len(rows)} traces.")
    reacting = [l for l in levels if l[2] is not None]
    w(f"* {len(levels) - len(reacting)} of {len(levels)} initial levels are at rest for block "
      f"updates on the server; {len(reacting)} react to the poke.")
    w("")
    bad = [r for r in rows if r["result"] != "agrees"]
    w("By topic (the namespace of the level under `Redstone.Theorems`, or under `Redstone`):")
    w("")
    w("| topic | runs | agree | initial levels | at rest |")
    w("|---|---|---|---|---|")
    def directory(r):
        parts = r["level"].split(".")
        return parts[2] if parts[1] == "Theorems" else parts[1]
    for d in sorted({directory(r) for r in rows}):
        mine = [r for r in runs if directory(r) == d]
        lv = [l for l in levels if directory(l[3]) == d]
        w(f"| {d} | {len(mine)} | {sum(1 for r in mine if r['result'] == 'agrees')} | {len(lv)} | "
          f"{sum(1 for l in lv if l[2] is None)} |")
    w("")
    w("Among the runs are the ones whose conclusions depend on the order of events within a game")
    w("tick and had not been compared with the game before: the glitch of the multiplexer")
    w("(`logic-mux--…`), the race of the RS latch when both levers are released at once")
    w("(`memory-rsnor-latch--…--race-schedule`), the stuck states and the pulses that do not")
    w("come of the lock limiter (`pulse-lock-limiter--…`), the dropper T flip-flop and the item")
    w("sorters (`container-signal-dropper-tff--…`, `container-signal-item-sorter41--…`), the")
    w("dropper elevators (`dropper-elevator--…`, `dropper-torch-tower-elevator--…`) and every")
    w("row of the adders' truth tables (`arithmetic-…`).")
    w("")
    w("## Divergences")
    w("")
    if bad:
        w("| scenario | theorems | what differs |")
        w("|---|---|---|")
        for r in bad:
            w(f"| `{r['scenario']}` | {theorems(r)} | {r['result']} |")
    else:
        w("None: the model reproduces the server on every run of every theorem.")
    w("")
    w("## Initial levels that react to a block update")
    w("")
    w("The server's poked run differs from its idle run. `moves` is the first game tick in which")
    w("the level changes a block when it is left alone (a clock, a hopper line).")
    w("")
    w("| level | first difference | moves by itself | why |")
    w("|---|---|---|---|")
    for level, mv, reacts, idle, poke in reacting:
        tick, what = reacts
        w(f"| `{level}` | tick {tick}, {what} | {'tick ' + str(mv) if mv else 'no'} | "
          f"{note('poke', level)} |")
    w("")
    w("## Every run")
    w("")
    w("`settle` rows are the two scenarios of the level's rest check; `at rest` there means the")
    w("server's poked run equals its idle run.")
    w("")
    by_module = {}
    for r in rows:
        by_module.setdefault(r["level"].rsplit(".", 1)[0], []).append(r)
    rest = {idle["scenario"]: reacts for _, _, reacts, idle, _ in levels}
    rest.update({poke["scenario"]: reacts for _, _, reacts, _, poke in levels})
    for module in sorted(by_module):
        w(f"### {module.replace('Redstone.Theorems.', '')}")
        w("")
        w("| circuit (initial level) | scenario | ticks | theorems | server |")
        w("|---|---|---|---|---|")
        for r in by_module[module]:
            result = r["result"]
            if r["scenario"] in rest:
                result += "; at rest" if rest[r["scenario"]] is None else "; reacts to the poke"
            what = r["note"] if not r["note"].startswith("settle ") else "rest check"
            ticks = r["ticks"] + (f" ({what})" if what else "")
            w(f"| `{r['level'].rsplit('.', 1)[1]}` | `{r['scenario']}` | {ticks} | "
              f"{'' if r['note'].startswith('settle ') else theorems(r)} | {result} |")
        w("")
    w("## Not exported")
    w("")
    w("What the export left out (`NOT-EXPORTED.txt`): lemmas about a run from an arbitrary level,")
    w("which have no circuit, and the files that state no run (overviews, shared definitions,")
    w("layouts used by other files).")
    w("")
    w("```")
    with open(os.path.join(GOOD, "NOT-EXPORTED.txt")) as f:
        out.extend(line.rstrip("\n") for line in f)
    w("```")
    w("")
    with open(os.path.join(GOOD, "README.md"), "w") as f:
        f.write("\n".join(out))
    stale = [k for k in notes if k not in used]
    for k in stale:
        print(f"note not used: {k[0]}\t{k[1]}")
    if missing:
        print("not explained in conformance/export/notes.tsv:")
        for m in missing:
            print("  " + m)
        sys.exit(1)
    print(f"{len(rows)} scenarios, {agree} agree, {len(reacting)} of {len(levels)} levels react to a poke")


def theorems(r):
    names = [n.replace("Redstone.Theorems.", "") for n in r["theorems"].split()]
    shown = ", ".join(f"`{n}`" for n in names[:3])
    return shown + (f" and {len(names) - 3} more" if len(names) > 3 else "")


if __name__ == "__main__":
    main()
