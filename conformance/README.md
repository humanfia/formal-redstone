# Conformance

Everything that relates the model (`RedstoneCore`, in `formal/`) to the real Minecraft 26.3 server: the
reference environment, the recorder that runs scenarios on the server, the runner and driver that
run them on the model, and the data. Paths below are relative to this directory, except those
under `formal/`, which are relative to the repository root. The first lines of each script say how
it is run and what it reads and writes; this index only says what it is for. Anything that starts
a JVM or builds Lean is heavy: on a cluster, run it through Slurm (`recorder/record.sh` does so
itself).

| Directory | What it holds |
|---|---|
| `minecraft/` | The Minecraft reference environment: where it is (`env.sh`) and how to install it (`setup.sh`). |
| `recorder/` | A Java program that runs scenarios on the real server and writes traces. |
| `runner/` | A Lean program that runs scenarios on the model and compares them with the traces. |
| `driver/` | Runs the runner over the scenario directories and sums up the result. |
| `data/` | Scenarios and traces; the format is in [data/FORMAT.md](data/FORMAT.md). |

## What is checked

The model is a sound but incomplete subset of the game (`formal/DESIGN.md`): where it
answers, its answer must be the game's; where the game does something it does not reproduce
exactly, it refuses to answer (it *leaves the subset*). The suite checks exactly this contract,
(S) of `formal/TRUST.md`, and nothing more. Its principles (DESIGN.md, §6):

* **One mechanism per scenario**, as small as possible. Whole doors and other complex
  contraptions are not in the suite: when one disagrees nothing tells which mechanism is wrong,
  and each of its mechanisms has scenarios of its own.
* **Compare only where the model answers.** A scenario on which the model leaves the subset is
  counted separately.
* **Check the refusals too.** A scenario that says `"expect": "outOfSubset"` checks that the model
  leaves the subset where it must (a drop while drops are forbidden, a torch burning out, a write
  outside the region): it agrees when the runner reports `outOfSubset`, and fails if the model
  answers.

## The suite

`data/scenarios/<unit>/*.json`, with their traces in `data/traces/<unit>/*.trace.json`: 1738
scenarios in ten units, `button` (83), `comparator` (328), `dropper` (19), `dust` (33), `lever` (25), `observer`
(180), `piston` (735), `repeater` (234), `torch` (94) and `oob` (7). Of these, 102
expect the model to leave the subset: 99 piston scenarios in which a lever or the dust asks about
the faces of a moving block, a torch burn-out clock, and two comparators that read a dropper.

They were selected from the 13933 scenarios recorded for the full model that this one replaced
(git history keeps it), by this rule:

* every block is in the palette of the subset (`Redstone.BlockId`), and there are no entities;
* default settings (no game rule or other setting changed);
* the actions are `use`, `set` and `destroy` without drops;
* at most 40 blocks and at most 100 game ticks;
* the scenario belongs to one of the single-mechanism units `dust`, `torch`, `repeater`,
  `comparator`, `observer`, `lever`, `button` and `piston`.

New scenarios come from the list of mechanisms of DESIGN.md (§6.2), not from history: so far the
refusals (`"expect": "outOfSubset"`). There are no players in the model, so no scenario places or
breaks blocks by hand.

## The runner and the driver

The runner (`runner/`, a Lake package that requires the package `formal` and imports `RedstoneCore` only; executable `runner`)
runs each scenario through the model and prints one JSON line per scenario, with its status:

| Status | Meaning |
|---|---|
| `pass` | the model reproduces every frame of the trace |
| `diverged` | the model answers, and its answer differs from the trace: a bug of the model |
| `outOfSubset` | an action or a game tick of the scenario leaves the subset; `tick` says which |
| `error` | the scenario or its trace cannot be read, or there is no trace |

`driver/driver.py` runs the runner on batches of scenarios in parallel and compares each status
with the expected one (`pass`, or `outOfSubset` when the scenario says so). It prints `FAIL` lines
for the scenarios whose outcome is not the expected one, then

```
K of N scenarios agree with the server (M of them leave the subset, as expected)
```

and exits with 0 when every scenario has its expected outcome, 1 otherwise. With
`--allow-out-of-subset` a scenario that leaves the subset although it expects to pass is accepted
too, and the line ends with `; U more leave the subset unexpectedly (allowed)`: only `diverged`,
`error`, and an `"expect": "outOfSubset"` scenario that passes fail. It is meant for work in
progress on a component; CI runs the driver without it. `--json FILE` writes every result.

```sh
(cd runner && lake build)
python3 -I driver/driver.py                          # the whole suite
python3 -I driver/driver.py data/scenarios/lever     # one unit
python3 -I driver/driver.py --allow-out-of-subset    # as CI runs it
```

## Recording

| Script | What it does |
|---|---|
| `minecraft/env.sh` | Sourced by the other scripts: the locations of the Minecraft reference environment (`MC_HOME`, the JDK, the server jar, the decompiled sources, the reports). Nothing under `MC_HOME` is committed. |
| `minecraft/setup.sh` | Installs the reference environment under `MC_HOME`: a JDK, the official 26.3 server (checked against Mojang's sha1), the unpacked bundle, the data generator's reports and the decompiled sources (for reading only). |
| `recorder/record.sh` | Records scenarios on the real server through Slurm; the way to produce traces (`data/traces`). |
| `recorder/run.sh` | Runs the recorder directly. See [recorder/README.md](recorder/README.md). |
| `recorder/build.sh` | Compiles the recorder (`recorder/src/redstone/recorder/*.java`) against the game jar; called by `run.sh`. |

A scenario is written by hand in the format of [data/FORMAT.md](data/FORMAT.md) under
`data/scenarios/<unit>/`, recorded, and replayed:

```sh
source minecraft/env.sh
recorder/record.sh data/scenarios/<unit>/<name>.json   # writes data/traces/<unit>/<name>.trace.json
python3 -I driver/driver.py data/scenarios/<unit>/<name>.json
```

Traces come from the server only and are never edited. When the model disagrees with a trace,
the model is wrong.
