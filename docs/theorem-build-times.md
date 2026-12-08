# What the proof files cost to check

Every file under `Redstone/Props/Proof`, `Redstone/Props/Lemmas`, `Redstone/Defs/Spec`, `Redstone/Props/Problems`
and `Redstone/Props/Theorems`, checked alone, with the time and the memory it takes. The table at the
end is written by `tools/theorem_times.py`; the text before it says how the numbers were
taken, what was changed to get them down, and what was aimed at and not reached.

## How it is measured

```
lake build
python3 tools/theorem_times.py measure --jobs 10 --out .lake/logs/times.jsonl
python3 tools/theorem_times.py table .lake/logs/times.jsonl --into docs/theorem-build-times.md
```

`measure` runs one `lean` process per file, with the options of `lakefile.toml` and the
profiler on, and writes nothing to the build directory. For each file it records

* **CPU**: user plus system time of the process. It includes loading the imports (3 s for
  every file, more on a node that has not read the `.olean` files yet) and elaboration.
* **Kernel**: the profiler's cumulative `type checking` time. For a file of `checkpoints`
  this is the evaluation of the game ticks.
* **Peak memory**: the peak resident memory of the process.

Both measurements below were taken on the same compute node of the cluster (96 cores,
`srun -c 32 --mem 100G`), ten files at a time. The node was not empty: other jobs of the
same project ran on it. The kernel is single-threaded for these files, so ten files on 32
reserved cores disturb each other little, but a number in the table can be off by a tenth
either way, and the first files of a measurement pay for a cold file system in their CPU
time. Writing the `.olean` and the `.c` file, which `lake build` does and `measure` does not,
adds under two seconds to the largest file. The runner of GitHub Actions has four cores and
builds four files at a time; what Lake reports there for a file is 1.2 to 1.7 times the CPU
time of the table.

## Before and after

"Before" is `origin/main` at `4c81a020`, 281 proof files. "After" is this change merged with
`origin/main` at `11daf019`, which is what the table at the end showed until it was measured
again (see "The table" below). `main` moved between
the two: the model changed (support through shapes, sculk) and four proof files were added.
The first two rows are the 281 files that are in both measurements. On the model of
`4c81a020` the change alone measured 3296 s of CPU time, 1997 s of it kernel.

| | Before | After |
|---|---|---|
| CPU time of the 281 proof files | 5253 s (88 min) | 3301 s (55 min) |
| of which kernel | 2983 s | 2018 s |
| slowest of them | 228 s (`Arithmetic/FourBitAdderCells`) | 98 s (`Analog/Ladder`) |
| largest file | 6.4 GB (`PistonDoor/Compact3x3`) | 6.4 GB (the same file) |
| all proof files | the same 281 | 285 files, 3471 s, 2024 s of it kernel; the slowest is one of the new ones, `Lemmas/ShiftInvariant/Container`, 150 s of tactic proofs with no kernel evaluation |
| `lake build`, model and proofs (wall) | 19 min 6 s on 48 cores of another node | 12 min 36 s on 32 cores; the proof files alone 7 to 9 min |
| the same files on the runner of GitHub Actions: sum of Lake's times, slowest file | 8894 s, 460 s | 4000 s, 110 s |

No theorem was changed, shortened or removed, and no file was split: every statement is what
it was. The change is in how the command `checkpoints` writes its levels and proves its
lemmas (`Redstone/Props/Proof/Tactic.lean`, `Redstone/Props/Proof/Checkpoint.lean`), so it reaches all
409 runs of the theorem files at once.

## Where the time went, and what was changed

Measured with `checkpoints (timing)` and a few probe theorems on the 4-bit adder
(`Arithmetic/FourBitAdder`, 227 blocks), before the change:

| What | Cost |
|---|---|
| a game tick in which nothing happens: the step lemma | 0.9 to 1.1 s |
| the same game tick, evaluated without looking at the blocks (`(rules.step l).gameTime`) | 2.4 ms |
| reading one block of a checkpoint (`World.ofList` of 227 cells is built first) | 0.19 s |
| the level as the file defines it (`Level.ofCells` of 227 cells), read once | 1.9 s |
| writing one checkpoint (parsing and elaborating what `Repr` printed) | 0.5 s |

So a game tick cost a second in which nothing happened, and none of it was the game tick.

1. **The worlds of a checkpoint were lists.** A checkpoint was printed by `Repr`, and a world
   prints as `World.ofList [...]`. The kernel keeps nothing from one declaration to the
   next, so every step lemma built the trie of the world before the tick, of the world after
   it and of the world the light engine saw, cell by cell, and then compared them. Now a
   checkpoint is `Level.withWorlds rest world lightWorld`; a world is a constant
   `name_world_j`, the trie written out in constructors (`World.ofTree`, with the proof that
   the trie is a world checked once, where the constant is defined), and checkpoints with the
   same blocks share the constant. Reading a block unfolds to the trie as written.
2. **A tick that changes no block compared all blocks.** The world after such a tick is, as
   a term, the constant it was before. The step lemma now says so with `Eq.refl`, and the
   kernel finds the two sides identical without evaluating a comparison. The same holds for
   the light engine's blocks in every tick without inputs (`Level.tick` copies the world
   there before anything else). If the blocks are the same but the tick did write them (a
   block changed and changed back), the kernel is given two thousand heartbeats (two
   seconds or so) to see it, and the lemma is otherwise proved with the comparison;
   `checkpoints (timing)` says when that happened.
   A world that did change is compared node by node (`World.beq`).
3. **Every checkpoint was parsed and elaborated whole.** The fields of a level are now read
   back one by one, and a value that was met before (a block, a block entity, a list of
   scheduled ticks) is not parsed and elaborated again. In a game tick in which only the game
   time changes, only the game time is elaborated. The walk through every character of what
   `Repr` printed (to quote field names that are keywords) is skipped when no field name is
   one, which a library function finds out.
4. **The schedule was evaluated in every lemma.** `Schedule.inputsAt schedule k` unfolds the
   definition of the schedule, appends and replications included, and walks to its `k`-th
   entry: 20 to 40 ms per lemma at the end of a run of 300 game ticks, more than the tick.
   The command now writes the schedule out once (`name_inputs`, with `name_inputs_eq`), and
   the lemmas read the inputs from the literal; `k < schedule.length`, which every joining
   lemma needed, comes from `name_length`, evaluated once.
5. **The level a run starts from was built for every run.** `Level.ofCells` goes through its
   cells once for every cell (`lastCells`), which is 1.9 s for 227 cells. The first
   `checkpoints` from a level now writes it out (`name_start`, `name_start_eq`); later runs
   from the same level, and the statements `circuit_decide` proves, use the literal.

After the change, same file:

| What | Cost |
|---|---|
| a game tick in which nothing happens: the step lemma | 9 to 11 ms |
| writing its checkpoint | 30 to 40 ms |
| a game tick with a few changes | 0.7 to 1.6 s (was 1.8 to 3.0 s) |
| comparing the world after such a tick with the new constant (`World.beq`) | 80 ms |
| checking that the new constant is a world (`World.treeOk`) | 65 ms |

## What was aimed at

| Target | Result |
|---|---|
| no file above about 3 minutes | reached: the slowest file with game ticks is 98 s on the cluster and 110 s on the CI runner (was 228 s, and 460 s on the runner). The slowest of all is `Lemmas/ShiftInvariant/Container`, which came in from `main` while this was done: 150 s on the cluster, 177 s on the runner, just under |
| no file above about 8 GB | held before and after: the largest is 6.4 GB |
| kernel time of all files cut in half | **not reached**: 2983 s to 2018 s, a third less. The CPU time of the files is 37 % less; on the CI runner they take 55 % less time |
| CI for a change that touches no proof under about 15 minutes | 7 minutes when the model is unchanged; 14 to 17 when all of the model is rebuilt: see "CI" below |
| a full run of the proofs under about 30 minutes | reached: 15 minutes with nothing cached, see "CI" below |

**Why the kernel time is not halved.** What is left is the evaluation of the game ticks in
which something happens, and the changes above do not touch it. The slowest ticks are those
of redstone dust: in the three-torch ring (`Clock/TorchRing3`) one tick in twelve switches a
line of four pieces of dust off and costs 5 s, and those six ticks are 31 of the file's 48
seconds; in the dust loop (`Clock/RepeaterLoop`) every other tick costs 3 s. The kernel's
own counters for such a tick show no definition of the proof foundation: `Bool.casesOn`,
`dite`, `bind`, `ite`, `Trie.get`, each some ten thousand times, as in
`docs/proof-feasibility.md`. Making these ticks cheaper is work on the model (what a
neighbour update of dust evaluates), which the kernel-cost rounds recorded there have
already done twice; or on the theorems, by proving less, which was not done.

What could still be taken out of the proof side, with what it would give:

* A world that changed is compared with the whole new constant, and the new constant is
  checked whole: 145 ms per tick that changes a block in a level of 227 blocks, a fifth of
  such a tick there, a tenth in a level of 30 blocks. Both could be made proportional to the
  cells that changed, by letting the kernel find the new trie equal to the old one with the
  changed cells set (terms that share the untouched subtrees), without evaluating a
  comparison. An estimate from the number of such ticks: 150 s of the kernel time that is
  left. Not done: the kernel's test for definitional equality is not an evaluation, and on
  two computed terms it can take a path that never ends ("Stored expressions" in
  `docs/proof-feasibility.md`).
* Loading the imports is 3 s per file, 14 minutes for all files, and does not depend on the
  file.

## CI

`.github/workflows/ci.yml` runs three kinds of job at once: the word check and the heavy
chain; the model with the test runner and all recorded scenarios (`lake build +Redstone
difftest`, `lake test`), which builds no proof file; and the proof files in three groups of
about equal cost (`python3 tools/theorem_times.py shard --of 3`, from the CPU column of the
table below). A job builds its group and the proof files the group imports, so the files
everything imports are built in every job; the cost of a group counts them. Files linked on
the heavy chain stay in one group. Build output is kept between runs, the model's under a key made of the
model's sources and each group's under a key made of all Lean sources, each falling back to
the latest earlier one, so a job rebuilds what changed since.

### Measured on GitHub

Before, CI was one job: 36 to 51 minutes, of which `lake build` was 42 minutes and
`lake test` 7 in the run of `main` that was looked at.

The first run of the pull request that brought this in, with no cache of any kind:

| Job | Wall time | Of which |
|---|---|---|
| Words and heavy chain | 9 s | |
| Model and scenarios | 18 min 29 s | Mathlib 1 min 13 s; the model and the test runner from scratch 9 min 11 s; `lake test` 7 min 5 s |
| Proofs (0) | 15 min 19 s | the model from scratch, about 8 min, then the group |
| Proofs (1) | 13 min 20 s | the same |
| Proofs (2) | 11 min 36 s | the same |

The whole run was 18 min 29 s. So the proofs are checked in 15 minutes when nothing is
cached, and most of that is the model, which every proof job builds for itself when the
`model` job has not saved it yet.

The two runs after it, with the caches filled:

| Run | Model and scenarios | Proofs (0), (1), (2) | Whole run |
|---|---|---|---|
| `main` had changed `Redstone/Props/Proof/Quiescent.lean` meanwhile, which every theorem file imports: all proofs are checked again, the model is taken from the cache | 6 min 10 s (`lake test` 4 min 19 s) | 10 min 51 s, 10 min 13 s, 8 min 50 s | 10 min 51 s |
| the same commit again: nothing to build | 6 min 48 s | 1 min 24 s, 2 min 0 s, 1 min 18 s | 6 min 48 s |

A proof job of the first run built the model for itself, and its proofs were taken up in
the second run next to the model the `model` job had saved (`Redstone/Props/Proof/Tactic.lean`,
which did not change, was not built again). So Lake accepts proofs checked against one
build of the model next to another build of the same sources.

The groups are dealt out from the table below. When the table is written again, or a file
is added, files change groups, and the next run checks the files that moved once more.

What was not reached: a change to the model that rebuilds all of it takes the `model` job
14 to 17 minutes (9 to build, 4 to 7 to test, one for the rest), not always under 15. The test runner replays its
scenarios (14486 then) one after the other on one of the four cores; running it on all four is a change
to `Difftest.lean`, which this work did not touch.

## The table

Measured again on 2026-11-30, on `main` at `4d788b58` with this documentation change (no
theorem changed), with `measure --jobs 12` inside `srun -c 16 --mem 64G` on a shared node of
the cluster, right after a full `lake build` on that node. There are 320 proof files now; the
35 added since the measurement above are the circuits of the last rounds (decoders, the RAM,
the flip-flops of torches, the container circuits for ever, ...) and their lemmas. No
measurement of 285 files on this node was taken, so there is no "before" column; the earlier
numbers are in "Before and after" above. The groups of the CI's proof jobs are dealt out from
this table.

<!-- table:begin -->
| Files | 320 |
|---|---|
| CPU time of all files | 6512 s (109 min) |
| of which kernel (`type checking`) | 4180 s |
| Slowest file | 263 s (`Theorems/Memory/TorchJKFlipFlop/SetToggle`) |
| Largest file | 5.9 GB (`Theorems/PistonDoor/Compact3x3`) |
| Files above 180 s | 3 |
| Files above 8 GB | 0 |

| File | CPU (s) | Kernel (s) | Peak memory (GB) |
|---|---:|---:|---:|
| `Props/Theorems/Memory/TorchJKFlipFlop/SetToggle` | 263.4 | 255.0 | 4.7 |
| `Props/Theorems/Memory/TorchJKFlipFlop` | 229.4 | 222.0 | 4.6 |
| `Props/Theorems/Memory/TorchTFF` | 219.8 | 213.0 | 4.4 |
| `Props/Lemmas/ShiftInvariant/JointContainer` | 170.1 | 0.4 | 1.6 |
| `Props/Lemmas/ShiftInvariant/Container` | 168.1 | 0.6 | 1.6 |
| `Props/Theorems/PistonDoor/Door3x3` | 154.8 | 149.0 | 5.0 |
| `Props/Theorems/Memory/Ram2x2` | 129.8 | 105.0 | 2.5 |
| `Props/Theorems/Analog/Ladder` | 122.9 | 112.0 | 3.1 |
| `Props/Theorems/Arithmetic/AnalogAdder` | 118.6 | 94.6 | 2.0 |
| `Props/Theorems/Arithmetic/SevenSegmentDecimal/High` | 113.4 | 94.7 | 1.9 |
| `Props/Theorems/PistonDoor/Compact3x3` | 111.2 | 109.0 | 5.9 |
| `Props/Theorems/Analog/Encoder` | 107.5 | 94.1 | 1.8 |
| `Props/Theorems/PistonDoor/Jeb2x2` | 94.9 | 91.0 | 2.6 |
| `Props/Theorems/PistonBasic/TwoPistonClock` | 90.7 | 88.2 | 3.2 |
| `Props/Theorems/Clock/RepeaterLoop` | 88.4 | 80.5 | 3.0 |
| `Props/Theorems/PistonDoor/Hidden2x1` | 85.6 | 83.0 | 2.9 |
| `Props/Theorems/Arithmetic/SevenSegmentDecimal/Low` | 84.0 | 66.8 | 1.8 |
| `Props/Theorems/PistonDoor/Simple2x2` | 78.8 | 73.6 | 2.0 |
| `Props/Theorems/Clock/TorchRing3` | 75.4 | 67.7 | 3.5 |
| `Props/Theorems/Arithmetic/FourBitAdderCells` | 73.3 | 65.8 | 2.2 |
| `Props/Lemmas/ShiftInvariant/Basic` | 67.6 | 3.2 | 2.0 |
| `Props/Theorems/Memory/RSNorLatch` | 62.3 | 56.4 | 2.9 |
| `Props/Theorems/Arithmetic/FourBitAdder` | 60.7 | 53.7 | 2.1 |
| `Props/Theorems/Clock/TorchRing5` | 59.3 | 52.0 | 3.5 |
| `Props/Theorems/Memory/RSNorCompact` | 58.5 | 45.5 | 1.4 |
| `Props/Theorems/Clock/ComparatorFader` | 57.4 | 49.5 | 3.6 |
| `Props/Theorems/Memory/ShiftRegister` | 56.8 | 48.3 | 1.4 |
| `Props/Theorems/Logic/XorComparator` | 55.3 | 49.3 | 3.1 |
| `Props/Theorems/Memory/JKFlipFlop` | 52.2 | 42.2 | 1.5 |
| `Props/Theorems/Memory/TwoPistonTFF` | 47.2 | 42.4 | 2.0 |
| `Props/Theorems/PistonStructure/DustEventOrder` | 46.7 | 30.8 | 1.3 |
| `Props/Theorems/Logic/Mux` | 45.9 | 38.7 | 2.2 |
| `Props/Theorems/Logic/Xor` | 45.9 | 39.4 | 2.3 |
| `Props/Theorems/Hopper/FullStack` | 44.8 | 21.7 | 1.7 |
| `Props/Theorems/Arithmetic/TwoBitAdder/Low` | 44.2 | 38.1 | 1.8 |
| `Props/Theorems/Logic/Xnor` | 43.5 | 37.6 | 2.3 |
| `Props/Theorems/Arithmetic/TwoBitAdder/High3` | 42.4 | 35.4 | 1.7 |
| `Props/Theorems/Logic/Or3` | 42.3 | 36.4 | 2.7 |
| `Props/Theorems/Arithmetic/FourBitAdderMore` | 42.1 | 35.5 | 2.9 |
| `Props/Theorems/Memory/AnalogMemory` | 41.9 | 32.3 | 2.3 |
| `Props/Theorems/ContainerSignal/HopperClock` | 41.7 | 32.2 | 1.6 |
| `Props/Theorems/Arithmetic/TwoBitAdder/High2` | 40.8 | 33.2 | 1.7 |
| `Props/Theorems/Arithmetic/FullAdder` | 39.9 | 33.5 | 1.8 |
| `Props/Theorems/ContainerSignal/ItemSorter` | 38.6 | 25.8 | 2.5 |
| `Props/Theorems/Analog/CompareSubtract` | 38.2 | 32.9 | 2.3 |
| `Props/Theorems/Logic/SimultaneousXor` | 37.5 | 31.8 | 3.2 |
| `Props/Theorems/Pulse/Monostable` | 36.3 | 29.5 | 2.4 |
| `Props/Theorems/Arithmetic/SevenSegmentDecimal` | 35.1 | 25.7 | 4.4 |
| `Props/Theorems/Clock/TorchBurnout` | 34.2 | 28.0 | 2.0 |
| `Props/Theorems/Wire/TwoWayRepeater` | 34.1 | 28.4 | 2.8 |
| `Props/Theorems/Pulse/FadeOutLonger` | 33.7 | 28.8 | 1.9 |
| `Props/Theorems/Arithmetic/TwoBitAdder/High1` | 30.0 | 24.4 | 1.7 |
| `Props/Theorems/PistonStructure/FlyingMachine` | 28.8 | 4.1 | 1.0 |
| `Props/Theorems/Arithmetic/TwoBitAdder/High0` | 28.7 | 22.3 | 1.7 |
| `Props/Proof/Smoke` | 27.9 | 20.1 | 5.0 |
| `Props/Theorems/Logic/Majority3Others` | 27.7 | 22.0 | 1.5 |
| `Props/Theorems/Logic/XnorInverter` | 27.5 | 21.4 | 2.3 |
| `Props/Theorems/Logic/PistonXor` | 26.7 | 18.9 | 1.5 |
| `Props/Theorems/PistonStructure/FlyingMachineStop` | 26.5 | 4.3 | 1.2 |
| `Props/Theorems/Pulse/ComparatorLimiter` | 26.0 | 20.5 | 2.0 |
| `Props/Theorems/PistonBasic/StickyPistonClock` | 25.8 | 19.3 | 3.2 |
| `Props/Lemmas/ShiftInvariant/Piston` | 25.4 | 0.1 | 1.7 |
| `Props/Theorems/Clock/ComparatorSubtraction` | 22.8 | 16.9 | 3.1 |
| `Props/Theorems/Logic/Or` | 22.8 | 18.2 | 2.7 |
| `Props/Theorems/Dropper/Randomizer` | 22.7 | 14.3 | 2.3 |
| `Props/Theorems/Dropper/TorchTowerElevator` | 22.7 | 12.6 | 1.4 |
| `Props/Theorems/ContainerSignal/DropperTFF` | 22.1 | 16.7 | 2.0 |
| `Props/Theorems/Arithmetic/ComparatorFullAdder` | 22.0 | 14.7 | 1.5 |
| `Props/Theorems/PistonDoor/Hidden1x2` | 22.0 | 16.9 | 2.2 |
| `Props/Theorems/Pulse/LockLimiterDelays` | 20.8 | 14.6 | 1.5 |
| `Props/Theorems/RailMisc/PoweredRailBothWays` | 20.8 | 21.7 | 1.9 |
| `Props/Theorems/Analog/MemoryCell` | 20.3 | 14.5 | 1.4 |
| `Props/Theorems/Analog/FadingLoop` | 19.7 | 11.0 | 2.2 |
| `Props/Theorems/Misc/HopperDelayLine` | 19.3 | 7.2 | 2.0 |
| `Props/Theorems/Clock/RapidClock` | 18.9 | 12.0 | 2.2 |
| `Props/Theorems/Memory/Counter3` | 18.9 | 11.4 | 1.4 |
| `Props/Theorems/Arithmetic/TwoBitAdder/AtOnce` | 18.8 | 14.8 | 1.8 |
| `Props/Theorems/Basics/DustDecay` | 18.0 | 14.3 | 4.2 |
| `Props/Theorems/Pulse/FadeOutExtender` | 18.0 | 13.2 | 1.4 |
| `Props/Lemmas/Dust` | 17.6 | 1.8 | 1.7 |
| `Props/Theorems/Logic/Majority3` | 17.3 | 12.0 | 1.5 |
| `Props/Theorems/Logic/And3` | 17.2 | 10.2 | 1.4 |
| `Props/Lemmas/Comparator` | 16.9 | 0.3 | 1.0 |
| `Props/Theorems/Hopper/DustLock` | 16.9 | 10.2 | 2.4 |
| `Props/Theorems/Memory/AnalogMemoryWrite` | 16.7 | 10.4 | 1.4 |
| `Props/Theorems/Memory/DFlipFlop` | 16.5 | 9.9 | 1.4 |
| `Props/Theorems/Misc/CombinationLock` | 15.9 | 6.0 | 2.1 |
| `Props/Theorems/Analog/MaxLines` | 15.8 | 10.8 | 1.6 |
| `Props/Theorems/Clock/RepeaterRing` | 15.5 | 7.0 | 2.2 |
| `Props/Theorems/ContainerSignal/ItemSorter41` | 15.4 | 7.4 | 2.4 |
| `Props/Theorems/RailMisc/PoweredRailLine` | 15.1 | 14.0 | 1.6 |
| `Props/Theorems/Arithmetic/HalfAdder` | 15.0 | 10.2 | 1.5 |
| `Props/Theorems/Wire/DiagonalCut` | 14.8 | 7.3 | 2.1 |
| `Props/Theorems/Hopper/ForeverRing` | 14.2 | 7.4 | 1.3 |
| `Props/Theorems/Hopper/FurnaceSlots` | 14.2 | 9.3 | 1.6 |
| `Props/Theorems/Hopper/Composter` | 13.8 | 7.1 | 1.4 |
| `Props/Theorems/Logic/Implies` | 13.8 | 8.8 | 1.9 |
| `Props/Theorems/Pulse/LockLimiter` | 13.8 | 8.4 | 1.5 |
| `Props/Theorems/Basics/RSLatch` | 13.6 | 9.8 | 2.9 |
| `Props/Theorems/PistonStructure/FlyingMachineWest` | 13.5 | 4.2 | 1.4 |
| `Props/Theorems/Pulse/BlockDualEdge` | 13.3 | 7.4 | 2.0 |
| `Props/Theorems/Logic/SimultaneousAnd` | 13.1 | 7.5 | 1.4 |
| `Props/Theorems/Pulse/FallingEdgeLock` | 13.1 | 7.3 | 1.4 |
| `Props/Theorems/RailMisc/PoweredRailSlope` | 13.1 | 12.6 | 1.3 |
| `Props/Lemmas/ShiftInvariant/PistonResolve` | 13.0 | 1.2 | 1.7 |
| `Props/Theorems/Hopper/Chain` | 13.0 | 6.3 | 1.3 |
| `Props/Theorems/Dropper/Elevator` | 12.8 | 5.0 | 1.4 |
| `Props/Theorems/Basics/RepeaterClock` | 12.4 | 6.5 | 2.3 |
| `Props/Theorems/Memory/ForeverTorchRepeaterTFF` | 12.4 | 6.2 | 1.4 |
| `Props/Lemmas/ContainerSignal` | 12.3 | 1.2 | 1.3 |
| `Props/Lemmas/Piston` | 12.2 | 0.4 | 0.9 |
| `Props/Theorems/PistonStructure/PushLimit` | 12.1 | 2.4 | 1.7 |
| `Props/Theorems/PistonStructure/StickyPull` | 12.0 | 2.6 | 1.5 |
| `Props/Theorems/Pulse/PistonLimiter` | 12.0 | 6.5 | 1.4 |
| `Props/Theorems/Pulse/RepeaterStretch` | 12.0 | 3.2 | 1.6 |
| `Props/Theorems/PistonBasic/InstantWire` | 11.8 | 3.8 | 2.4 |
| `Props/Theorems/ContainerSignal/DropperHopperPulse` | 11.7 | 5.6 | 1.4 |
| `Props/Theorems/Clock/TorchRepeater` | 11.4 | 4.9 | 2.2 |
| `Props/Theorems/ContainerSignal/Fullness` | 11.4 | 3.9 | 2.3 |
| `Props/Theorems/PistonStructure/ZeroTick` | 11.4 | 1.7 | 1.7 |
| `Props/Theorems/Dropper/Crafter` | 11.3 | 6.2 | 1.6 |
| `Props/Theorems/Observer/DustPower` | 11.3 | 5.6 | 1.9 |
| `Props/Theorems/Observer/PulseMultiplier` | 11.3 | 4.6 | 2.2 |
| `Props/Theorems/Pulse/TorchFallingEdge` | 11.3 | 7.1 | 2.1 |
| `Props/Theorems/ContainerSignal/ForeverHopperClock` | 11.2 | 4.5 | 1.3 |
| `Props/Theorems/Memory/TorchRepeaterTFF` | 11.2 | 5.0 | 1.4 |
| `Props/Theorems/Logic/And` | 11.1 | 5.2 | 1.4 |
| `Props/Theorems/PistonBasic/BlockDropping` | 11.1 | 5.6 | 1.4 |
| `Props/Theorems/Wire/DustRedirect` | 11.1 | 6.4 | 3.4 |
| `Props/Theorems/Analog/SubtractionChain` | 10.9 | 5.7 | 1.4 |
| `Props/Theorems/PistonStructure/SlimeStructure` | 10.9 | 1.8 | 1.5 |
| `Props/Theorems/PistonStructure/HoneyStructure` | 10.8 | 1.3 | 1.5 |
| `Props/Theorems/Misc/Sequencer` | 10.4 | 2.1 | 2.2 |
| `Props/Theorems/Wire/DotCross` | 10.4 | 1.9 | 2.2 |
| `Props/Theorems/Logic/PistonAnd` | 10.3 | 4.6 | 1.4 |
| `Props/Theorems/Memory/RepeaterLatch` | 10.3 | 3.8 | 1.3 |
| `Props/Theorems/Analog/Sources` | 10.2 | 6.0 | 1.4 |
| `Props/Theorems/Dropper/ObserverClockElevator` | 10.2 | 4.5 | 1.3 |
| `Props/Lemmas/ShiftInvariant/Joint` | 10.1 | 0.2 | 1.5 |
| `Props/Theorems/Observer/WatchesComposter` | 9.9 | 4.3 | 1.3 |
| `Props/Theorems/Memory/RippleCounter` | 9.8 | 4.2 | 1.3 |
| `Props/Theorems/PistonDoor/DoubleDoor` | 9.7 | 5.3 | 2.0 |
| `Props/Theorems/RailMisc/TripwireHooks` | 9.7 | 2.4 | 1.4 |
| `Props/Lemmas/ShiftInvariant/Rules` | 9.5 | 0.4 | 1.4 |
| `Props/Lemmas/Light` | 9.4 | 5.8 | 1.6 |
| `Props/Theorems/Memory/PistonTFF` | 9.4 | 4.1 | 1.4 |
| `Props/Theorems/Misc/ABBA` | 9.4 | 4.2 | 1.4 |
| `Props/Theorems/Dropper/CrafterDisabledSlots` | 9.3 | 4.4 | 1.8 |
| `Props/Theorems/Memory/ForeverRippleCounter` | 9.3 | 3.5 | 1.3 |
| `Defs/Spec/PistonDoor` | 9.2 | 0.1 | 1.3 |
| `Props/Theorems/Arithmetic/Decoder` | 9.2 | 5.1 | 1.5 |
| `Props/Theorems/Logic/Nand` | 9.2 | 3.9 | 1.4 |
| `Props/Theorems/Pulse/RepeaterExtender` | 9.2 | 4.9 | 1.4 |
| `Props/Theorems/Wire/SlabStaircase` | 9.2 | 4.6 | 1.5 |
| `Props/Theorems/Analog/Delay` | 9.1 | 1.1 | 2.1 |
| `Props/Theorems/Arithmetic/SevenSegment` | 9.1 | 4.8 | 1.5 |
| `Props/Theorems/Dropper/SeveralSlots` | 9.1 | 3.5 | 1.3 |
| `Props/Theorems/Analog/Composter` | 9.0 | 3.9 | 1.3 |
| `Props/Theorems/ContainerSignal/DropperPair` | 8.9 | 3.4 | 1.3 |
| `Props/Theorems/Memory/PistonMemoryBit` | 8.9 | 4.0 | 1.3 |
| `Props/Theorems/PistonBasic/DoubleExtender` | 8.9 | 4.0 | 1.4 |
| `Props/Lemmas/DustWhole` | 8.8 | 0.4 | 1.3 |
| `Props/Theorems/PistonBasic/PushLimit` | 8.8 | 2.9 | 2.3 |
| `Props/Theorems/RailMisc/TargetRedirect` | 8.7 | 1.5 | 1.3 |
| `Props/Theorems/Wire/DustRange` | 8.7 | 3.9 | 2.9 |
| `Props/Theorems/Analog/SideInput` | 8.6 | 3.7 | 1.4 |
| `Props/Theorems/RailMisc/ActivatorRailLine` | 8.6 | 4.6 | 1.9 |
| `Props/Theorems/RailMisc/RailJunction` | 8.6 | 1.2 | 1.3 |
| `Props/Theorems/PistonStructure/BlockEventOrder` | 8.5 | 1.5 | 1.3 |
| `Props/Lemmas/AnalogSource` | 8.4 | 0.2 | 1.2 |
| `Props/Proof/QuiescentBE` | 8.4 | 0.2 | 1.4 |
| `Props/Theorems/RailMisc/Openables` | 8.4 | 0.8 | 1.6 |
| `Props/Theorems/Analog/Cake` | 8.3 | 3.1 | 1.3 |
| `Props/Theorems/Analog/Thermometer` | 8.3 | 3.4 | 1.3 |
| `Props/Proof/Literals` | 8.1 | 0.0 | 1.3 |
| `Props/Theorems/Analog/Max` | 8.1 | 3.5 | 1.4 |
| `Props/Theorems/Analog/Stored` | 8.1 | 3.2 | 1.4 |
| `Props/Theorems/Pulse/ButtonPulse` | 8.1 | 2.4 | 1.3 |
| `Props/Proof/Frame` | 8.0 | 3.0 | 1.4 |
| `Props/Theorems/ContainerSignal/ItemCounter` | 8.0 | 2.9 | 1.4 |
| `Props/Theorems/Hopper/ChestPipe` | 8.0 | 1.9 | 1.3 |
| `Props/Theorems/Observer/NoRetrigger` | 7.9 | 2.5 | 1.3 |
| `Props/Theorems/Analog/Inverter` | 7.8 | 3.6 | 1.3 |
| `Props/Theorems/Observer/MovedByPiston` | 7.6 | 2.6 | 1.4 |
| `Props/Theorems/PistonDoor/LeverDoors` | 7.6 | 1.6 | 2.2 |
| `Props/Lemmas/Conduction` | 7.5 | 0.2 | 0.8 |
| `Props/Theorems/Hopper/PairOrder` | 7.5 | 2.1 | 1.3 |
| `Props/Lemmas/Dropper` | 7.4 | 0.2 | 0.8 |
| `Props/Theorems/Dropper/HopperLoop` | 7.4 | 1.8 | 1.3 |
| `Props/Proof/Tactic` | 7.3 | 0.0 | 1.3 |
| `Props/Theorems/Logic/Nor` | 7.3 | 2.5 | 1.4 |
| `Props/Theorems/PistonDoor/Airlock` | 7.3 | 2.5 | 1.4 |
| `Props/Theorems/PistonStructure/SlimeHoney` | 7.3 | 1.6 | 1.4 |
| `Props/Lemmas/Button` | 7.2 | 0.0 | 0.7 |
| `Props/Theorems/PistonDoor/Smallest3x3` | 7.2 | 0.0 | 1.2 |
| `Props/Theorems/PistonBasic/Downward` | 7.1 | 2.4 | 1.3 |
| `Props/Lemmas/ShiftInvariant/Hopper` | 7.0 | 0.1 | 1.3 |
| `Props/Theorems/Observer/Chain` | 7.0 | 0.9 | 1.3 |
| `Props/Theorems/Observer/WatchesBulb` | 7.0 | 1.9 | 1.3 |
| `Props/Theorems/PistonDoor/ButtonDoors` | 7.0 | 1.1 | 2.2 |
| `Props/Lemmas/CopperBulb` | 6.9 | 0.0 | 0.7 |
| `Props/Lemmas/Door` | 6.9 | 1.3 | 0.7 |
| `Props/Theorems/Memory/CopperBulbTFF` | 6.9 | 1.4 | 1.3 |
| `Props/Lemmas/ShiftInvariant/Diode` | 6.8 | 0.1 | 1.4 |
| `Props/Theorems/PistonBasic/Upward` | 6.8 | 2.1 | 1.4 |
| `Props/Theorems/Wire/TorchLadder` | 6.8 | 2.4 | 1.4 |
| `Props/Lemmas/Crafter` | 6.7 | 0.0 | 0.7 |
| `Props/Theorems/Observer/UpdateDetector` | 6.7 | 1.9 | 1.3 |
| `Props/Theorems/PistonBasic/Horizontal` | 6.7 | 1.9 | 1.3 |
| `Props/Theorems/Dropper/FullTarget` | 6.6 | 0.9 | 2.1 |
| `Props/Theorems/Dropper/IntoContainer` | 6.6 | 1.7 | 1.3 |
| `Props/Theorems/Hopper/Locking` | 6.6 | 1.7 | 1.3 |
| `Props/Theorems/Observer/Doorbell` | 6.6 | 1.3 | 1.3 |
| `Props/Theorems/Observer/RepeaterLock` | 6.6 | 1.6 | 1.3 |
| `Props/Lemmas/PistonMotion` | 6.5 | 0.2 | 0.8 |
| `Props/Theorems/ContainerSignal/BarrelFilling` | 6.5 | 1.9 | 1.4 |
| `Props/Theorems/Wire/RepeaterChain` | 6.4 | 1.8 | 1.3 |
| `Props/Theorems/Hopper/BrewingStandSlots` | 6.3 | 1.4 | 1.3 |
| `Props/Theorems/Observer/PistonWatched` | 6.3 | 1.4 | 1.3 |
| `Props/Theorems/Hopper/Bounce` | 6.2 | 1.1 | 1.3 |
| `Props/Theorems/Wire/DustIntoBlock` | 6.2 | 2.1 | 1.4 |
| `Props/Proof/Quiescent` | 6.1 | 0.1 | 1.3 |
| `Props/Theorems/Analog/ThroughBlock` | 6.1 | 1.7 | 1.3 |
| `Props/Theorems/PistonBasic/QuasiConnectivity` | 6.0 | 1.8 | 1.4 |
| `Props/Lemmas/ShiftInvariant/Simple` | 5.9 | 0.0 | 1.3 |
| `Props/Theorems/PistonBasic/RedstoneBlockLamp` | 5.9 | 1.4 | 1.3 |
| `Props/Theorems/Pulse/DualEdge` | 5.9 | 1.7 | 1.3 |
| `Props/Theorems/Analog/CopperBulb` | 5.8 | 1.2 | 1.3 |
| `Props/Theorems/Logic/NotTop` | 5.8 | 1.0 | 1.3 |
| `Props/Theorems/Observer/Clock` | 5.8 | 0.5 | 1.3 |
| `Props/Theorems/Observer/LeverPulse` | 5.8 | 1.0 | 1.3 |
| `Props/Theorems/Observer/VerticalChain` | 5.8 | 1.1 | 1.3 |
| `Props/Theorems/PistonBasic/BudSwitch` | 5.8 | 1.3 | 1.3 |
| `Props/Theorems/PistonBasic/Immovable` | 5.8 | 1.3 | 1.3 |
| `Props/Theorems/ContainerSignal/ForeverItemSorter` | 5.6 | 1.1 | 1.3 |
| `Props/Theorems/Logic/NotSide` | 5.6 | 1.1 | 1.3 |
| `Props/Theorems/Wire/TorchTower` | 5.6 | 1.5 | 1.3 |
| `Props/Theorems/RailMisc/NoteBlock` | 5.5 | 1.8 | 1.3 |
| `Props/Lemmas/RepeaterWhole` | 5.4 | 0.1 | 1.3 |
| `Props/Theorems/Hopper/DoubleChest` | 5.4 | 1.1 | 1.3 |
| `Props/Theorems/Observer/StrongPower` | 5.4 | 1.0 | 1.3 |
| `Props/Theorems/RailMisc/LampAndBulb` | 5.3 | 1.3 | 1.3 |
| `Props/Theorems/PistonBasic/BreaksWhenPushed` | 5.2 | 0.6 | 1.3 |
| `Props/Theorems/PistonStructure/Overview` | 5.2 |  | 1.2 |
| `Props/Proof/Checkpoint` | 5.1 | 0.1 | 1.1 |
| `Props/Proof/Translate` | 5.1 | 0.1 | 1.3 |
| `Props/Theorems/Arithmetic/Cell` | 5.1 | 0.1 | 1.3 |
| `Props/Theorems/Dropper/QuasiConnectivity` | 5.1 | 1.1 | 1.3 |
| `Props/Theorems/RailMisc/MixedRailLine` | 5.1 | 1.3 | 1.4 |
| `Props/Theorems/Wire/LeverOnBlock` | 5.1 | 1.2 | 1.4 |
| `Props/Lemmas/ShiftInvariant/Torch` | 5.0 | 0.0 | 1.3 |
| `Props/Theorems/Dropper/DispenserTrigger` | 5.0 | 0.5 | 1.3 |
| `Props/Theorems/Hopper/Common` | 4.9 | 0.0 | 1.3 |
| `Props/Theorems/Memory/ForeverPistonTFF` | 4.9 | 0.1 | 1.2 |
| `Props/Theorems/Observer/NoteBlockTuned` | 4.9 | 0.7 | 1.3 |
| `Props/Theorems/PistonBasic/UpdateOrder` | 4.9 | 0.9 | 1.3 |
| `Props/Theorems/RailMisc/Bell` | 4.9 | 1.1 | 1.3 |
| `Props/Lemmas/ShiftInvariant` | 4.8 | 0.0 | 1.3 |
| `Props/Lemmas/ShiftInvariant/Dust` | 4.8 | 0.1 | 1.3 |
| `Props/Proof/Build` | 4.8 | 0.1 | 1.3 |
| `Props/Theorems/Observer/ForeverClock` | 4.8 | 0.0 | 1.2 |
| `Props/Lemmas/Hopper` | 4.7 | 0.1 | 0.8 |
| `Props/Theorems/PistonBasic/ForeverTwoPistonClock` | 4.7 | 0.0 | 1.2 |
| `Props/Theorems/Wire/RepeaterIntoBlock` | 4.7 | 1.1 | 1.3 |
| `Props/Theorems/Basics/RepeaterDelay` | 4.6 | 0.9 | 1.3 |
| `Props/Theorems/Clock/ForeverTorchBurnout` | 4.6 | 0.1 | 1.3 |
| `Props/Theorems/Hopper/CycleStamps` | 4.5 | 0.0 | 1.2 |
| `Props/Theorems/Hopper/ForeverBounce` | 4.5 | 0.1 | 1.3 |
| `Props/Theorems/Memory/Observe` | 4.5 | 0.2 | 1.2 |
| `Props/Theorems/RailMisc/PlacedSensors` | 4.5 | 0.5 | 1.3 |
| `Props/Lemmas/Rail` | 4.4 | 0.1 | 0.8 |
| `Props/Theorems/Basics/StickyPiston` | 4.4 | 0.9 | 1.3 |
| `Props/Theorems/Dropper/Basic` | 4.4 | 0.0 | 1.3 |
| `Props/Theorems/RailMisc/IdleSensors` | 4.4 | 0.6 | 1.3 |
| `Props/Theorems/ContainerSignal/Overview` | 4.3 |  | 1.2 |
| `Props/Theorems/PistonDoor/Overview` | 4.3 |  | 1.2 |
| `Props/Theorems/Memory/ForeverCopperBulbTFF` | 4.2 | 0.1 | 1.2 |
| `Props/Theorems/Memory/Index` | 4.2 |  | 1.2 |
| `Props/Theorems/RailMisc/DripleafReset` | 4.2 | 0.4 | 1.3 |
| `Props/Proof/Circuit` | 4.1 |  | 1.2 |
| `Props/Theorems/Analog/Common` | 4.1 | 0.0 | 1.3 |
| `Props/Theorems/Arithmetic/TwoBitAdder/Layout` | 4.1 | 0.9 | 1.5 |
| `Props/Theorems/Basics/HopperPair` | 4.1 | 0.4 | 1.3 |
| `Props/Theorems/PistonBasic/ForeverStickyPistonClock` | 4.1 | 0.0 | 1.2 |
| `Props/Theorems/PistonBasic/Overview` | 4.1 |  | 1.2 |
| `Props/Theorems/PistonBasic/Cycle` | 4.0 | 0.0 | 1.2 |
| `Props/Lemmas/NoteBlock` | 3.9 | 0.3 | 0.8 |
| `Props/Lemmas/RandomTick` | 3.9 | 0.0 | 1.2 |
| `Props/Lemmas/TorchBurnout` | 3.9 | 0.1 | 0.7 |
| `Props/Theorems/Analog/Index` | 3.9 |  | 1.2 |
| `Props/Theorems/Basics/TorchInverter` | 3.9 | 0.5 | 1.3 |
| `Props/Theorems/Pulse/Trace` | 3.9 | 0.1 | 1.3 |
| `Props/Lemmas/Plate` | 3.8 | 0.0 | 0.7 |
| `Props/Lemmas/Torch` | 3.7 | 0.1 | 0.7 |
| `Props/Theorems/Basics/LeverLamp` | 3.7 | 0.3 | 1.3 |
| `Props/Lemmas/ItemStackSize` | 3.6 | 1.1 | 0.9 |
| `Props/Theorems/Clock/ForeverComparatorFader` | 3.6 | 0.2 | 1.2 |
| `Props/Theorems/Hopper/TraceTicks` | 3.6 | 0.0 | 1.2 |
| `Props/Theorems/RailMisc/Overview` | 3.6 |  | 1.2 |
| `Props/Lemmas/Repeater` | 3.4 | 0.0 | 0.7 |
| `Props/Theorems/Arithmetic/SevenSegmentDecimal/Table` | 3.4 | 0.0 | 1.2 |
| `Props/Theorems/Clock/ForeverComparatorSubtraction` | 3.4 | 0.0 | 1.2 |
| `Props/Theorems/Clock/ForeverRepeaterClock` | 3.4 | 0.0 | 1.2 |
| `Props/Theorems/Clock/ForeverRepeaterLoop` | 3.4 | 0.0 | 1.2 |
| `Props/Theorems/Clock/ForeverTorchRing3` | 3.4 | 0.0 | 1.2 |
| `Props/Theorems/Clock/ForeverTorchRing5` | 3.4 | 0.0 | 1.2 |
| `Props/Theorems/Arithmetic/TwoBitAdder` | 3.3 | 0.0 | 1.2 |
| `Props/Theorems/Wire/Overview` | 3.3 |  | 1.2 |
| `Props/Lemmas/Lamp` | 3.1 | 0.0 | 0.7 |
| `Props/Lemmas/Observer` | 3.1 | 0.0 | 0.7 |
| `Props/Lemmas/Tick` | 3.1 | 0.0 | 0.7 |
| `Props/Theorems/Basics/Overview` | 3.1 |  | 1.2 |
| `Props/Lemmas/Lever` | 3.0 | 0.1 | 0.7 |
| `Props/Lemmas/RepeaterLock` | 2.9 | 0.0 | 0.7 |
| `Props/Lemmas/RepeaterPulse` | 2.7 | 0.0 | 0.7 |
| `Props/Theorems/Misc/Overview` | 0.4 |  | 0.1 |
| `Props/Theorems/Observer/Overview` | 0.4 |  | 0.1 |
| `Props/Theorems/Clock/Overview` | 0.3 |  | 0.1 |
| `Props/Theorems/Logic/Overview` | 0.3 |  | 0.1 |
<!-- table:end -->
