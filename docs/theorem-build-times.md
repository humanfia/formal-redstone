# What the proof files cost to check

Every file under `Redstone/Proof`, `Redstone/Lemmas`, `Redstone/Contraption` and
`Redstone/Theorems`, checked alone, with the time and the memory it takes. The table at the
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

"Before" is `origin/main` at `4c81a020`. "After" is this change merged with `origin/main` at
`cfb1510f`, which is what the table at the end shows. The model changed between the two
(support through shapes, sculk); on the model of `4c81a020` the change alone measured 3296 s
of CPU time, 1997 s of it kernel.

| | Before | After |
|---|---|---|
| CPU time of all proof files | 5253 s (88 min) | 3336 s (56 min) |
| of which kernel | 2983 s | 2035 s |
| slowest file | 228 s (`Arithmetic/FourBitAdderCells`) | 98 s (`Analog/Ladder`) |
| largest file | 6.4 GB (`PistonDoor/Compact3x3`) | 6.4 GB (the same file) |
| `lake build`, model and proofs (wall) | 19 min 6 s on 48 cores of another node | 12 min 36 s on 32 cores; the proof files alone 8 min 38 s |
| the same files on the runner of GitHub Actions: sum of Lake's times, slowest file | 8894 s, 460 s | 4000 s, 110 s |

No theorem was changed, shortened or removed, and no file was split: every statement is what
it was. The change is in how the command `checkpoints` writes its levels and proves its
lemmas (`Redstone/Proof/Tactic.lean`, `Redstone/Proof/Checkpoint.lean`), so it reaches all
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
| no file above about 3 minutes | reached: the slowest is 98 s on the cluster and 110 s on the CI runner (was 228 s, and 460 s on the runner) |
| no file above about 8 GB | held before and after: the largest is 6.4 GB |
| kernel time of all files cut in half | **not reached**: 2983 s to 2035 s, a third less. The CPU time of all files is 36 % less; on the CI runner the files take 55 % less time |
| CI for a change that touches no proof under about 15 minutes | reached when the model is unchanged, and not when all of it is rebuilt: see "CI" below |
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

The runs after it, with the caches filled, are in the next paragraph when they have been made.

What was not reached: a change to the model that rebuilds all of it takes the `model` job
about 17 minutes (9 to build, 7 to test), not 15. The test runner replays its 14486
scenarios one after the other on one of the four cores; running it on all four is a change
to `Difftest.lean`, which this work did not touch.

## The table

<!-- table:begin -->
| Files | 281 |
|---|---|
| CPU time of all files | 3336 s (56 min) |
| of which kernel (`type checking`) | 2035 s |
| Slowest file | 98 s (`Theorems/Analog/Ladder`) |
| Largest file | 6.4 GB (`Theorems/PistonDoor/Compact3x3`) |
| Files above 180 s | 0 |
| Files above 8 GB | 0 |
| Before: files, CPU time, kernel | 281, 5253 s (88 min), 2983 s |
| Before: slowest, largest | 228 s, 6.4 GB |
| Files in both measurements | 281 |

| File | CPU (s) | Kernel (s) | Peak memory (GB) | CPU before (s) | Memory before (GB) |
|---|---:|---:|---:|---:|---:|
| `Theorems/Analog/Ladder` | 97.6 | 90.3 | 3.1 | 154.9 | 3.5 |
| `Theorems/PistonDoor/Door3x3` | 97.4 | 90.0 | 5.8 | 137.6 | 5.9 |
| `Theorems/Clock/RepeaterLoop` | 83.5 | 77.1 | 3.0 | 84.1 | 2.9 |
| `Theorems/Arithmetic/FourBitAdderCells` | 73.8 | 66.4 | 2.2 | 227.9 | 3.2 |
| `Theorems/Arithmetic/FourBitAdder` | 59.7 | 53.3 | 2.1 | 161.6 | 2.8 |
| `Theorems/Clock/TorchRing3` | 58.8 | 53.2 | 3.4 | 73.7 | 3.5 |
| `Theorems/Clock/TorchRing5` | 47.9 | 42.1 | 3.4 | 70.7 | 3.6 |
| `Theorems/Arithmetic/TwoBitAdder/Low` | 47.6 | 41.3 | 1.8 | 131.8 | 2.5 |
| `Theorems/PistonDoor/Compact3x3` | 46.3 | 41.4 | 6.4 | 56.9 | 6.4 |
| `Theorems/Logic/XorComparator` | 44.3 | 39.7 | 3.1 | 48.2 | 3.1 |
| `Theorems/Clock/ComparatorFader` | 42.7 | 37.2 | 3.5 | 52.5 | 3.5 |
| `Theorems/Memory/RSNorCompact` | 41.0 | 30.1 | 1.5 | 105.7 | 2.1 |
| `Theorems/Clock/TorchBurnout` | 40.6 | 33.6 | 2.0 | 56.2 | 2.0 |
| `Lemmas/ShiftInvariant/Basic` | 38.7 | 1.1 | 1.7 | 37.1 | 1.7 |
| `Theorems/Memory/RSNorLatch` | 37.5 | 32.7 | 3.0 | 57.3 | 3.1 |
| `Theorems/Logic/Mux` | 37.3 | 31.1 | 2.1 | 59.0 | 2.3 |
| `Theorems/Hopper/FullStack` | 37.0 | 18.3 | 1.6 | 91.6 | 2.4 |
| `Theorems/Logic/Xor` | 36.7 | 31.8 | 2.3 | 46.1 | 2.3 |
| `Theorems/ContainerSignal/HopperClock` | 36.6 | 28.8 | 1.6 | 56.6 | 1.7 |
| `Theorems/Arithmetic/FourBitAdderMore` | 35.0 | 29.6 | 2.9 | 89.7 | 3.2 |
| `Theorems/Arithmetic/FullAdder` | 33.8 | 28.5 | 1.7 | 61.3 | 2.0 |
| `Theorems/Memory/AnalogMemory` | 33.4 | 25.9 | 2.3 | 64.9 | 2.5 |
| `Theorems/Logic/Or3` | 33.1 | 28.3 | 2.7 | 37.0 | 2.7 |
| `Theorems/Arithmetic/TwoBitAdder/High3` | 32.9 | 27.0 | 1.7 | 96.1 | 2.2 |
| `Theorems/Analog/CompareSubtract` | 32.7 | 27.8 | 2.3 | 51.0 | 2.4 |
| `Theorems/Logic/Xnor` | 31.9 | 27.4 | 2.3 | 40.8 | 2.3 |
| `Theorems/Arithmetic/TwoBitAdder/High2` | 31.5 | 25.6 | 1.7 | 87.0 | 2.2 |
| `Theorems/PistonDoor/Jeb2x2` | 31.0 | 26.6 | 3.1 | 40.0 | 3.2 |
| `Theorems/Pulse/FadeOutLonger` | 30.8 | 26.2 | 1.9 | 39.5 | 2.0 |
| `Theorems/Arithmetic/TwoBitAdder/High1` | 30.5 | 24.6 | 1.7 | 87.1 | 2.2 |
| `Theorems/Memory/JKFlipFlop` | 30.0 | 22.3 | 1.5 | 143.8 | 2.5 |
| `Theorems/PistonBasic/TwoPistonClock` | 30.0 | 24.9 | 3.2 | 34.1 | 3.2 |
| `Theorems/Pulse/Monostable` | 29.1 | 23.9 | 2.3 | 35.9 | 2.4 |
| `Theorems/ContainerSignal/ItemSorter` | 28.6 | 19.4 | 2.5 | 50.6 | 2.7 |
| `Theorems/Arithmetic/TwoBitAdder/High0` | 27.7 | 22.3 | 1.6 | 82.6 | 2.2 |
| `Theorems/Logic/SimultaneousXor` | 27.7 | 23.1 | 3.1 | 38.0 | 3.1 |
| `Theorems/Memory/TwoPistonTFF` | 26.5 | 21.9 | 2.0 | 36.7 | 2.1 |
| `Theorems/Pulse/ComparatorLimiter` | 24.5 | 19.3 | 2.0 | 32.3 | 2.1 |
| `Theorems/Logic/Majority3Others` | 24.0 | 18.9 | 1.5 | 47.1 | 1.7 |
| `Theorems/PistonDoor/Hidden2x1` | 23.6 | 19.1 | 2.9 | 30.1 | 2.9 |
| `Theorems/PistonDoor/Simple2x2` | 22.6 | 18.1 | 2.0 | 30.4 | 2.1 |
| `Theorems/Logic/XnorInverter` | 22.0 | 17.3 | 2.3 | 31.5 | 2.3 |
| `Theorems/PistonBasic/StickyPistonClock` | 21.7 | 16.7 | 3.1 | 22.8 | 3.1 |
| `Theorems/Logic/PistonXor` | 21.5 | 15.5 | 1.5 | 59.4 | 1.8 |
| `Proof/Smoke` | 20.4 | 15.9 | 4.9 | 21.0 | 4.9 |
| `Theorems/Arithmetic/TwoBitAdder/AtOnce` | 19.1 | 15.0 | 1.8 | 36.0 | 2.0 |
| `Theorems/Clock/ComparatorSubtraction` | 18.6 | 14.0 | 3.0 | 19.2 | 3.0 |
| `Theorems/Logic/Or` | 18.5 | 14.3 | 2.6 | 19.9 | 2.6 |
| `Theorems/Basics/DustDecay` | 18.3 | 14.6 | 4.1 | 19.1 | 4.0 |
| `Theorems/Pulse/LockLimiterDelays` | 17.6 | 12.3 | 1.5 | 31.3 | 1.5 |
| `Lemmas/ShiftInvariant/Piston` | 16.6 | 0.1 | 1.7 | 16.6 | 1.7 |
| `Theorems/Analog/MemoryCell` | 16.5 | 11.8 | 1.4 | 38.9 | 1.6 |
| `Theorems/Dropper/TorchTowerElevator` | 16.5 | 8.5 | 1.4 | 35.3 | 1.6 |
| `Theorems/Clock/RapidClock` | 15.9 | 10.0 | 2.2 | 22.0 | 2.3 |
| `Theorems/ContainerSignal/DropperTFF` | 15.9 | 11.3 | 2.0 | 24.3 | 2.0 |
| `Theorems/Analog/FadingLoop` | 15.3 | 9.9 | 2.2 | 19.6 | 2.3 |
| `Theorems/Memory/DFlipFlop` | 15.2 | 9.3 | 1.4 | 51.0 | 1.7 |
| `Theorems/Logic/And3` | 15.0 | 9.4 | 1.4 | 28.3 | 1.5 |
| `Theorems/PistonDoor/Hidden1x2` | 15.0 | 10.8 | 2.2 | 22.8 | 2.2 |
| `Theorems/Arithmetic/HalfAdder` | 14.9 | 10.3 | 1.5 | 23.8 | 1.6 |
| `Theorems/Logic/Majority3` | 14.7 | 10.3 | 1.5 | 25.0 | 1.6 |
| `Theorems/Pulse/FadeOutExtender` | 14.4 | 10.0 | 1.4 | 19.2 | 1.5 |
| `Theorems/Basics/RSLatch` | 14.1 | 10.1 | 2.9 | 17.5 | 2.9 |
| `Theorems/Hopper/DustLock` | 13.9 | 8.6 | 2.4 | 29.4 | 2.5 |
| `Theorems/Memory/Counter3` | 13.9 | 8.2 | 1.4 | 38.4 | 1.6 |
| `Theorems/RailMisc/PoweredRailBothWays` | 13.5 | 9.9 | 2.8 | 15.2 | 2.8 |
| `Theorems/Clock/RepeaterRing` | 13.3 | 6.2 | 2.2 | 32.7 | 2.4 |
| `Theorems/Pulse/LockLimiter` | 13.0 | 8.0 | 1.5 | 21.2 | 1.6 |
| `Theorems/Memory/AnalogMemoryWrite` | 12.6 | 7.6 | 1.4 | 37.7 | 1.6 |
| `Lemmas/Comparator` | 12.5 | 0.2 | 1.1 | 10.8 | 1.0 |
| `Lemmas/Dust` | 12.5 | 1.6 | 1.7 | 13.4 | 1.7 |
| `Theorems/Analog/MaxLines` | 11.8 | 7.9 | 1.6 | 16.2 | 1.6 |
| `Theorems/ContainerSignal/ItemSorter41` | 11.7 | 5.8 | 2.4 | 19.1 | 2.4 |
| `Theorems/Logic/SimultaneousAnd` | 11.6 | 6.9 | 1.4 | 18.9 | 1.5 |
| `Theorems/Pulse/BlockDualEdge` | 11.4 | 7.3 | 2.0 | 13.4 | 2.0 |
| `Lemmas/Piston` | 11.1 | 0.3 | 0.9 | 12.0 | 0.9 |
| `Theorems/Analog/Sources` | 11.0 | 6.5 | 1.4 | 13.9 | 1.4 |
| `Theorems/Hopper/FurnaceSlots` | 10.9 | 7.1 | 1.6 | 11.0 | 1.6 |
| `Theorems/Logic/Implies` | 10.8 | 6.8 | 1.9 | 12.6 | 1.9 |
| `Theorems/Pulse/TorchFallingEdge` | 10.8 | 6.6 | 2.0 | 12.6 | 2.0 |
| `Theorems/Wire/DiagonalCut` | 10.5 | 6.4 | 2.0 | 12.0 | 2.0 |
| `Theorems/Basics/RepeaterClock` | 10.3 | 5.6 | 2.3 | 12.8 | 2.3 |
| `Theorems/Clock/TorchRepeater` | 10.3 | 4.6 | 2.2 | 23.7 | 2.3 |
| `Theorems/Wire/DustRedirect` | 10.2 | 5.9 | 3.4 | 11.2 | 3.4 |
| `Theorems/Hopper/Chain` | 9.9 | 4.6 | 1.3 | 13.2 | 1.4 |
| `Theorems/Pulse/PistonLimiter` | 9.7 | 5.0 | 1.4 | 17.3 | 1.5 |
| `Theorems/Hopper/Composter` | 9.6 | 4.6 | 1.4 | 11.8 | 1.4 |
| `Theorems/Pulse/FallingEdgeLock` | 9.6 | 5.0 | 1.4 | 13.6 | 1.4 |
| `Theorems/Memory/TorchRepeaterTFF` | 9.4 | 4.6 | 1.4 | 24.6 | 1.6 |
| `Theorems/Pulse/RepeaterStretch` | 9.1 | 3.4 | 2.2 | 12.4 | 2.2 |
| `Theorems/Arithmetic/Decoder` | 8.9 | 4.9 | 1.5 | 13.6 | 1.5 |
| `Theorems/Dropper/Crafter` | 8.9 | 4.7 | 1.6 | 11.2 | 1.6 |
| `Theorems/Dropper/Elevator` | 8.9 | 3.3 | 1.3 | 15.5 | 1.4 |
| `Theorems/ContainerSignal/Fullness` | 8.8 | 3.1 | 2.3 | 10.5 | 2.3 |
| `Theorems/PistonStructure/FlyingMachineStop` | 8.8 | 4.6 | 1.4 | 10.0 | 1.4 |
| `Theorems/Pulse/RepeaterExtender` | 8.6 | 4.5 | 1.4 | 13.4 | 1.5 |
| `Theorems/Arithmetic/SevenSegment` | 8.5 | 4.3 | 1.5 | 12.0 | 1.5 |
| `Theorems/ContainerSignal/DropperHopperPulse` | 8.5 | 3.9 | 1.3 | 11.6 | 1.4 |
| `Theorems/Memory/ForeverTorchRepeaterTFF` | 8.5 | 4.4 | 1.4 | 23.0 | 1.5 |
| `Theorems/PistonStructure/FlyingMachine` | 8.5 | 4.5 | 1.4 | 9.0 | 1.4 |
| `Theorems/Wire/DustRange` | 8.5 | 4.0 | 2.8 | 9.6 | 2.9 |
| `Lemmas/ShiftInvariant` | 8.4 | 0.3 | 1.4 | 8.6 | 1.4 |
| `Theorems/PistonStructure/FlyingMachineWest` | 8.4 | 4.4 | 1.4 | 8.9 | 1.4 |
| `Theorems/Dropper/ObserverClockElevator` | 8.3 | 3.8 | 1.4 | 11.4 | 1.4 |
| `Theorems/Analog/SubtractionChain` | 8.2 | 4.1 | 1.4 | 15.2 | 1.4 |
| `Theorems/Memory/RippleCounter` | 8.2 | 3.5 | 1.3 | 17.7 | 1.4 |
| `Theorems/Observer/WatchesComposter` | 8.2 | 3.5 | 1.4 | 10.6 | 1.4 |
| `Theorems/Observer/DustPower` | 8.1 | 4.2 | 1.9 | 10.2 | 1.9 |
| `Theorems/Wire/SlabStaircase` | 8.1 | 4.3 | 1.5 | 9.5 | 1.5 |
| `Theorems/Logic/And` | 7.9 | 3.6 | 1.4 | 10.3 | 1.4 |
| `Lemmas/ContainerSignal` | 7.8 | 0.3 | 1.3 | 7.0 | 1.3 |
| `Theorems/Analog/Composter` | 7.8 | 3.7 | 1.3 | 9.7 | 1.4 |
| `Theorems/Analog/Inverter` | 7.8 | 3.7 | 1.3 | 12.2 | 1.4 |
| `Theorems/Analog/Max` | 7.8 | 3.6 | 1.4 | 12.4 | 1.4 |
| `Theorems/PistonDoor/DoubleDoor` | 7.8 | 4.1 | 2.0 | 8.7 | 2.0 |
| `Theorems/RailMisc/ActivatorRailLine` | 7.8 | 4.2 | 1.9 | 8.5 | 1.9 |
| `Theorems/Logic/PistonAnd` | 7.7 | 3.3 | 1.4 | 12.8 | 1.4 |
| `Theorems/PistonBasic/BlockDropping` | 7.7 | 3.7 | 1.3 | 8.9 | 1.4 |
| `Theorems/Memory/ForeverRippleCounter` | 7.6 | 3.2 | 1.3 | 17.4 | 1.4 |
| `Theorems/Memory/PistonTFF` | 7.6 | 3.5 | 1.4 | 11.5 | 1.4 |
| `Theorems/RailMisc/PoweredRailLine` | 7.6 | 4.1 | 1.9 | 8.4 | 1.9 |
| `Proof/QuiescentBE` | 7.5 | 0.2 | 1.4 | 7.4 | 1.4 |
| `Theorems/Memory/RepeaterLatch` | 7.5 | 2.6 | 1.3 | 18.6 | 1.5 |
| `Lemmas/Light` | 7.3 | 3.7 | 1.6 | 7.8 | 1.6 |
| `Theorems/Memory/PistonMemoryBit` | 7.3 | 3.1 | 1.3 | 10.4 | 1.4 |
| `Theorems/PistonStructure/PushLimit` | 7.3 | 2.6 | 2.4 | 8.1 | 2.4 |
| `Theorems/Dropper/CrafterDisabledSlots` | 7.1 | 3.2 | 1.8 | 8.3 | 1.8 |
| `Theorems/Dropper/SeveralSlots` | 7.1 | 2.7 | 1.3 | 8.4 | 1.3 |
| `Theorems/PistonStructure/StickyPull` | 7.1 | 2.5 | 2.1 | 7.7 | 2.2 |
| `Theorems/ContainerSignal/DropperPair` | 7.0 | 2.8 | 1.3 | 9.5 | 1.4 |
| `Theorems/Analog/SideInput` | 6.9 | 2.9 | 1.4 | 11.0 | 1.4 |
| `Theorems/ContainerSignal/ItemCounter` | 6.9 | 2.6 | 1.4 | 9.2 | 1.4 |
| `Theorems/Logic/Nand` | 6.9 | 2.8 | 1.4 | 8.4 | 1.4 |
| `Theorems/PistonBasic/PushLimit` | 6.7 | 2.1 | 2.3 | 8.0 | 2.4 |
| `Theorems/PistonStructure/ZeroTick` | 6.6 | 1.8 | 2.3 | 7.0 | 2.3 |
| `Theorems/Analog/Cake` | 6.4 | 2.5 | 1.3 | 7.7 | 1.4 |
| `Theorems/PistonBasic/DoubleExtender` | 6.4 | 2.6 | 1.4 | 7.6 | 1.4 |
| `Theorems/Analog/Stored` | 6.3 | 2.4 | 1.4 | 7.1 | 1.4 |
| `Theorems/Memory/CopperBulbTFF` | 6.3 | 1.5 | 1.3 | 9.3 | 1.4 |
| `Theorems/Observer/MovedByPiston` | 6.3 | 2.2 | 1.4 | 7.2 | 1.4 |
| `Theorems/Wire/DotCross` | 6.3 | 1.6 | 2.2 | 7.5 | 2.2 |
| `Theorems/Analog/Thermometer` | 6.2 | 2.2 | 1.3 | 10.2 | 1.4 |
| `Theorems/PistonStructure/SlimeStructure` | 6.2 | 1.7 | 2.1 | 7.0 | 2.1 |
| `Theorems/Pulse/ButtonPulse` | 6.2 | 1.8 | 1.3 | 8.9 | 1.4 |
| `Theorems/Wire/TorchLadder` | 6.2 | 2.3 | 1.4 | 8.4 | 1.4 |
| `Lemmas/PistonMotion` | 6.1 | 0.2 | 0.8 | 6.4 | 0.8 |
| `Theorems/Logic/Nor` | 6.1 | 2.1 | 1.3 | 7.5 | 1.4 |
| `Proof/Literals` | 6.0 | 0.0 | 1.3 | 6.3 | 1.3 |
| `Theorems/PistonDoor/Airlock` | 6.0 | 2.0 | 1.4 | 7.9 | 1.4 |
| `Proof/Tactic` | 5.8 | 0.0 | 1.3 | 4.6 | 1.3 |
| `Theorems/Hopper/ChestPipe` | 5.8 | 1.4 | 1.3 | 9.1 | 1.3 |
| `Theorems/Hopper/PairOrder` | 5.7 | 1.4 | 1.3 | 6.3 | 1.3 |
| `Theorems/Hopper/Locking` | 5.6 | 1.4 | 1.3 | 9.1 | 1.3 |
| `Theorems/Observer/UpdateDetector` | 5.6 | 1.7 | 1.3 | 6.6 | 1.3 |
| `Theorems/PistonBasic/Upward` | 5.6 | 1.9 | 1.3 | 6.2 | 1.4 |
| `Theorems/PistonStructure/HoneyStructure` | 5.6 | 1.2 | 2.2 | 5.8 | 2.1 |
| `Theorems/RailMisc/PoweredRailSlope` | 5.6 | 2.1 | 1.5 | 5.9 | 1.6 |
| `Theorems/Wire/DustIntoBlock` | 5.6 | 1.7 | 1.4 | 6.2 | 1.4 |
| `Contraption/PistonDoor` | 5.5 | 0.1 | 1.3 | 4.7 | 1.3 |
| `Lemmas/ShiftInvariant/Diode` | 5.5 | 0.1 | 1.3 | 5.6 | 1.3 |
| `Theorems/Dropper/IntoContainer` | 5.5 | 1.3 | 1.3 | 6.7 | 1.3 |
| `Theorems/Observer/NoRetrigger` | 5.5 | 1.7 | 1.3 | 6.9 | 1.3 |
| `Theorems/Observer/WatchesBulb` | 5.5 | 1.6 | 1.3 | 6.7 | 1.3 |
| `Theorems/PistonBasic/Downward` | 5.5 | 1.7 | 1.3 | 6.0 | 1.3 |
| `Theorems/Pulse/DualEdge` | 5.5 | 1.5 | 1.3 | 6.5 | 1.4 |
| `Theorems/Wire/RepeaterChain` | 5.5 | 1.3 | 1.3 | 9.8 | 1.4 |
| `Theorems/Analog/Delay` | 5.4 | 0.8 | 2.1 | 6.3 | 2.1 |
| `Theorems/Dropper/FullTarget` | 5.4 | 0.9 | 2.1 | 6.1 | 2.1 |
| `Theorems/Dropper/HopperLoop` | 5.4 | 1.2 | 1.4 | 6.1 | 1.3 |
| `Theorems/Hopper/Bounce` | 5.4 | 1.1 | 1.3 | 5.9 | 1.3 |
| `Theorems/PistonDoor/ButtonDoors` | 5.4 | 0.8 | 2.2 | 7.0 | 2.2 |
| `Theorems/PistonDoor/LeverDoors` | 5.4 | 1.0 | 2.2 | 5.7 | 2.2 |
| `Theorems/RailMisc/TripwireHooks` | 5.4 | 1.5 | 1.4 | 7.3 | 1.4 |
| `Theorems/Wire/TorchTower` | 5.4 | 1.7 | 1.3 | 6.8 | 1.3 |
| `Theorems/Observer/Doorbell` | 5.3 | 1.8 | 1.4 | 5.5 | 1.4 |
| `Theorems/PistonStructure/SlimeHoney` | 5.3 | 1.6 | 1.4 | 5.8 | 1.4 |
| `Theorems/RailMisc/Openables` | 5.3 | 0.9 | 2.2 | 5.6 | 2.2 |
| `Proof/Quiescent` | 5.2 | 0.1 | 1.3 | 5.1 | 1.3 |
| `Theorems/Observer/PistonWatched` | 5.2 | 1.2 | 1.3 | 6.0 | 1.3 |
| `Theorems/ContainerSignal/BarrelFilling` | 5.1 | 1.1 | 1.4 | 6.8 | 1.4 |
| `Theorems/PistonBasic/Horizontal` | 5.1 | 1.4 | 1.3 | 5.6 | 1.3 |
| `Theorems/PistonBasic/QuasiConnectivity` | 5.1 | 1.4 | 1.4 | 5.4 | 1.4 |
| `Theorems/RailMisc/TargetRedirect` | 5.1 | 1.4 | 1.4 | 6.6 | 1.4 |
| `Theorems/Analog/ThroughBlock` | 5.0 | 1.2 | 1.3 | 5.4 | 1.3 |
| `Theorems/Hopper/BrewingStandSlots` | 5.0 | 1.0 | 1.3 | 4.9 | 1.3 |
| `Theorems/Observer/RepeaterLock` | 5.0 | 1.1 | 1.3 | 6.3 | 1.3 |
| `Theorems/PistonBasic/Immovable` | 5.0 | 1.1 | 1.3 | 5.3 | 1.3 |
| `Theorems/PistonStructure/DustEventOrder` | 5.0 | 1.3 | 1.4 | 5.1 | 1.4 |
| `Theorems/Analog/CopperBulb` | 4.9 | 1.2 | 1.3 | 5.9 | 1.3 |
| `Theorems/Clock/ForeverTorchBurnout` | 4.9 | 0.1 | 1.3 | 4.8 | 1.3 |
| `Theorems/PistonBasic/BudSwitch` | 4.9 | 1.1 | 1.3 | 5.4 | 1.3 |
| `Theorems/RailMisc/NoteBlock` | 4.9 | 1.3 | 1.3 | 5.4 | 1.3 |
| `Lemmas/AnalogSource` | 4.8 | 0.1 | 1.2 | 4.1 | 1.2 |
| `Theorems/Basics/RepeaterDelay` | 4.8 | 1.0 | 1.3 | 5.8 | 1.3 |
| `Theorems/Hopper/DoubleChest` | 4.8 | 0.9 | 1.3 | 6.7 | 1.3 |
| `Theorems/PistonBasic/RedstoneBlockLamp` | 4.8 | 1.1 | 1.3 | 5.3 | 1.3 |
| `Theorems/RailMisc/LampAndBulb` | 4.8 | 1.1 | 1.3 | 5.6 | 1.3 |
| `Lemmas/ShiftInvariant/Simple` | 4.7 | 0.0 | 1.3 | 4.9 | 1.3 |
| `Theorems/Dropper/QuasiConnectivity` | 4.7 | 0.8 | 1.3 | 5.6 | 1.3 |
| `Proof/Translate` | 4.6 | 0.0 | 1.3 | 4.4 | 1.3 |
| `Theorems/RailMisc/MixedRailLine` | 4.6 | 1.1 | 1.4 | 5.3 | 1.4 |
| `Lemmas/ShiftInvariant/Dust` | 4.5 | 0.0 | 1.3 | 4.6 | 1.3 |
| `Theorems/Basics/StickyPiston` | 4.5 | 0.9 | 1.3 | 4.9 | 1.3 |
| `Theorems/Logic/NotSide` | 4.5 | 0.8 | 1.3 | 4.8 | 1.3 |
| `Theorems/Logic/NotTop` | 4.5 | 0.8 | 1.3 | 4.8 | 1.3 |
| `Theorems/Observer/Chain` | 4.5 | 0.8 | 1.3 | 5.1 | 1.3 |
| `Theorems/RailMisc/RailJunction` | 4.5 | 0.9 | 1.3 | 5.6 | 1.3 |
| `Theorems/Wire/LeverOnBlock` | 4.5 | 0.9 | 1.4 | 5.1 | 1.4 |
| `Theorems/Wire/RepeaterIntoBlock` | 4.5 | 0.9 | 1.3 | 5.3 | 1.4 |
| `Lemmas/Conduction` | 4.4 | 0.2 | 0.8 | 3.5 | 0.7 |
| `Theorems/Arithmetic/TwoBitAdder/Layout` | 4.4 | 0.9 | 1.5 | 4.4 | 1.5 |
| `Theorems/Observer/LeverPulse` | 4.4 | 0.7 | 1.3 | 5.0 | 1.3 |
| `Theorems/PistonBasic/UpdateOrder` | 4.4 | 0.8 | 1.3 | 4.7 | 1.3 |
| `Theorems/PistonStructure/BlockEventOrder` | 4.4 | 0.8 | 1.3 | 4.7 | 1.3 |
| `Theorems/Observer/StrongPower` | 4.3 | 0.6 | 1.3 | 4.8 | 1.3 |
| `Theorems/Observer/VerticalChain` | 4.3 | 0.7 | 1.3 | 5.0 | 1.3 |
| `Theorems/RailMisc/Bell` | 4.3 | 0.8 | 1.3 | 4.5 | 1.3 |
| `Lemmas/Hopper` | 4.2 | 0.1 | 0.8 | 4.2 | 0.8 |
| `Proof/Checkpoint` | 4.2 | 0.1 | 1.1 | 3.7 | 1.1 |
| `Theorems/Observer/Clock` | 4.2 | 0.6 | 1.3 | 4.4 | 1.3 |
| `Theorems/Observer/NoteBlockTuned` | 4.2 | 0.6 | 1.3 | 4.7 | 1.3 |
| `Theorems/Basics/HopperPair` | 4.1 | 0.5 | 1.3 | 4.3 | 1.3 |
| `Lemmas/Dropper` | 4.0 | 0.0 | 0.7 | 3.4 | 0.7 |
| `Lemmas/ShiftInvariant/Torch` | 4.0 | 0.0 | 1.3 | 4.1 | 1.3 |
| `Theorems/Basics/TorchInverter` | 4.0 | 0.5 | 1.3 | 4.2 | 1.3 |
| `Theorems/PistonBasic/BreaksWhenPushed` | 4.0 | 0.4 | 1.3 | 4.1 | 1.3 |
| `Theorems/RailMisc/PlacedSensors` | 4.0 | 0.4 | 1.3 | 4.6 | 1.3 |
| `Theorems/Basics/LeverLamp` | 3.9 | 0.3 | 1.3 | 3.9 | 1.3 |
| `Theorems/Dropper/DispenserTrigger` | 3.9 | 0.4 | 1.3 | 4.2 | 1.3 |
| `Theorems/RailMisc/IdleSensors` | 3.9 | 0.5 | 1.3 | 4.1 | 1.3 |
| `Lemmas/Button` | 3.8 | 0.0 | 0.7 | 3.1 | 0.7 |
| `Lemmas/CopperBulb` | 3.8 | 0.0 | 0.7 | 3.0 | 0.7 |
| `Lemmas/Rail` | 3.8 | 0.1 | 0.8 | 4.1 | 0.8 |
| `Theorems/Arithmetic/Cell` | 3.8 | 0.0 | 1.3 | 3.7 | 1.3 |
| `Theorems/Clock/ForeverComparatorFader` | 3.8 | 0.0 | 1.2 | 3.5 | 1.2 |
| `Theorems/Memory/Observe` | 3.8 | 0.1 | 1.2 | 3.6 | 1.2 |
| `Theorems/RailMisc/DripleafReset` | 3.8 | 0.4 | 1.3 | 4.0 | 1.3 |
| `Lemmas/Door` | 3.7 | 0.0 | 0.7 | 3.1 | 0.7 |
| `Proof/Build` | 3.7 | 0.0 | 1.3 | 3.7 | 1.3 |
| `Theorems/Hopper/Common` | 3.7 | 0.0 | 1.3 | 3.6 | 1.3 |
| `Lemmas/Crafter` | 3.6 | 0.0 | 0.7 | 2.9 | 0.7 |
| `Theorems/Analog/Common` | 3.6 | 0.0 | 1.3 | 3.5 | 1.2 |
| `Theorems/Clock/ForeverTorchRing3` | 3.6 | 0.0 | 1.2 | 3.4 | 1.3 |
| `Theorems/Pulse/Trace` | 3.6 | 0.1 | 1.3 | 3.6 | 1.2 |
| `Proof/Circuit` | 3.5 |  | 1.2 | 3.5 | 1.2 |
| `Theorems/Arithmetic/TwoBitAdder` | 3.5 | 0.0 | 1.2 | 3.5 | 1.2 |
| `Theorems/Clock/ForeverComparatorSubtraction` | 3.5 | 0.0 | 1.2 | 3.4 | 1.2 |
| `Theorems/Clock/ForeverRepeaterLoop` | 3.5 | 0.0 | 1.2 | 3.5 | 1.2 |
| `Theorems/Dropper/Basic` | 3.5 | 0.0 | 1.2 | 3.4 | 1.2 |
| `Theorems/Hopper/CycleStamps` | 3.5 | 0.0 | 1.2 | 3.6 | 1.2 |
| `Theorems/Memory/ForeverCopperBulbTFF` | 3.5 | 0.0 | 1.2 | 3.5 | 1.3 |
| `Theorems/Observer/ForeverClock` | 3.5 | 0.0 | 1.2 | 3.4 | 1.2 |
| `Theorems/PistonBasic/ForeverStickyPistonClock` | 3.5 | 0.0 | 1.2 | 3.5 | 1.2 |
| `Theorems/PistonBasic/ForeverTwoPistonClock` | 3.5 | 0.0 | 1.2 | 3.5 | 1.2 |
| `Lemmas/NoteBlock` | 3.4 | 0.1 | 0.8 | 3.5 | 0.8 |
| `Theorems/Clock/ForeverRepeaterClock` | 3.4 | 0.0 | 1.2 | 3.4 | 1.2 |
| `Theorems/Clock/ForeverTorchRing5` | 3.4 | 0.0 | 1.2 | 3.5 | 1.3 |
| `Theorems/ContainerSignal/Overview` | 3.4 |  | 1.2 | 3.3 | 1.2 |
| `Theorems/Hopper/TraceTicks` | 3.4 | 0.0 | 1.2 | 3.4 | 1.2 |
| `Theorems/Memory/ForeverPistonTFF` | 3.4 | 0.0 | 1.2 | 3.6 | 1.3 |
| `Theorems/Memory/Index` | 3.4 |  | 1.2 | 3.3 | 1.2 |
| `Theorems/PistonBasic/Cycle` | 3.4 | 0.0 | 1.2 | 3.3 | 1.2 |
| `Theorems/PistonBasic/Overview` | 3.4 |  | 1.2 | 3.4 | 1.2 |
| `Theorems/PistonDoor3x3` | 3.4 | 0.0 | 1.2 | 3.4 | 1.2 |
| `Lemmas/ItemStackSize` | 3.3 | 1.1 | 0.9 | 3.4 | 0.9 |
| `Theorems/Analog/Index` | 3.3 |  | 1.2 | 3.5 | 1.2 |
| `Theorems/RailMisc/Overview` | 3.3 |  | 1.2 | 3.5 | 1.2 |
| `Lemmas/Plate` | 3.1 | 0.0 | 0.7 | 3.2 | 0.7 |
| `Lemmas/TorchBurnout` | 3.1 | 0.1 | 0.7 | 3.1 | 0.7 |
| `Lemmas/Observer` | 3.0 | 0.0 | 0.7 | 3.1 | 0.7 |
| `Lemmas/Torch` | 3.0 | 0.0 | 0.7 | 3.0 | 0.7 |
| `Lemmas/Lever` | 2.9 | 0.1 | 0.7 | 3.1 | 0.7 |
| `Lemmas/Lamp` | 2.8 | 0.0 | 0.7 | 2.8 | 0.7 |
| `Lemmas/Repeater` | 2.8 | 0.0 | 0.7 | 2.9 | 0.7 |
| `Lemmas/RepeaterLock` | 2.8 | 0.0 | 0.7 | 3.0 | 0.7 |
| `Lemmas/RepeaterPulse` | 2.6 | 0.0 | 0.7 | 2.7 | 0.7 |
| `Lemmas/Tick` | 2.4 | 0.0 | 0.7 | 2.6 | 0.7 |
| `Proof/Axioms` | 1.4 | 0.0 | 0.6 | 1.6 | 0.6 |
| `Theorems/Logic/Overview` | 0.4 |  | 0.1 | 0.4 | 0.1 |
| `Theorems/Clock/Overview` | 0.3 |  | 0.1 | 0.4 | 0.1 |
| `Theorems/Observer/Overview` | 0.3 |  | 0.1 | 0.3 | 0.1 |
<!-- table:end -->
