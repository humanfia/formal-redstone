# How to prove a circuit

This directory is the proof foundation: what a file under `Redstone/Props/Theorems` needs to state
and prove what a concrete circuit does, game tick by game tick, with nothing trusted but the
Lean kernel. `docs/proof-feasibility.md` has the measurements that led to the method; this
file is the how-to.

| File | What it has |
|---|---|
| `Circuit.lean` | The one import: everything below. |
| `Build.lean` | `Level.ofCells` (a level from a list of blocks) and the observations: `blocksAt`, `powered`, `signalTo`, `emits`, `dustPower`, `pending`, `itemCount`. |
| `Checkpoint.lean` | `Level.beqBlocks` with `Level.eq_of_beqBlocks` (the comparison of two levels, and its soundness), the form of a checkpoint (`Level.withWorlds`, `World.ofTree`, `Level.eq_withWorlds`), and the lemmas that join per-tick equations into a run. |
| `Tactic.lean` | `circuit_decide`, `lit%`, `blk%`, the command `checkpoints`, and `check_literals`. |
| `Quiescent.lean` | "a level at rest stays as it is for ever"; the time shifts `Level.shift` and `Level.shiftStamped`, the cycle certificates `Rules.Cycle`, `Rules.CycleStamped` and `Rules.CycleUpToRandom`, and the conditional periodicity theorems. |
| `QuiescentBE.lean` | `Level.QuiescentBE`: rest for levels with hoppers that have nothing to do, and "it stays as it is for ever" under the rules of the game. Not in `Circuit.lean`: import it too. |
| `Translate.lean` | `Level.translate`, the certificate `Rules.Glide` for a machine that moves, and what is and is not known about a frame rule. |
| `Frame.lean` | The frame rule for independent regions stated (`FrameConjecture`), refuted at distance 2 (`not_frameConjecture_one`), checked on one level at distance 3, and why it is not proved. The `Theorems/Frame/StableLamp.lean` counterexample also covers initially update-stable regions at distance 2. Not in `Circuit.lean`. |
| `Literals.lean` | The regression test of the literal machinery: the default state of every block is written out and read back. |
| `Smoke.lean` | The regression guard of the model (one evaluation per theorem; not the method for new theorems). |

Two files that this directory needs are with the definitions, because the specifications use them
too: `Redstone/Defs/Observations.lean` defines `Level.Quiescent`, `Level.occupied` and `Level.SameBlocks`, and `Redstone/Defs/Axioms.lean`
has `assert_standard_axioms`. `Circuit.lean` imports both.

The eight files of `Redstone/Props/Theorems/Basics` are complete examples: lever and lamp, torch
inverter, repeater delay, dust decay, RS latch, sticky piston, hopper pair, repeater clock.
`Redstone/Props/Lemmas/Repeater.lean` is the example of generic lemmas about one component. The
table at the end of this file lists every directory of theorems.

## The method in one paragraph

Compiled code plays the schedule and gives the level after every game tick; each of these
levels becomes a definition, written out (a *checkpoint*). The kernel then checks, one game
tick at a time, that a tick takes each checkpoint to the next: it evaluates the tick and
compares the result with the checkpoint, part by part (`Level.eq_withWorlds`; for two levels
you compare yourself, `Level.beqBlocks` with `Level.eq_of_beqBlocks`). The per-tick equations
are joined into equations
about the run by lemmas applied to the *names* of the checkpoints. A theorem about the circuit
rewrites the run to a checkpoint and lets the kernel read the fact off the literal. Compiled
code is never trusted: it only proposes the right-hand sides.

## A complete example

```lean
import Redstone.Props.Proof.Circuit

set_option Elab.async false          -- required: `circuit_decide` refuses to run without it

namespace Redstone.Theorems.Basics.LeverLamp

def lever : Pos := ⟨0, 1, 0⟩
def lamp : Pos := ⟨1, 1, 0⟩

/-- A lever on a stone block, with a redstone lamp next to the lever. -/
def circuit : Level :=
  .ofCells [(⟨0, 0, 0⟩, .plain .stone), (lever, .lever ⟨.floor, .north, false⟩),
    (lamp, .redstoneLamp ⟨false⟩)]

/-- The lever is used before game tick 1 and again before game tick 3; seven game ticks. -/
def schedule : Schedule := .first [.use lever .up] 2 ++ .first [.use lever .up] 5

checkpoints state := schedule from circuit

theorem lamp_off_delay :
    (rules.runSchedule (schedule.take 5) circuit).blockAt lamp = .redstoneLamp ⟨true⟩ ∧
      (rules.runSchedule (schedule.take 6) circuit).blockAt lamp = .redstoneLamp ⟨false⟩ ∧
      (rules.runSchedule (schedule.take 6) circuit).overflow = false := by
  rw [state_run_5, state_run_6]
  circuit_decide

assert_standard_axioms lamp_off_delay

theorem lamp_stays_dark (n : ℕ) :
    (rules.steps n (rules.runSchedule schedule circuit)).blockAt lamp = .redstoneLamp ⟨false⟩ := by
  rw [state_run, rules.blockAt_steps_of_quiescent (by circuit_decide)]
  circuit_decide

assert_standard_axioms lamp_stays_dark

end Redstone.Theorems.Basics.LeverLamp
```

`checkpoints state := schedule from circuit` takes the *names* of a `Schedule` and a `Level`
and adds, for `k` from 1 to the length `n` of the schedule:

* `state_k : Level`: the level after `k` game ticks, as a literal;
* `state_step_k : rules.stepWith (schedule.inputsAt (k - 1)) state_(k-1) = state_k`, with the
  initial level in place of `state_0`: one game tick, checked by the kernel;
* `state_run_k : rules.runSchedule (schedule.take k) circuit = state_k`;
* `state_run : rules.runSchedule schedule circuit = state_n`.

* `state_length : schedule.length = n`.

A checkpoint is not printed as one term. It is `Level.withWorlds rest world lightWorld`
(`Checkpoint.lean`): the blocks, and the blocks as the light engine last saw them, are
constants of their own, `state_world_1`, `state_world_2`, ..., each the trie of its cells
written out in constructors, and all the checkpoints with the same blocks share one. `rest`
is every other field written out. The kernel reads a block from such a world as it is
written; and a game tick that changes no block adds no world and compares none (the kernel
finds the world after the tick to be the constant it was before). The command also writes
out, once,

* the schedule: `state_inputs`, with `state_inputs_eq : schedule = state_inputs`, when no
  input of it is a `summon`;
* the level the run starts from, unless that is a checkpoint already: `state_start`, with
  `state_start_eq : circuit = state_start`. A later `checkpoints` from the same level, in
  this file or in one that imports it, starts from that literal, and `circuit_decide`
  rewrites the level to it in the statements it proves. So a level given as
  `Level.ofCells [...]` is built by the kernel once in a file, not once for every run and
  every theorem that comes after the first `checkpoints`.

None of this changes what the lemmas say: `state_step_k`, `state_run_k` and `state_run` are
about `schedule` and `circuit` as the file defines them.

It checks its lemmas one after the other, fails if a level along the run has an entity, and
fails unless `state_run` depends on the standard axioms only. `checkpoints (timing) state :=
...` also prints how long each tick took; use it while writing a file, and remove it before
committing.

## Writing the level

* `Level.ofCells cells blockEntities` is a **raw load**: blocks are put in place with no
  reaction, at game time zero. A block with a block entity gets a fresh one unless the second
  argument gives it; ticking block entities (hoppers) tick in the order of the list.
* Say what the raw load assumes. Prove `circuit.Quiescent` when it holds; when the level
  cannot be quiescent (a hopper), say so.
* A raw level must be a state the game can be in. Dust has a shape and a power, a torch is
  lit or not, a latch is in one of its states: if you write them by hand, check them. The
  safe way is to let the model build the circuit: place the blocks with `.set` inputs in a
  scratch file, let it settle, and print the world (`#eval IO.println (repr l.world)`);
  `Redstone/Props/Theorems/Basics/RSLatch.lean` was written that way.
* Write block states with constructors (`.lever ⟨.floor, .north, false⟩`) or with
  `blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"`, which
  parses the string when the file is elaborated. `blk%` wants every property. Never use
  `Block.parse?` in a definition the kernel evaluates.
* Every block can be a checkpoint. A field whose name is a keyword of Lean (the property
  `open` of doors, trapdoors, fence gates and barrels, declared as `«open»`) is written in
  `«»` by `checkpoints`, `lit%` and `blk%`; in a block you write by hand, write it so too:
  `{ facing := .north, «open» := false, ... }`. `Redstone/Props/Proof/Literals.lean` checks the
  default state of every block; `Redstone/Props/Theorems/RailMisc/Openables.lean` is a circuit
  with such blocks.
* A schedule is a list of input lists, one per game tick: `Schedule.first inputs n` (the
  inputs, then `n` game ticks), `Schedule.idle n`, and `++`. After `++` write `Schedule.idle`
  in full: `.idle` is resolved against `List`.

## Stating the theorem

* State facts about `rules.runSchedule (schedule.take k) circuit` (the level after `k` game
  ticks) or `rules.runSchedule schedule circuit`. Rewrite with `state_run_k`, then
  `circuit_decide`. Several `state_run_k` go into one `rw`.
* The statement left for `circuit_decide` must be **closed and decidable**: equalities of
  blocks, lists of blocks, numbers, block entities, Booleans, joined by `∧`. Observe block
  states (`blockAt`, `blocksAt`, `dustPower`) in preference to signals.
* **An observation that is off must not hold of a missing block.** A reader of one block's
  state is `Option`-valued and `none` when the block is not there (`Level.dustPower`,
  `Level.itemCount`, the readers of `Redstone/Props/Theorems/Pulse/Trace.lean` and of
  `Redstone/Props/Theorems/Memory/Observe.lean`), so that `some false` or `some 0` is a block in its
  place that is off. A reader of several blocks returns an `Option` of the tuple (`do return
  (← leverOn l lever, ← l.dustPower out)`) or a tuple of `Option`s. A reader of a block entity
  (the output a comparator stores, the items of a container) is `none` when there is no block
  entity. Never write a reader that answers `false` or `0` for a missing block.
* **Always state `overflow = false`.** A level with `overflow` is not an image of the game.
* **For ever.** If the checkpoint is quiescent, use `rules.steps_of_quiescent`,
  `rules.blockAt_steps_of_quiescent`, `rules.overflow_steps_of_quiescent` with
  `(by circuit_decide)` for the hypothesis. After `rw [rules.steps_of_quiescent ...]` the goal
  mentions `l.advance n` with a free `n`, which `circuit_decide` cannot evaluate: remove it
  first with `simp only [Level.blockAt_advance, Level.blocksAt_advance,
  Level.dustPower_advance, Level.overflow_advance]` (and the name of your own observation).
* **For ever, with hoppers.** A level with a hopper is never `Quiescent`: the hopper is
  ticked in every game tick. If every hopper has nothing to do (it is locked; or it has
  nothing to push, being empty or in front of no container or a full one, and nothing to
  pull, being full or under no container or an empty one), the checkpoint is
  `Level.QuiescentBE` (`import Redstone.Props.Proof.QuiescentBE`, next to `Circuit`): prove
  `have h : state_k.QuiescentBE := by circuit_decide` and use
  `Rules.blockAt_steps_of_quiescentBE h`, `Rules.containerItems_steps_of_quiescentBE h`,
  `Rules.itemCount_steps_of_quiescentBE h`, `Rules.overflow_steps_of_quiescentBE h`.
  `Redstone/Props/Theorems/Hopper/ChestPipe.lean` (`finished_for_ever`) is the example. Comparators
  need nothing: a comparator is not ticked, and one that reads a container at rest has no
  tick scheduled. What `QuiescentBE` does not accept is listed at the top of
  `QuiescentBE.lean` (furnaces, brewing stands, shulker boxes and composters next to a
  hopper; a container with room that takes none of the hopper's items).
* **Clocks.** A clock is never quiescent. State the observations over a bounded run and a
  cycle certificate: after one period the level is itself, shifted in time. There are three
  (`Redstone/Props/Proof/Quiescent.lean`); use the first that your circuit can have:
  * `rules.Cycle (level after k ticks) period dc`, with `Level.shift`: repeaters, torches,
    dust, comparators, observers;
  * `rules.CycleStamped ...`, with `Level.shiftStamped`, which also moves the game time a
    hopper records: clocks with hoppers (`Redstone/Props/Theorems/Hopper/Bounce.lean`). It does not
    move the two other absolute times a block entity can hold (a command block's last
    execution, a sculk sensor's candidate), so a clock with one of those has no certificate;
  * `rules.CycleUpToRandom ...`, the same up to the state of the random number generator:
    clocks with pistons, each stroke of which draws a random number for its sound
    (`Redstone/Props/Theorems/PistonBasic/StickyPistonClock.lean`). The proof term is
    `⟨state_n.random, (Rules.steps_of_runs ...).trans (Level.eq_of_beqBlocks (by circuit_decide))⟩`.

  Prove it from two checkpoints with `Rules.steps_of_runs` and
  `Level.eq_of_beqBlocks (by circuit_decide)`, as in `RepeaterClock.lean`. `dc` is the number
  of ticks scheduled in one period: the difference of `subTickCount` between the two
  checkpoints. Take the first checkpoint a full period after the start: the first round may
  differ from the steady state in a field you do not look at (in the repeater clock,
  `lightWorld`).
* **A certificate is one period, not periodicity for ever.** Say so in the docstring.
  Periodicity for ever needs a game tick to commute with the time shift on the levels of the
  clock (`Rules.periodic_of_shiftInvariant`, `Rules.periodic_of_commute`,
  `Rules.periodic_upToRandom`). That is proved for one class of levels:
  `Redstone/Props/Lemmas/ShiftInvariant.lean` shows `rules.step (l.shift dt dc) = (rules.step
  l).shift dt dc` for levels made of **plain blocks (air, stone, glass, ...), blocks of
  redstone, repeaters, redstone torches, dust, comparators, observers, lamps, levers, buttons,
  copper bulbs, note blocks and pistons** (`ShiftInvariant.Calm`, checked on a checkpoint by
  `Calm.of_calm (by circuit_decide)`; the top of that file has the exact class), and gives
  `ShiftInvariant.steps_cycle`, `blockAt_steps_cycle` and `steps_cycle_take`: the blocks after
  `n` game ticks are the blocks after `n % period`, for every `n`. A clock with pistons has a
  certificate up to the random number generator, and `steps_cycleUpToRandom_take` and its
  companions for it; a circuit driven by a periodic input has `runSchedule_cycle`.
  `Redstone/Props/Theorems/Clock/RepeaterRing.lean`, `TorchRepeater.lean` and the files
  `Forever*.lean` of `Clock`, `Observer`, `PistonBasic` and `Memory` are proved for ever that
  way (`Clock/ForeverTorchRing3.lean` is the shortest to copy). A hopper writes the game time
  into its block entity, so for a level with hoppers the commutation is false for `Level.shift`
  and is stated for `Level.shiftStamped`. It is proved for a second class of levels,
  `ShiftInvariant.Depot` (`Redstone/Props/Lemmas/ShiftInvariant/Hopper.lean`): **hoppers, chests,
  barrels, droppers and dispensers among blocks without a block entity that are neither a
  comparator nor a composter**, with nothing scheduled and no entity. A checkpoint is shown to
  be in it by `ShiftInvariant.Depot.of_depot (by circuit_decide)`, and
  `ShiftInvariant.Depot.steps_cycleStamped_take` reads the level after any number of game
  ticks off the run of one period (`Hopper/ForeverBounce.lean` is the example). Redstone
  components that have nothing to do may stand in such a level. A level in which one reacts
  while there are containers (a comparator next to a hopper, a scheduled tick of a repeater)
  is of a third class, `ShiftInvariant.Joint` (`Redstone/Props/Lemmas/ShiftInvariant/Joint.lean`):
  **hoppers, chests and barrels next to the blocks of the first class, pistons excepted**. A
  checkpoint is brought into it by `have h : ShiftInvariant.joint state_k = true := by
  circuit_decide`, then `haveI := ShiftInvariant.covered_of_joint h` and
  `ShiftInvariant.Joint.of_joint h`; `ShiftInvariant.Joint.steps_cycleStamped_take` and its
  companions read the level after any number of game ticks off the run of one period, and
  `ShiftInvariant.Joint.runSchedule_shiftStamped` says that a run does the same at any time
  (`ContainerSignal/ForeverHopperClock.lean` and `ForeverItemSorter.lean` are the examples).
  A level with a piston next to a container, or with a dropper or dispenser that fires, is in
  none of the three classes, and a clock like that has a certificate only; the top of
  `Joint.lean` says what is missing.
* **A machine that moves** has the certificate `rules.Glide l v period dc`
  (`Redstone/Props/Proof/Translate.lean`): after one period the level is itself moved by `v`,
  shifted in time, up to the random number generator. `Rules.blockAt_glide_for_ever` is the
  conditional statement about all later periods; its hypothesis, translation invariance of the
  game tick, is not proved for any block, and for pistons it does not hold on every level
  (the top of `Translate.lean` says why). `PistonStructure/FlyingMachine.lean` (`glides`) is
  the example of the certificate.
* Every proved theorem is followed by `assert_standard_axioms name`. A helper theorem that is
  not is still checked: `tools/AxiomAudit.lean` (run by the CI after the proofs are built, and
  by `lake env lean --run tools/AxiomAudit.lean` after `lake build`) fails when a declaration
  of the library depends on an axiom other than these three and `sorryAx`. `sorryAx` is the
  axiom Lean puts in place of a missing proof. A declaration that depends on it and on no
  other axiom beyond the three (a statement that is not proved yet, or something that uses
  one) is listed by the audit as unfinished and does not fail it. `assert_standard_axioms`
  makes no such exception: it still rejects such a theorem, so it is not written after one.
* An observation never reads "off" off a missing block. The helpers that read a block's state
  answer `none` when the block is not there (`Level.dustPower`, `Level.itemCount`, the readers
  of `Pulse/Trace.lean`, `Memory/Observe.lean`, `Analog/Common.lean`, `Dropper/Basic.lean`,
  `Hopper/Common.lean`; `Arithmetic/Cell.lean`: `lampState`, `lampStates`, and `LampsShow`,
  which states the lamps of an adder block by block), or the statement names the blocks
  themselves (`blocksAt`). The one reader left that counts a missing block as off,
  `Arithmetic/Cell.lean`'s `lampLit` and `reading`, appears in no statement: the theorems state
  `LampsShow`, and `reading_of_lampsShow` derives `reading` from it.

## What it costs

Measured on a quiet compute node, each file on its own, lemmas one after the other. "Step" is
the kernel evaluation of one game tick; the times are per tick.

| What happens in the tick | Step | Peak memory of the file |
|---|---|---|
| nothing (a scheduled tick counts down, or the level is at rest) | 15 to 30 ms | 1.3 GB |
| a hopper on cooldown is ticked | 30 to 100 ms | 1.3 GB |
| a lever is used, a lamp or a torch switches | 70 to 160 ms | 1.3 GB |
| a repeater switches a lamp | 120 to 140 ms | 1.3 GB |
| a piston starts to move one block; the block arrives | 330 to 390 ms; 170 to 250 ms | 1.4 GB |
| a hopper moves an item | 100 to 170 ms | 1.3 GB |
| a comparator looks at a hopper with items in four slots; it then switches on | 1.0 s; 130 ms | 1.3 GB |
| a repeater of the clock switches (one corner of dust goes on, one off) | 0.53 to 0.60 s | 2.3 GB |
| a line of 5 dust goes on (RS latch) | 0.4 to 1.2 s | |
| a line of 5 dust goes off behind a torch (RS latch) | 7.8 s | 3.1 GB |
| a line of 15 dust goes on | 4.2 s | |
| a line of 15 dust goes off | 14 s | 4.5 GB |

The five rows with dust were measured again after the dust was profiled
(`docs/proof-feasibility.md`, "Redstone dust: where the kernel time went"); they were 1.2 to
1.7 s, 1.3 to 2.9 s, 17 s and 5.6 GB, 7.1 s, and 34 s and 9.0 GB. The other rows were not
measured again. After the second round (`docs/proof-feasibility.md`, "Stored expressions")
the line of 15 dust was measured with a probe file of its own, not with the file of the
table: switching off went from 13.6 s to 10.3 s and from 5.5 GB to 5.1 GB in that probe,
switching on from 3.1 s to 2.7 s. The rows of the table were not taken again.

The tables of this section are dated by the work that measured them and were not taken
again; what every proof file costs today is the table of `docs/theorem-build-times.md`, last
measured on 2026-11-30 on `main` at `4d788b58` (320 files, 109 minutes of processor time).

**The table above was measured before checkpoints were written as they are now**
(`Level.withWorlds`, world constants as tries; "A complete example" above). What changed, and
what every file costs today, is in `docs/theorem-build-times.md`; in short:

| What happens in the tick | Step, level of 30 blocks | Step, level of 227 blocks (the 4-bit adder) |
|---|---|---|
| nothing | 5 to 10 ms | 9 to 11 ms (was 0.9 to 1.1 s) |
| a torch or two switch, a few pieces of dust change | 0.1 to 0.4 s | 0.7 to 1.6 s (was 1.8 to 3 s) |
| writing the checkpoint (not the kernel) | 3 to 25 ms | 30 to 160 ms (was 0.5 s) |

A game tick in which nothing happens no longer costs anything worth budgeting, whatever the
size of the level: the kernel used to build both worlds of both checkpoints from their lists
of cells, in every lemma, and that was the second or so. What is left of a tick is the
evaluation of what happens in it, and of that, dust is still the expensive part.

**The step still grows with the level in a tick that changes blocks**: the world after the
tick is compared with the new constant node by node (about 80 ms for 227 blocks), and the new
constant is checked to be a world when it is defined (about 65 ms). The units that proved the
circuits of `Redstone/Props/Theorems` reported, each for its own files and before this change (the
numbers are theirs; the first row no longer holds, the others are lower now by what the
table of `docs/theorem-build-times.md` shows):

| What | Reported |
|---|---|
| a game tick in which nothing happens, in a level of 100 to 200 blocks (piston doors, adders) | 0.6 to 1 s, against 15 to 30 ms for a level of ten blocks: budget the *idle* ticks of a large level too |
| a gate of torches and levers, the whole file (`Logic/NotSide`, `Nor`, `Nand`, `And`) | 8 to 14 s, 1.4 to 1.5 GB |
| a gate with a few pieces of dust that switch (`Logic/Or`, `Xor`, `Xnor`, `Mux`) | 24 to 69 s, 2.5 to 3.0 GB |
| a comparator gate with a bridge of five pieces of dust (`Logic/XorComparator`) | 75 s, 3.4 GB; the same gate with eleven pieces of dust on the floor: 4.8 GB and several times the time |
| a latch whose dust line switches off at every pulse (`Memory/RSNorLatch`) | about 8 s per pulse, peak 3.4 GB |
| 280 game ticks of a flip-flop (`Memory/JKFlipFlop`) | 120 s |
| a rail line of nineteen rails (`RailMisc/PoweredRailBothWays`) | 13 s, 3.0 GB |
| a piston door (`PistonDoor/Simple2x2` to `Door3x3`) | 2.5 to 3.5 GB each, about 7 GB for the 3×3 door: all in the heavy chain |

Evaluations that did **not** finish when the units wrote their files, so that the circuit
was changed or left out. They do now, and all three are theorems:

* a line of several pieces of dust that loses its source next to a repeater that asks for its
  tick at every step: more than 64 GB then, 3.2 s now (`Clock/RepeaterLoop`, `pulse_alternates`);
* dust beside a block of redstone that climbs one block up, in a sticky piston clock: the
  first game tick did not finish within 15 GB then, about 4 s now
  (`PistonBasic/StickyPistonClock`, `climbing_runs`);
* a rail junction next to a lever that is *used* (two neighbour updates in one input): 12 to
  16 GB then, 0.3 s now (`RailMisc/RailJunction`, `used_on_north`).

The units suspected that a reaction runs a second time on a level that the first run left as
an unevaluated term. That was close: the model stored the states of redstone dust and of
rails as the expressions that compute them, and the kernel got stuck *comparing* two of them,
not evaluating one. The model now writes these states out before it stores them
(`docs/proof-feasibility.md`, "Stored expressions"; `Block.strict` in
`Redstone/Defs/Mechanics/Update.lean`). What to do when a tick does not finish is under "Do not"
below.

What this round of the foundation added costs little, measured as above: checking that a
checkpoint is `QuiescentBE` and reading the statement for ever off it
(`Hopper/ChestPipe.lean`, 1.3 GB for the file), the certificate of the flying machine with
its translated level (`PistonStructure/FlyingMachine.lean`, 1.4 GB), three runs with doors
through `checkpoints` (`RailMisc/Openables.lean`, 2.2 GB), and the round trip of every block
through the literal machinery (`Proof/Literals.lean`, 1.3 GB, a few seconds).

Besides the step: the literal of a checkpoint takes 10 to 60 ms to elaborate, and **joining
costs 2 to 5 ms per game tick, whatever the size of the level and the length of the run** (18
ticks of the clock: 64 ms in all). Joining applies `Rules.runSchedule_take_succ` to the names
of the checkpoints, so the kernel compares names and never unfolds a level. Reading a fact off
a checkpoint (`rw [state_run_k]; circuit_decide`) costs milliseconds.

The whole of `Redstone/Props/Theorems/Basics` was 87 s of kernel time: 42 s for the dust line, 26 s
for the RS latch, 13.5 s for the clock, and under 2 s for each of the other five. The three
with dust are now 19 s, 13 s and 6 s.

**Dust is the expensive block, and switching it off is the expensive direction.** Budget a
file by its dust: about 0.16 s for every time a dust changes its power, and switching a line
off changes each dust several times (64 changes for 15 dust; 26 changes, 3 to 4 s, for two
connected pieces that lose their source). Where the time went, what was
changed for it and what is left is in `docs/proof-feasibility.md`.

**Memory is per tick, and files build in parallel.** The kernel frees its cache between
declarations, so the peak of a file is the peak of its worst tick. Lake builds independent
files at once, as many as the machine has cores, and the CI runner has 4 cores and 16 GB. CI
checks the proof files in several jobs at once, each a group of files of about the same cost
(`.github/workflows/ci.yml`, `tools/theorem_times.py shard`); files linked on the heavy chain
are always in one group, so the rule below holds in each job as it does in `lake build`. The
rule is for the whole repository, not for one directory:

* A file is *heavy* if one of its ticks needs more than about 4 GB (the peak resident
  memory of `lean` run on the file alone; a dust line that switches off is the usual cause). No file may need more than about 10 GB: split the run or shorten the circuit.
* **All heavy files of the repository form one chain of imports**, so that no two of them
  are ever checked at the same time. A heavy file imports the heavy file before it, on a line
  under the comment `-- Heavy chain:`, which is how the chain is found:
  `python3 tools/check_heavy_chain.py` prints it, first file first, and names its end. The
  chain today is (peak memory as measured on 2026-11-30, `docs/theorem-build-times.md`)
  `Redstone/Props/Proof/Smoke.lean` (5.0 GB, for its line of 15 dust) ←
  `RepeaterClock.lean` ← `RSLatch.lean` ← `DustDecay.lean` (4.2 GB), these three in
  `Redstone/Props/Theorems/Basics`, ← `Memory/RSNorLatch.lean` (2.9 GB) ← `PistonDoor/Simple2x2.lean`
  ← `Jeb2x2.lean` ← `Hidden1x2.lean` ← `Hidden2x1.lean` ← `Door3x3.lean` (5.0 GB) ←
  `Compact3x3.lean` (5.9 GB) ← `Memory/TorchTFF.lean` ← `Memory/TorchJKFlipFlop.lean` ←
  `Memory/TorchJKFlipFlop/SetToggle.lean` (4.4 to 4.7 GB each, dust) ←
  `Arithmetic/SevenSegmentDecimal.lean` (4.4 GB). **Its end today is
  `Redstone/Props/Theorems/Arithmetic/SevenSegmentDecimal.lean`**; run the script rather than
  trusting this sentence. Several files of the chain are under 4 GB (the clock, the two
  latches, the smaller doors) and stay in it as they are.
* The rule is checked: CI runs `python3 tools/check_heavy_chain.py`, which fails when a
  `-- Heavy chain:` comment is not followed by an import, when two files import the same file
  under that comment (two heavy files side by side), or when the files so linked form more
  than one chain. It cannot know that a file is heavy and has no comment: measure
  (`python3 tools/theorem_times.py measure --out x.jsonl Redstone/Props/Theorems/Dir/File.lean`
  prints the CPU time and the peak memory of the file checked alone;
  `docs/theorem-build-times.md` has every file), and mark the file if it is.
* A new heavy file imports the end of the chain and becomes the end. Two branches written at
  the same time will both import the same end; whoever merges second moves its first heavy
  file behind the end that is then on `main`. This is part of merging a branch with proofs.
* The files that are not heavy (below 4 GB, almost all of them below 2 GB) need no care: three
  of them next to one heavy file fit.

On the cluster, give a build with heavy files `--mem 48G`.

## Do

* Start the file with `import Redstone.Props.Proof.Circuit` and `set_option Elab.async false`.
* One circuit per file, one `checkpoints` per run. Split a long experiment into runs that
  start from a checkpoint (`checkpoints second := schedule2 from state_8`), and join them with
  `Rules.runSchedule_andThen` if needed.
* Look at the model first: `#eval` the observations along the schedule in a scratch file
  (compiled code is fast), then write the theorem.
* Put the theorems about the level a run starts from (`circuit.Quiescent`, what `circuit`
  shows) after the first `checkpoints` of the file: `circuit_decide` then reads the level
  written out. Before it, the kernel builds the level from `Level.ofCells`, which costs two
  seconds for 227 blocks.
* Keep statements about checkpoints, joined to the run by `rw`.
* Put generic facts about one component in `Redstone/Props/Lemmas/<Component>.lean`: attribute
  lemmas (the block state alone) and single-reaction lemmas (one reaction on an arbitrary
  level, under hypotheses about what it reads). These files are `module`s and use ordinary
  tactics, not evaluation.

## Do not

* Do not prove a tick with `rfl`, `decide` without `+kernel`, `simp` or `exact` of a term
  whose type has to be *unfolded* to match. The elaborator then evaluates the model itself,
  symbolically, and runs out of heartbeats. This also happens by accident: `rfl` for
  `r.runSchedule (is :: s) l = r.runSchedule s (r.stepWith is l)` timed out, because the
  elaborator, comparing arguments, tried to compute `r.stepWith is l`. Use the lemmas of
  `Checkpoint.lean` (`runSchedule_cons`, `runSchedule_append`, `runSchedule_idle`,
  `steps_of_runs`, ...) and `rw`; never rely on a level being *definitionally* something.
* Do not evaluate many ticks in one `circuit_decide`: time and memory grow with the run, and
  the kernel gives up (`docs/proof-feasibility.md`). Three ticks of a small circuit is the
  limit of good taste.
* Do not leave a variable in a goal for `circuit_decide`.
* Do not bind a level with `let` in a statement; give it a `def`.
* Do not write a second definition of a shift or of a cycle certificate in a theorem file. The
  three in `Quiescent.lean` cover hoppers and the random number generator; if a circuit needs
  another, it belongs there.
* Do not use entities. A level with an entity has no checkpoint: entity motion is `Float`,
  which the kernel cannot evaluate, and `Level.beqBlocks` rejects it. The command stops at the
  first such tick. Dropped items, minecarts, primed TNT and projectiles are out of reach of
  this method.
* Do not assume a path is cheap, or reduces at all, because compiled code runs it. A
  comparator that reads a container goes through `Container.redstoneSignal`, which was
  `Float32` and stuck in the kernel until it was made exact arithmetic; it costs a second now
  (the table above). Time the first tick of a new kind with `checkpoints (timing)` before
  building on it.
* Do not conclude from a game tick that does not finish that the circuit is too large. If
  its parts are fast and the whole is stuck (a deterministic timeout after a minute, or tens
  of gigabytes), the kernel is most likely comparing two block states that were stored as the
  expressions that compute them. The model writes the states of redstone dust and of rails
  out before it stores them (`Block.strict` in `Redstone/Defs/Mechanics/Update.lean`); a block
  whose component computes its state from the level and is not handled there can still get
  stuck this way. `docs/proof-feasibility.md` ("Stored expressions") has the five cases that
  were found and how the cause was isolated.
* Do not name a theorem with a Lean keyword (`extends`), and do not write the three words the
  CI check rejects, even in a comment.
* Do not claim more than was checked: a bounded run is a bounded run, a cycle certificate is
  one period.

## What is not here

* Levels with entities (above).
* Periodicity for ever beyond the levels of `Redstone/Props/Lemmas/ShiftInvariant.lean` (plain
  blocks, the redstone components and pistons; no containers, no entities), of
  `Redstone/Props/Lemmas/ShiftInvariant/Hopper.lean` (hoppers and containers among blocks that do
  nothing) and of `Redstone/Props/Lemmas/ShiftInvariant/Joint.lean` (hoppers, chests and barrels
  next to redstone components that react; no pistons): for every other level only the
  conditional theorems. Extending the first class
  to a block means proving that its reactions commute with the time shift (`BehOK` in that
  file); a level in which redstone components react next to hoppers, chests and barrels is
  covered by `Redstone/Props/Lemmas/ShiftInvariant/Joint.lean`, unless it has a piston, a dropper
  or a dispenser (the top of that file).
* Rest for ever for ticking block entities other than hoppers with nothing to do (a furnace
  that is not burning, a brewing stand without a recipe), and for hoppers next to the
  containers `QuiescentBE` does not read (the top of `QuiescentBE.lean`).
* **A frame rule** ("blocks outside this box do not matter"), and with it compositional
  proofs: every theorem is about a concrete, complete level, and a circuit built of proved
  parts is evaluated as a whole. What exists is the definition of a moved level
  (`Level.translate`), the fact that a level *at rest* can be put anywhere
  (`Rules.step_translate_of_quiescent`), and the conditional theorem for a machine that moves.
  `Frame.lean` states the rule for two regions of redstone components more than `r` blocks
  apart (`FrameConjecture r`, comparing blocks only: the levels differ in the order numbers of
  their scheduled ticks, `far_not_literal`), proves it **false at distance 2**
  (`not_frameConjecture_one`: dust that changes sends neighbour updates two blocks away, and
  wakes a lamp there that was not at rest; recorded on the server in `tests/scenarios/frame`),
  and checks it on one level at distance 3. A proof needs locality of every reaction and a
  simulation of the interleaved queues of a game tick, each about the size of
  `Redstone/Props/Lemmas/ShiftInvariant`; it is not written. Even proved it would not compose the
  4-bit adder from full adders, whose cells share their carry wires: that needs an
  assume-guarantee rule for regions joined by a wire.
* Lemmas about a whole delay of a component over an arbitrary level, beyond those of
  `Redstone/Props/Lemmas`. For every length, `Redstone/Props/Lemmas/DustWhole.lean` (a straight line of dust
  is at rest exactly when its powers fall by one per block from 15) and
  `Redstone/Props/Lemmas/RepeaterWhole.lean` (a chain of repeaters is at rest exactly when all are in
  the state of its input) prove the states of rest; the delay of a chain as a statement about a
  run needs the locality of the engine that the frame rule needs, and is proved for concrete
  chains only.

  `Theorems/Frame/StableLamp.lean` proves the same distance-two failure for regions
  that initially tolerate every simple neighbour notification, including its effects on
  scheduled ticks. The lamp in the merged run schedules a second turn-off at tick four;
  the isolated lamp never receives that notification. The corresponding server scenarios
  are `tests/scenarios/frame/frame-stable-lamp-{part,union}.json`. A cutoff of 3 for arbitrary
  circuits would require a separate sufficiency proof and coverage of their parts;
  `Frame.allowed` excludes pistons and the frame rule starts from block lists.

  `Lemmas/DustNetwork.lean` proves `Network.settled_iff_shortest` on arbitrary dust geometry.
  The stored power at each wire of a settled network is the greatest source strength less its
  shortest directed wire-reach distance, truncated at zero. Equal topology and muted source
  readings give unique settled powers. Every positive reading has a source within fourteen
  directed wire steps. This can prune impossible stable snapshots once the
  wiring and sources are fixed. It places no condition on a snapshot taken mid-update.
  The manuscript's further preservation claim concerns reachable allowed levels, lever uses,
  and ticks that drop no neighbour updates. Mechanising it also requires tracking each pending
  delivery and the last effective write. For a minimum-door proof the two checked results
  constrain stable wire assignments and rule out a distance-two independence shortcut.

## Exhaustive theorems

Without a frame rule, "for every input" means one run per input. Where that is hours of
kernel time the theorems are not in `Redstone/Props/Theorems` but in a second Lake library,
`Redstone/Props/Exhaustive/`, which is **not a default target**: `lake build`, `lake test` and CI do
not build it.

```
lake build RedstoneExhaustive                              # everything
lake build Redstone.Props.Exhaustive.FourBitAdder.Table           # one part
```

It is checked by the same word check as every tracked `.lean` file, uses the same method
(`checkpoints`, one kernel evaluation per game tick, `assert_standard_axioms` after every
theorem), and imports the model and the circuit it is about from `Redstone`, so a change to
the model or to that circuit makes all of it stale. The workflow
`.github/workflows/exhaustive.yml` builds the files with runs (the rows of the adder, the rounds,
pulses and periods of the container circuits) in shards and runs only when started by hand; the
files that join them are built by the full build only. Whether the library was built on the
sources of today is recorded, and CI says when it was not (below, "Is it up to date").

What is in it:

| Directory | What is proved | Runs | Read first |
|---|---|---|---|
| `Redstone/Props/Exhaustive/FourBitAdder` | The 4-bit ripple-carry adder of `Redstone/Props/Theorems/Arithmetic/FourBitAdder.lean` adds, **for all 512 inputs** (`adds`: the lamps show `a + b + c` from game tick 31 on, for ever, with no overflow); it comes to rest in a canonical level written down from the input alone (`settled`, `settles_canonical`); and one lever used on any of the 512 canonical levels, on or off, leads to the canonical level of the new input (`flips`). | 512 runs from rest (7940 game ticks), 4608 single levers (68224 game ticks) | `Table.lean`, `Flips.lean` |
| `Redstone/Props/Exhaustive/ItemSorter` | The hopper item sorter of `Redstone/Props/Theorems/ContainerSignal/ItemSorter.lean`, fed one piece of redstone per round of 16 game ticks, is back in its locked state with its filter unchanged and `n` items stored after each of the 1729 items it takes until its chest is full (`sorts_every_item`, `chest_full`); the whole level after `n` items is written down from `n` (`canon`, `process_canon`). | 1729 rounds (27664 game ticks) | `Basic.lean`, `Sorts.lean` |
| `Redstone/Props/Exhaustive/DropperTFF` | The dropper T flip-flop of `Redstone/Props/Theorems/ContainerSignal/DropperTFF.lean` toggles on each of its first 2048 pulses of four game ticks, one every 16 game ticks (`toggles_each_pulse`, `toggles_schedule`); the whole level after `j` pulses is written down from `j` (`process_canon`). Not for every number of pulses. | 2048 pulses (32768 game ticks) | `Basic.lean`, `Toggles.lean` |
| `Redstone/Props/Exhaustive/HopperClock` | Etho's hopper clock of `Redstone/Props/Theorems/ContainerSignal/HopperClock.lean` keeps its period in every game tick of 720 periods with one item, 500 with two and 280 with three, with no overflow, and the level at the start of every period is the first one moved on in time, up to the random number generator (`runs_one`, `runs_two`, `runs_three`). Not for ever. | 30160 game ticks | `Basic.lean`, `Runs.lean` |

The three directories of container circuits (`ItemSorter`, `DropperTFF`, `HopperClock`) follow
one run that goes on far longer than a file can hold. The run is cut at levels that are written
down from their number alone (`canon`): the sorter after `n` items, the flip-flop after `j`
pulses, the clock at the start of period `j`; compiled code was used to find their form, and
the kernel checks every one. Each piece of the run, one round, pulse or period, is a
`checkpoints` run from `canon` of its number, compared with `canon` of the next number as a
whole level; the pieces are independent, so the files can be checked side by side. A file of
pieces is one command, `sorter_rounds a b`, `tff_pulses a b` or `hopper_periods k a b`, and the
file that joins them is its imports and `sorter_all_rounds`, `tff_all_pulses` or
`hopper_all_periods k`; the commands are defined in `Basic.lean` of each directory, and the ranges
they cut the run into are in `Redstone/Props/Exhaustive/Commands.lean`. `Basic.lean` of each
directory, `ItemSorter/First.lean`, `ItemSorter/Sorts.lean`, `DropperTFF/Toggles.lean` and
`HopperClock/Runs.lean` are written by hand. Measured on one node of the cluster, 24 files at
once (`LEAN_NUM_THREADS=24`, transparent huge pages off): the sorter (108 files of 16 rounds)
and the flip-flop (86 files of 24 pulses) together took 23 minutes of wall time and 5.6 hours
of processor time, 25 GB at the peak for the 24 files; a file of 16 rounds took 97 to 129 s
and a file of 24 pulses 96 to 223 s, the import included. Etho's hopper clock (73 files of periods) took 19 minutes of wall time and
3.0 hours of processor time on another node, 24 files at once; a file took 119 to 626 s.

How its files are written: a row file is one line, `adder_row a c` or `flip_row a b c`. The
command (`FourBitAdder/Case.lean`) asks compiled code after how many game ticks the run is at
rest, follows the run with `checkpoints`, and proves the statement about that input; the
files `Table.lean` and `Flips.lean` join the rows by case analysis, `Flips.lean` through the
files `Flip/A<a>.lean`, each its imports and the command `flip_join a`.
`tools/exhaustive/AdderScenarios.lean` writes a
sample of the runs (32 from rest, 32 single levers) as scenarios for the real server, which
are in `tests/scenarios/exhaustive` and are part of `lake test`.

### Is it up to date

`Redstone/Props/Exhaustive/BUILT_AT` is the stamp of the last full build that succeeded: the commit it
was built on, and the git object id of every file it depends on. These are the files of the
library and its root `Redstone/Props/Exhaustive.lean`, every file of `Redstone` that one of them
imports, directly or not (189 files: most of the model, `Redstone/Props/Proof` and the five files of
`Redstone/Props/Theorems` its circuits come from, two of `Arithmetic` and three of
`ContainerSignal`), and `lean-toolchain`, `lake-manifest.json`, `lakefile.toml`, which fix Lean
and Mathlib. The files of each directory of the library (`FourBitAdder`, `ItemSorter`, ...)
have one id between them. `python3 tools/exhaustive/stamp.py files` lists them; `stamp.py
check` compares them with the tree and names every file that changed, came into the list or
left it, and every directory of the library that changed or is new.

The job "Words and heavy chain" of CI runs `stamp.py check` on every push and pull request. A
stale library is a **warning** there (an annotation on the run), not an error, and that is a
choice: almost every change to the model is in the list, and an error would hold up every
such pull request until someone rebuilds the library, hours of processor time on a cluster
that CI does not have. A pull request that does not touch these files sees no warning. So
the warning says that the theorems of the library have not been checked against the model of
this commit; it is the cue to rebuild, as below, and to commit the new stamp.
(`stamp.py check --strict` exits with 1 when the library is stale, for a script that wants
that.)

The stamp now: commit `76c3ad12` (`main` at `0473007b` merged into the branch that brought
the stamp; 15274 of 15274 scenarios agreeing with the server), on which `lake build
RedstoneExhaustive` succeeded as a whole, every file of the library built on it. All 512 inputs
of the adder (`adds`, `adds_for_ever`, `settles_canonical`, `adds_of_ten`) and all 4608 single
levers (`flips`, `settled_quiescent`) hold, and so do the item sorter, the dropper T flip-flop
and Etho's hopper clock. On `5a881bf2`, whose model is the same, the runs of the adder took
the same numbers of game ticks as when they were first proved (7940 and 68224; no run takes
more than 31 and 33).

### How to rebuild it

On a machine that can build everything, `python3 tools/exhaustive/nothp.py lake build
RedstoneExhaustive` with `LEAN_NUM_THREADS` set to what the memory holds (below). On the
Slurm cluster it is faster to cut the 544 files of runs of the adder into shards that run on
several nodes at once, after one job has built what they import, and to join them in a last
job, which also builds the container circuits (36 minutes on one node, "The stamp now" above):

```
lake build Redstone.Props.Exhaustive.FourBitAdder.Case          # once: the model and the commands
# shard i of n (i = 0 .. n-1), each in its own job, e.g. srun -c 48 --mem 180G:
mods=$( (ls Redstone/Props/Exhaustive/FourBitAdder/Row*.lean Redstone/Props/Exhaustive/FourBitAdder/Flip/A??B??C?.lean) \
  | awk -v i=$i -v n=$n '(NR-1) % n == i' | sed 's/\.lean$//; s#/#.#g')
LEAN_NUM_THREADS=36 python3 tools/exhaustive/nothp.py lake build $mods
# when all shards are done: the sixteen Flip/Axx.lean, Table.lean, Flips.lean and the
# container circuits
LEAN_NUM_THREADS=24 python3 tools/exhaustive/nothp.py lake build RedstoneExhaustive
python3 tools/exhaustive/stamp.py write                   # on a clean tree, then commit BUILT_AT
```

The shards share the build directory and build disjoint files, so they do not get in each
other's way once `Case` is built. If a row no longer holds after a change to the model, its
file fails in the kernel (or `circuit_decide` fails on the reading at rest): find out whether
the model or the statement is wrong before changing anything, with the scenarios of
`tests/scenarios/exhaustive` and the real server.

### What it costs

The last rebuild of the adder (on `5a881bf2`): eight shards of 68 files on nodes with 48 cores, 96 threads
and 200 GB, each job with 48 cores, 180 GB and 36 files at once, transparent huge pages off;
at most three or four shards ran at the same time (the jobs a user may have queued), and the
nodes were shared with other work:

| Part | Files | Wall time | Processor time | Time of one file | Memory |
|---|---|---|---|---|---|
| the 544 files of runs, 8 shards | 32 rows of 16 runs, 512 files of 9 single levers | 57 min (shards of 17 to 34 min) | 42.2 h | rows 256 to 879 s, single levers 113 to 1142 s | 2.2 to 4.0 GB a file; 48 to 68 GB a shard |
| the join: 16 `Flip/Axx.lean`, `Table.lean`, `Flips.lean` | 18 | 37 min | 0.3 h (as Slurm counts it) | `Axx` 583 s, `Table` 591 s, `Flips` 1031 s | `Flips.lean` 9.7 GB; 11.7 GB the job |
| the whole adder | 562 files | 1 h 35 min | 42.5 h | | |

The build of the model and of `Case.lean` before it is not counted (`Settled.lean` took 569 s).
The build output of the library is 5.9 GB. The times of a file are those of a busy node: the
build before this one, on one node with 28 files at once, took 34.4 h of processor time, 1 h
46 min of wall time, 213 to 770 s for a row and 87 to 346 s for a file of single levers, and
a file on its own, on a quiet node, needs about **one second for a game tick** of this level
of 227 blocks, the import and the canonical level of every run included (112 game ticks in
121 s, 155 in 149 s).

The whole library was built again the same way on `76c3ad12`, after changes to docstrings of
the model it imports: eight shards of the adder with at most four jobs at a time, 82 min of
wall time and 42.0 h of processor time (18 to 34 min and 51 to 70 GB a shard); the three
container circuits beside them in one job (48 cores, 24 files at once: 39 min, 8.1 h of
processor time, 23 GB at the peak); then the join in 27 min (`Axx` 237 s, `Table` 260 s,
`Flips` 954 s, 12.2 GB the job).

The library was first built before checkpoints were written as they are now ("What it costs"
above), and it was a different job then: 3.3 s for a game tick, 35 hours of processor time
for the runs from rest and 118 for the single levers, 4 to 5 GB a file. Three things were
learned there, and they are why the build is run as it is:

* **Memory grows with the file.** The peak of a file is no longer the peak of its worst game
  tick once it has hundreds of checkpoints: 26 files with 36 runs each (about 530 checkpoints)
  ran out of 200 GB together, where a file with nine runs stayed under 6 GB. That is why a
  file of single levers holds one input. It was not measured again with the checkpoints of
  today.
* **Switch transparent huge pages off for a parallel build.** With 28 or 32 files checked at
  once on one machine, half to two thirds of the processor time went to the operating system,
  and a file took four to five times as long as on its own. With transparent huge pages
  switched off for the build that share was a tenth, as it is in the table above:
  `python3 tools/exhaustive/nothp.py lake build RedstoneExhaustive`
  (`prctl(PR_SET_THP_DISABLE)`, which the processes Lake starts keep). The default build was
  not measured with it.
* **Do not start more files than the memory holds.** Lake starts as many files as the machine
  has threads; `LEAN_NUM_THREADS=28 lake build RedstoneExhaustive` limits it to 28.

## The theorems

Every directory of `Redstone/Props/Theorems`, with what is proved in it. The file named in the last
column says what each file states and what is not proved; the generic lemmas about single
components are in `Redstone/Props/Lemmas`, one file per component.

| Directory | What is proved there | Read first |
|---|---|---|
| `Basics` | The eight worked examples of the method: lever and lamp, torch inverter, repeater delay, dust decay, RS latch, sticky piston, hopper pair, repeater clock. | `Basics/Overview.lean` (and this file) |
| `Wire` | Signal transport: the range of dust, redirection and diagonal cuts, dust into a block, a lever on a block, repeater chains, the slab staircase, torch ladder and torch tower, the dot and the cross, the two-way repeater. | `Wire/Overview.lean` |
| `Logic` | Gates with levers as inputs: NOT (two forms), AND, OR, NAND, NOR, XOR, XNOR, IMPLIES, AND and OR of three inputs, the majority of three (all 24 switches of one lever), a multiplexer, the comparator XOR, AND and XOR made of pistons; full truth tables. | `Logic/Overview.lean` |
| `Pulse` | Pulse circuits: button pulse, monostable, pulse limiters (comparator, repeater lock), pulse extenders (the fade-out loop in three lengths), dual-edge and falling-edge detectors, one of them made of torches only. | each file (`Pulse/Trace.lean` has the helper for traces) |
| `Clock` | Clocks with cycle certificates: repeater loop and ring, torch rings of three and five, torch and repeater, comparator subtraction, the comparator fader clock, rapid clock, the torch that burns out and restarts. All but the rapid clock, which burns out and stays out, are proved to run for ever. | `Clock/Overview.lean` |
| `Memory` | One bit and more: RS NOR latch, repeater latch, D and JK flip-flops, T flip-flops (torch and repeater, piston, two pistons, copper bulb, torches and dust only), a JK flip-flop of torches and dust only, piston memory bit, analog memory, ripple counter, a three-stage shift register, a RAM of two words of two bits; transition tables. | `Memory/Index.lean` |
| `Analog` | Signal strength: the comparator in compare and subtract mode, side inputs, through a block, subtraction chain, fading loop, memory cell, inverter, delay, the maximum of two comparators and of two dust lines, the signal-strength ladder of dust over lamps and a thermometer for all sixteen strengths, an encoder of a strength into four binary bits, and the sources that are not containers (cake, composter, copper bulb, ...). | `Analog/Index.lean` |
| `Arithmetic` | Adders from gates: half adder, full adder, two-bit and four-bit adder (ten of its 512 inputs; all 512 are in `RedstoneExhaustive`, see "Exhaustive theorems"); a full adder of comparators and the analog adder (`min (a + b) 15`); a line decoder, the 7-segment decoder for a 2-bit input and for the digits 0 to 9 of a 4-bit input; each evaluated as a whole level. | each file (`Arithmetic/Cell.lean` has the shared cell) |
| `PistonBasic` | Single pistons: every direction, the push limit, immovable blocks, blocks that break, quasi-connectivity, the BUD switch, update order, block dropping, the double extender, two piston clocks (certificates up to the random generator, and for ever up to it), the piston instant wire. | `PistonBasic/Overview.lean` |
| `PistonStructure` | Structures on pistons: slime and honey, sticky pull, the push limit of a structure, the order of block events, zero-tick pulses, the flying machine in both directions (one stroke each, with certificates) and stopped by an obstacle. | `PistonStructure/Overview.lean` |
| `PistonDoor` | Doors that satisfy `Spec.PistonDoor.Works`: the simple and the flush 2×2 door, hidden 1×2 and 2×1 doors, two 3×3 doors (462 and 200 blocks); doors, trapdoors and gates on a lever, on a button, as a double door and as an airlock. | `PistonDoor/Overview.lean` and `Redstone/Defs/Spec/PistonDoor.lean` |
| Regular semi-seamless 3×3 | Quartz hallway, front-only closed appearance, survival, repeatability, contained volume and both entity policies. Exact-minimum statements with witness and exclusion obligations; the two records (55 blocks with entities, 56 without) are theorems about the placeholder `vanilla` whose proofs are missing. The speed category: six deadlines compared rank by rank (`ExactFastest`), and the existence of a fastest no-entity door (`fastest_noEntities`), also unproved. | `Spec/SemiSeamless3x3.lean`, `Spec/SemiSeamless3x3Speed.lean` (the definitions), `Problems/SemiSeamless3x3.lean`, `Problems/SemiSeamless3x3Speed.lean` (the unproved records), `Theorems/PistonDoor/SemiSeamlessMinimum.lean` and [the interpretation](../../docs/semi-seamless-3x3.md) |
| `Observer` | Observers: the pulse, chains, the observer clock, update detection, observers moved or watched by pistons, strong power, the doorbell, the tuned note block, observers on a copper bulb and on a composter, a pulse multiplier. | `Observer/Overview.lean` |
| `Hopper` | Item transfer without comparators: chest pipe (with the statement for ever), a full stack with the count at every game tick, hopper chain, order within a pair, two hoppers that bounce an item and four hoppers in a ring (cycle certificates, and for ever), locking by a lever and by dust, double chest, furnace and brewing stand slots, composter. | `Hopper/Common.lean` |
| `Misc` | The ABBA circuit, a sequencer, a comparator combination lock (full truth table), a hopper delay line. | `Misc/Overview.lean` |
| `Dropper` | Droppers, dispensers and crafters as components: one item per pulse, several slots, into a container, a full target, quasi-connectivity, crafter slots (also disabled ones), the `triggered` state of a dispenser, the dropper elevator on a button, on an observer clock and on a torch tower, the hopper loop, the randomizer (analog 2-RNG). | each file |
| `RailMisc` | Rails as blocks (powered and activator lines, slope, junction) and the remaining components: bell, note block, lamp and copper bulb, target, tripwire hooks, dripleaf, sensors, doors and gates. | `RailMisc/Overview.lean` |
| `ContainerSignal` | Circuits on a comparator that measures a container: fullness, a barrel filling tick by tick, item counter, item sorter (at any time, and locked for ever after), Etho's hopper clock (certificates), two hoppers that pass items to and fro read by a comparator (for ever; not Etho's clock, and the lamp blinks with one item only), dropper pair, dropper T flip-flop, dropper and hopper pulse. | `ContainerSignal/Overview.lean` |
