# The proved circuits on the real server

The theorems under `Redstone/Theorems` are statements about the model. The scenarios here
put every run that a theorem talks about before the real Minecraft 26.3 server: the blocks
of the theorem's initial level, the theorem's inputs in their game ticks, and as many game
ticks as the theorem covers. `lake test` replays them like every other scenario, so a
change of the model that makes a proved circuit behave unlike the game fails the tests.

Nothing here is written by hand. `tools/theorems/export.sh` finds the runs in the
statements of the theorems and writes the scenarios and `INDEX.tsv` (how it reads a
statement is described in `tools/theorems/Export.lean`); `tools/record.sh` records them;
`tools/theorems/readme.py` writes this file. To bring everything up to date after theorems
were added or changed:

```
srun -c 4 --mem 32G tools/theorems/export.sh      # names the scenarios to record
tools/record.sh tests/scenarios/theorems           # or only the files named
srun -c 4 --mem 32G tools/theorems/export.sh      # compares frame 0 of the traces
lake exe difftest tests/scenarios/theorems > .lake/theorems/difftest.log
python3 tools/theorems/readme.py                  # fails unless every scenario here is `ok`
```

A scenario on which the model and the server disagree is moved by hand, with its trace, to
`tests/pending/scenarios/theorems` and `tests/pending/traces/theorems`, and explained in
`tools/theorems/notes.tsv`; the export keeps it there.

## What the comparison covers

* **The run.** `difftest` starts the model from frame 0 of the trace and compares, after
  every game tick, the blocks, block entities, ticking order, scheduled ticks and block
  events in the box with the server.
* **Frame 0.** The export compares frame 0 of each trace with the level of the theorem
  (blocks, saved data of the block entities, ticking order, nothing pending): column
  `frame 0` of `INDEX.tsv`. Together: the model, started from the theorem's level with the
  theorem's inputs, does what the server does. A scenario places its blocks silently, as
  `Level.ofCells` does, so a level the game could not be in is not corrected on loading.
* **At rest.** For that reason every initial level has two more scenarios: one leaves it
  alone for 30 game ticks (`settle-idle`), the other first gives every block a block update
  from each free side (`settle-poke`: every air cell next to a block is set to glass and to
  air again before game tick 1). The two server traces are compared with each other, not
  with the model. A level whose poked run is the same as its idle run is a state the game
  stays in; the others are listed below with the reason.
* A statement about every number of ticks (`rules.steps n`) is recorded for 20 ticks; a
  cycle certificate (`Rules.Cycle l period dc`) for two periods.
* Not covered: what a theorem says about values the game does not save and a trace does
  not show (the level's random number generator, counters of the model).
* One block entity is compared up to a detail: the book on a lectern is compared without
  its data components. `Analog/Stored.lean` writes a written book of fifteen pages as the
  number of pages alone; the scenario gives the book fifteen pages as a component.

## Result

* 1285 scenarios: 673 runs of theorems and 612 settle scenarios for 306 initial levels.
* 1285 agree with the server tick by tick; 0 do not.
* Frame 0 is the theorem's level in 1285 of 1285 traces.
* 290 of 306 initial levels are at rest for block updates on the server; 16 react to the poke.

By directory of `Redstone/Theorems`:

| directory | runs | agree | initial levels | at rest |
|---|---|---|---|---|
| Analog | 69 | 69 | 43 | 42 |
| Arithmetic | 78 | 78 | 9 | 9 |
| Basics | 18 | 18 | 10 | 10 |
| Clock | 14 | 14 | 12 | 12 |
| ContainerSignal | 29 | 29 | 25 | 22 |
| Dropper | 17 | 17 | 12 | 11 |
| Frame | 2 | 2 | 2 | 2 |
| Hopper | 17 | 17 | 15 | 15 |
| Logic | 120 | 120 | 17 | 17 |
| Memory | 85 | 85 | 33 | 31 |
| Misc | 11 | 11 | 4 | 4 |
| Observer | 27 | 27 | 16 | 10 |
| PistonBasic | 31 | 31 | 23 | 23 |
| PistonDoor | 21 | 21 | 11 | 11 |
| PistonStructure | 16 | 16 | 15 | 12 |
| Pulse | 52 | 52 | 28 | 28 |
| RailMisc | 36 | 36 | 15 | 15 |
| Wire | 30 | 30 | 16 | 16 |

Among the runs are the ones whose conclusions depend on the order of events within a game
tick and had not been compared with the game before: the glitch of the multiplexer
(`logic-mux--…`), the race of the RS latch when both levers are released at once
(`memory-rsnor-latch--…--race-schedule`), the stuck states and the pulses that do not
come of the lock limiter (`pulse-lock-limiter--…`), the dropper T flip-flop and the item
sorters (`container-signal-dropper-tff--…`, `container-signal-item-sorter41--…`), the
dropper elevators (`dropper-elevator--…`, `dropper-torch-tower-elevator--…`) and every
row of the adders' truth tables (`arithmetic-…`).

## Divergences

None: the model reproduces the server on every run of every theorem.

## Initial levels that react to a block update

The server's poked run differs from its idle run. `moves` is the first game tick in which
the level changes a block when it is left alone (a clock, a hopper line).

| level | first difference | moves by itself | why |
|---|---|---|---|
| `Redstone.Theorems.Analog.Stored.paged` | tick 1, scheduled ticks or block entities | no | Stated in the file: the comparator "has not been told yet" about the book on the lectern (a page is turned through the lectern's menu, which no input reaches). The poke is that update. |
| `Redstone.Theorems.ContainerSignal.Fullness.barrel` | tick 1, scheduled ticks or block entities | no | As `passive`. |
| `Redstone.Theorems.ContainerSignal.Fullness.passive` | tick 1, scheduled ticks or block entities | no | Stated in the file: the comparators start off with output 0 next to containers that hold items, and the theorem is about what they read once they are updated. Such a comparator is not a state the game stays in; the poke is that update. |
| `Redstone.Theorems.ContainerSignal.Fullness.ticking` | tick 1, scheduled ticks or block entities | no | As `passive`. |
| `Redstone.Theorems.Dropper.ObserverClockElevator.circuit` | tick 1, scheduled ticks or block entities | no | The poke itself: the observer at (1, 2, 0) watches the air cell where the second observer is placed to start the clock. The level is at rest. |
| `Redstone.Theorems.Memory.TorchJKFlipFlop.circuit` | tick 1, blocks at 3,1,6; 4,2,6 | no | As TorchTFF: the same two pieces of dust, at (3, 1, 6) and (4, 2, 6), are joined up the step by a block update; power 0, nothing else changes. |
| `Redstone.Theorems.Memory.TorchTFF.circuit` | tick 1, blocks at 3,1,4; 4,2,4 | no | The level has the dust at (3, 1, 4) and the dust on the stone at (4, 2, 4) in the shapes that placing the blocks one by one gives them; a block update joins the two up the step (east=up, west=side). Both carry power 0 in this state and no other block changes, on the server as in the model; the theorems are about the level as placed. |
| `Redstone.Theorems.Observer.Clock.circuit` | tick 1, scheduled ticks or block entities | no | The poke itself: the observer watches an air cell, the poke puts glass there for an instant, and the observer fires as it should. The level is at rest. |
| `Redstone.Theorems.Observer.MovedByPiston.circuit` | tick 1, scheduled ticks or block entities | no | The poke itself: the observer watches the air cell above it. The level is at rest. |
| `Redstone.Theorems.Observer.NoteBlockTuned.circuit` | tick 1, scheduled ticks or block entities | no | The poke itself: glass under the note block changes its instrument for an instant, and the observer that watches the note block fires. The level is at rest. |
| `Redstone.Theorems.Observer.PistonWatched.circuit` | tick 1, scheduled ticks or block entities | no | The poke itself: the observer watches the air cell above the piston. The level is at rest. |
| `Redstone.Theorems.Observer.UpdateDetector.circuit` | tick 1, scheduled ticks or block entities | no | The poke itself: the observer watches an air cell, which is what the circuit is for. The level is at rest. |
| `Redstone.Theorems.Observer.VerticalChain.circuit` | tick 1, scheduled ticks or block entities | no | The poke itself: the top observer watches the air cell above it. The level is at rest. |
| `Redstone.Theorems.PistonStructure.FlyingMachine.circuit` | tick 1, scheduled ticks or block entities | no | The poke itself: the observer at (2, 1, 0) watches the air cell in front of the machine, and the machine starts. The level is at rest. |
| `Redstone.Theorems.PistonStructure.FlyingMachineStop.circuit` | tick 1, scheduled ticks or block entities | no | The poke itself: the observer at (2, 1, 0) watches the air cell in front of the machine, and the machine starts. The level is at rest. |
| `Redstone.Theorems.PistonStructure.FlyingMachineWest.circuit` | tick 1, scheduled ticks or block entities | no | The poke itself: the observer at (-1, 2, 0) watches the air cell to the west of the machine, and the machine starts. The level is at rest. |

## Every run

`settle` rows are the two scenarios of the level's rest check; `at rest` there means the
server's poked run equals its idle run.

### Redstone.Contraption.PistonDoor

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `level-theorems-piston-door-compact3x3-door` | `contraption-piston-door--level-theorems-piston-door-co-48156--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `level-theorems-piston-door-compact3x3-door` | `contraption-piston-door--level-theorems-piston-door-co-48156--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `level-theorems-piston-door-compact3x3-door` | `contraption-piston-door--level-theorems-piston-door-co-48156--toggle-theorems-piston-door-compac-13315` | 31 (for ever as 20 ticks) | `PistonDoor.Compact3x3.stays_open` | agrees |
| `level-theorems-piston-door-compact3x3-door` | `contraption-piston-door--level-theorems-piston-door-co-48156--toggle-theorems-piston-door-compac-67591` | 41 (for ever as 20 ticks) | `PistonDoor.Compact3x3.stays_closed`, `PistonDoor.Compact3x3.closing_times`, `PistonDoor.Compact3x3.state_run` and 3 more | agrees |
| `level-theorems-piston-door-door3x3-door` | `contraption-piston-door--level-theorems-piston-door-do-43946--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `level-theorems-piston-door-door3x3-door` | `contraption-piston-door--level-theorems-piston-door-do-43946--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `level-theorems-piston-door-door3x3-door` | `contraption-piston-door--level-theorems-piston-door-do-43946--toggle-theorems-piston-door-door3x-3169` | 43 (for ever as 20 ticks) | `PistonDoor.Door3x3.stays_open` | agrees |
| `level-theorems-piston-door-door3x3-door` | `contraption-piston-door--level-theorems-piston-door-do-43946--toggle-theorems-piston-door-door3x-45522` | 64 (for ever as 20 ticks) | `PistonDoor.Door3x3.stays_closed`, `PistonDoor.Door3x3.closing_times`, `PistonDoor.Door3x3.state_run` and 3 more | agrees |
| `level-theorems-piston-door-hidden1x2-door` | `contraption-piston-door--level-theorems-piston-door-hi-32593--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `level-theorems-piston-door-hidden1x2-door` | `contraption-piston-door--level-theorems-piston-door-hi-32593--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `level-theorems-piston-door-hidden1x2-door` | `contraption-piston-door--level-theorems-piston-door-hi-32593--toggle-theorems-piston-door-hidden-89177` | 29 (for ever as 20 ticks) | `PistonDoor.Hidden1x2.stays_open` | agrees |
| `level-theorems-piston-door-hidden1x2-door` | `contraption-piston-door--level-theorems-piston-door-hi-32593--toggle-theorems-piston-door-hidden-94208` | 41 (for ever as 20 ticks) | `PistonDoor.Hidden1x2.stays_closed`, `PistonDoor.Hidden1x2.closing_times`, `PistonDoor.Hidden1x2.state_run` and 3 more | agrees |
| `level-theorems-piston-door-hidden2x1-door` | `contraption-piston-door--level-theorems-piston-door-hi-50710--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `level-theorems-piston-door-hidden2x1-door` | `contraption-piston-door--level-theorems-piston-door-hi-50710--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `level-theorems-piston-door-hidden2x1-door` | `contraption-piston-door--level-theorems-piston-door-hi-50710--toggle-theorems-piston-door-hidden-3708` | 29 (for ever as 20 ticks) | `PistonDoor.Hidden2x1.stays_open` | agrees |
| `level-theorems-piston-door-hidden2x1-door` | `contraption-piston-door--level-theorems-piston-door-hi-50710--toggle-theorems-piston-door-hidden-58050` | 41 (for ever as 20 ticks) | `PistonDoor.Hidden2x1.stays_closed`, `PistonDoor.Hidden2x1.closing_times`, `PistonDoor.Hidden2x1.state_run` and 3 more | agrees |
| `level-theorems-piston-door-jeb2x2-door` | `contraption-piston-door--level-theorems-piston-door-je-25735--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `level-theorems-piston-door-jeb2x2-door` | `contraption-piston-door--level-theorems-piston-door-je-25735--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `level-theorems-piston-door-jeb2x2-door` | `contraption-piston-door--level-theorems-piston-door-je-25735--toggle-theorems-piston-door-jeb2x2-33079` | 29 (for ever as 20 ticks) | `PistonDoor.Jeb2x2.stays_open` | agrees |
| `level-theorems-piston-door-jeb2x2-door` | `contraption-piston-door--level-theorems-piston-door-je-25735--toggle-theorems-piston-door-jeb2x2-65339` | 41 (for ever as 20 ticks) | `PistonDoor.Jeb2x2.stays_closed`, `PistonDoor.Jeb2x2.closing_times`, `PistonDoor.Jeb2x2.state_run` and 3 more | agrees |
| `level-theorems-piston-door-simple2x2-door` | `contraption-piston-door--level-theorems-piston-door-si-6133--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `level-theorems-piston-door-simple2x2-door` | `contraption-piston-door--level-theorems-piston-door-si-6133--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `level-theorems-piston-door-simple2x2-door` | `contraption-piston-door--level-theorems-piston-door-si-6133--toggle-theorems-piston-door-simple-37751` | 27 (for ever as 20 ticks) | `PistonDoor.Simple2x2.stays_open` | agrees |
| `level-theorems-piston-door-simple2x2-door` | `contraption-piston-door--level-theorems-piston-door-si-6133--toggle-theorems-piston-door-simple-74284` | 34 (for ever as 20 ticks) | `PistonDoor.Simple2x2.stays_closed`, `PistonDoor.Simple2x2.closing_times`, `PistonDoor.Simple2x2.state_run` and 3 more | agrees |

### Redstone.Frame.StableLamp

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `part` | `frame-stable-lamp--part--sa` | 8 | `Redstone.Frame.StableLamp.eighth_tick`, `Redstone.Frame.StableLamp.v_run`, `Redstone.Frame.StableLamp.second_turn_off` | agrees |
| `part` | `frame-stable-lamp--part--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `part` | `frame-stable-lamp--part--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `union-level` | `frame-stable-lamp--union-level--both` | 8 | `Redstone.Frame.StableLamp.eighth_tick`, `Redstone.Frame.StableLamp.u_run`, `Redstone.Frame.StableLamp.second_turn_off` | agrees |
| `union-level` | `frame-stable-lamp--union-level--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `union-level` | `frame-stable-lamp--union-level--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Analog.Cake

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `analog-cake--circuit--schedule-take-4-rest` | 24 (for ever as 20 ticks) | `Analog.Cake.whole_cake_for_ever` | agrees |
| `circuit` | `analog-cake--circuit--schedule` | 32 | `Analog.Cake.state_run`, `Analog.Cake.rests`, `Analog.Cake.signal_table` and 1 more | agrees |
| `circuit` | `analog-cake--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-cake--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Analog.CompareSubtract

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `compare-a` | `analog-compare-subtract--compare-a--schedule-a-take-8-rest` | 28 (for ever as 20 ticks) | `Analog.CompareSubtract.holds`, `Analog.CompareSubtract.compare_table` | agrees |
| `compare-a` | `analog-compare-subtract--compare-a--schedule-a` | 16 | `Analog.CompareSubtract.ca_run`, `Analog.CompareSubtract.returns`, `Analog.CompareSubtract.compare_table` | agrees |
| `compare-a` | `analog-compare-subtract--compare-a--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `compare-a` | `analog-compare-subtract--compare-a--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `compare-b` | `analog-compare-subtract--compare-b--schedule-b` | 8 | `Analog.CompareSubtract.cb_run`, `Analog.CompareSubtract.side_stronger` | agrees |
| `compare-b` | `analog-compare-subtract--compare-b--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `compare-b` | `analog-compare-subtract--compare-b--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `compare-c` | `analog-compare-subtract--compare-c--schedule-c` | 8 | `Analog.CompareSubtract.cc_run`, `Analog.CompareSubtract.equal_inputs` | agrees |
| `compare-c` | `analog-compare-subtract--compare-c--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `compare-c` | `analog-compare-subtract--compare-c--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `subtract-a` | `analog-compare-subtract--subtract-a--schedule-a-take-8-rest` | 28 (for ever as 20 ticks) | `Analog.CompareSubtract.holds`, `Analog.CompareSubtract.subtract_table`, `Analog.CompareSubtract.delay` | agrees |
| `subtract-a` | `analog-compare-subtract--subtract-a--schedule-a` | 16 | `Analog.CompareSubtract.returns`, `Analog.CompareSubtract.sa_run`, `Analog.CompareSubtract.subtract_table` and 1 more | agrees |
| `subtract-a` | `analog-compare-subtract--subtract-a--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `subtract-a` | `analog-compare-subtract--subtract-a--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `subtract-b` | `analog-compare-subtract--subtract-b--schedule-b` | 8 | `Analog.CompareSubtract.sb_run`, `Analog.CompareSubtract.side_stronger` | agrees |
| `subtract-b` | `analog-compare-subtract--subtract-b--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `subtract-b` | `analog-compare-subtract--subtract-b--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `subtract-c` | `analog-compare-subtract--subtract-c--schedule-c` | 8 | `Analog.CompareSubtract.equal_inputs`, `Analog.CompareSubtract.sc_run` | agrees |
| `subtract-c` | `analog-compare-subtract--subtract-c--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `subtract-c` | `analog-compare-subtract--subtract-c--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Analog.Composter

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `analog-composter--circuit--schedule-rest` | 63 (for ever as 20 ticks) | `Analog.Composter.ready_for_ever`, `Analog.Composter.ripens`, `Analog.Composter.state_run` and 2 more | agrees |
| `circuit` | `analog-composter--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-composter--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Analog.CopperBulb

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `analog-copper-bulb--circuit--schedule` | 16 | `Analog.CopperBulb.state_run`, `Analog.CopperBulb.toggles`, `Analog.CopperBulb.delay` | agrees |
| `circuit` | `analog-copper-bulb--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-copper-bulb--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Analog.Delay

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `analog-delay--circuit--schedule` | 15 | `Analog.Delay.lamp_follows`, `Analog.Delay.state_run`, `Analog.Delay.delay_off` and 2 more | agrees |
| `circuit` | `analog-delay--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-delay--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Analog.Encoder

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `analog-encoder--circuit--schedule-rest` | 50 (for ever as 20 ticks) | `Analog.Encoder.encodes_for_ever`, `Analog.Encoder.encodes9`, `Analog.Encoder.run9_run` and 1 more | agrees |
| `circuit` | `analog-encoder--circuit--schedule-rest-2` | 50 (for ever as 20 ticks) | `Analog.Encoder.encodes_for_ever`, `Analog.Encoder.encodes15`, `Analog.Encoder.run15_run` and 1 more | agrees |
| `circuit` | `analog-encoder--circuit--schedule-rest-3` | 50 (for ever as 20 ticks) | `Analog.Encoder.encodes_for_ever`, `Analog.Encoder.encodes3`, `Analog.Encoder.run3_run` and 1 more | agrees |
| `circuit` | `analog-encoder--circuit--schedule-rest-4` | 50 (for ever as 20 ticks) | `Analog.Encoder.encodes_for_ever`, `Analog.Encoder.encodes4`, `Analog.Encoder.run4_run` and 1 more | agrees |
| `circuit` | `analog-encoder--circuit--schedule-rest-5` | 50 (for ever as 20 ticks) | `Analog.Encoder.encodes_for_ever`, `Analog.Encoder.encodes6`, `Analog.Encoder.run6_run` and 1 more | agrees |
| `circuit` | `analog-encoder--circuit--schedule-rest-6` | 50 (for ever as 20 ticks) | `Analog.Encoder.encodes_for_ever`, `Analog.Encoder.encodes10`, `Analog.Encoder.run10_run` and 1 more | agrees |
| `circuit` | `analog-encoder--circuit--schedule-rest-7` | 50 (for ever as 20 ticks) | `Analog.Encoder.encodes_for_ever`, `Analog.Encoder.encodes13`, `Analog.Encoder.run13_run` and 1 more | agrees |
| `circuit` | `analog-encoder--circuit--schedule-rest-8` | 50 (for ever as 20 ticks) | `Analog.Encoder.encodes_for_ever`, `Analog.Encoder.encodes1`, `Analog.Encoder.run1_run` and 1 more | agrees |
| `circuit` | `analog-encoder--circuit--schedule-rest-9` | 50 (for ever as 20 ticks) | `Analog.Encoder.encodes_for_ever`, `Analog.Encoder.encodes14`, `Analog.Encoder.run14_run` and 1 more | agrees |
| `circuit` | `analog-encoder--circuit--schedule-rest-10` | 50 (for ever as 20 ticks) | `Analog.Encoder.encodes_for_ever`, `Analog.Encoder.encodes0`, `Analog.Encoder.run0_run` and 1 more | agrees |
| `circuit` | `analog-encoder--circuit--schedule-rest-11` | 50 (for ever as 20 ticks) | `Analog.Encoder.encodes_for_ever`, `Analog.Encoder.encodes12`, `Analog.Encoder.run12_run` and 1 more | agrees |
| `circuit` | `analog-encoder--circuit--schedule-rest-12` | 50 (for ever as 20 ticks) | `Analog.Encoder.encodes_for_ever`, `Analog.Encoder.encodes2`, `Analog.Encoder.run2_run` and 1 more | agrees |
| `circuit` | `analog-encoder--circuit--schedule-rest-13` | 50 (for ever as 20 ticks) | `Analog.Encoder.encodes_for_ever`, `Analog.Encoder.encodes8`, `Analog.Encoder.run8_run` and 1 more | agrees |
| `circuit` | `analog-encoder--circuit--schedule-rest-14` | 50 (for ever as 20 ticks) | `Analog.Encoder.encodes_for_ever`, `Analog.Encoder.encodes11`, `Analog.Encoder.run11_run` and 1 more | agrees |
| `circuit` | `analog-encoder--circuit--schedule-rest-15` | 50 (for ever as 20 ticks) | `Analog.Encoder.encodes_for_ever`, `Analog.Encoder.encodes7`, `Analog.Encoder.run7_run` and 1 more | agrees |
| `circuit` | `analog-encoder--circuit--schedule-rest-16` | 50 (for ever as 20 ticks) | `Analog.Encoder.encodes_for_ever`, `Analog.Encoder.encodes5`, `Analog.Encoder.run5_run` and 1 more | agrees |
| `circuit` | `analog-encoder--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-idle-2` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-idle-3` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-idle-4` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-idle-5` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-idle-6` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-idle-7` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-idle-8` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-idle-9` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-idle-10` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-idle-11` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-idle-12` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-idle-13` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-idle-14` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-idle-15` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-idle-16` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-poke-2` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-poke-3` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-poke-4` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-poke-5` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-poke-6` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-poke-7` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-poke-8` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-poke-9` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-poke-10` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-poke-11` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-poke-12` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-poke-13` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-poke-14` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-poke-15` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-encoder--circuit--settle-poke-16` | 30 (rest check) |  | agrees; at rest |

### Analog.FadingLoop

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `analog-fading-loop--circuit--schedule-take-8-rest` | 28 (for ever as 20 ticks) | `Analog.FadingLoop.fed_for_ever` | agrees |
| `circuit` | `analog-fading-loop--circuit--schedule` | 40 | `Analog.FadingLoop.dark`, `Analog.FadingLoop.state_run`, `Analog.FadingLoop.fades` and 2 more | agrees |
| `circuit` | `analog-fading-loop--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-fading-loop--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Analog.Inverter

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `analog-inverter--circuit--schedule-take-39-rest` | 59 (for ever as 20 ticks) | `Analog.Inverter.holds`, `Analog.Inverter.inverts`, `Analog.Inverter.rests` and 1 more | agrees |
| `circuit` | `analog-inverter--circuit--schedule` | 44 | `Analog.Inverter.state_run`, `Analog.Inverter.inverts`, `Analog.Inverter.rests` | agrees |
| `circuit` | `analog-inverter--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-inverter--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Analog.Ladder

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `analog-ladder--circuit--rest` | 20 (for ever as 20 ticks) | `Analog.Ladder.dark_for_ever` | agrees |
| `circuit` | `analog-ladder--circuit--schedule-first` | 23 (a bound number as 20) | `Analog.Ladder.shows3`, `Analog.Ladder.run3_run` | agrees |
| `circuit` | `analog-ladder--circuit--schedule-first-2` | 23 (a bound number as 20) | `Analog.Ladder.shows2`, `Analog.Ladder.run2_run` | agrees |
| `circuit` | `analog-ladder--circuit--schedule-first-3` | 23 (a bound number as 20) | `Analog.Ladder.shows8`, `Analog.Ladder.run8_run` | agrees |
| `circuit` | `analog-ladder--circuit--schedule-first-4` | 23 (a bound number as 20) | `Analog.Ladder.shows7`, `Analog.Ladder.run7_run` | agrees |
| `circuit` | `analog-ladder--circuit--schedule-first-5` | 23 (a bound number as 20) | `Analog.Ladder.shows15`, `Analog.Ladder.run15_run` | agrees |
| `circuit` | `analog-ladder--circuit--schedule-first-6` | 23 (a bound number as 20) | `Analog.Ladder.shows9`, `Analog.Ladder.run9_run` | agrees |
| `circuit` | `analog-ladder--circuit--schedule-first-7` | 23 (a bound number as 20) | `Analog.Ladder.shows5`, `Analog.Ladder.run5_run` | agrees |
| `circuit` | `analog-ladder--circuit--schedule-first-8` | 23 (a bound number as 20) | `Analog.Ladder.shows13`, `Analog.Ladder.run13_run` | agrees |
| `circuit` | `analog-ladder--circuit--schedule-first-9` | 23 (a bound number as 20) | `Analog.Ladder.shows6`, `Analog.Ladder.run6_run` | agrees |
| `circuit` | `analog-ladder--circuit--schedule-first-10` | 23 (a bound number as 20) | `Analog.Ladder.shows14`, `Analog.Ladder.run14_run` | agrees |
| `circuit` | `analog-ladder--circuit--schedule-first-11` | 23 (a bound number as 20) | `Analog.Ladder.shows10`, `Analog.Ladder.run10_run` | agrees |
| `circuit` | `analog-ladder--circuit--schedule-first-12` | 23 (a bound number as 20) | `Analog.Ladder.ladder` | agrees |
| `circuit` | `analog-ladder--circuit--schedule-first-13` | 23 (a bound number as 20) | `Analog.Ladder.shows4`, `Analog.Ladder.run4_run` | agrees |
| `circuit` | `analog-ladder--circuit--schedule-first-14` | 23 (a bound number as 20) | `Analog.Ladder.shows1`, `Analog.Ladder.run1_run` | agrees |
| `circuit` | `analog-ladder--circuit--schedule-first-15` | 23 (a bound number as 20) | `Analog.Ladder.shows12`, `Analog.Ladder.run12_run` | agrees |
| `circuit` | `analog-ladder--circuit--schedule-first-16` | 23 (a bound number as 20) | `Analog.Ladder.shows11`, `Analog.Ladder.run11_run` | agrees |
| `circuit` | `analog-ladder--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-ladder--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Analog.Max

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `analog-max--circuit--schedule` | 56 | `Analog.Max.state_run`, `Analog.Max.table`, `Analog.Max.dust_trace` and 1 more | agrees |
| `circuit` | `analog-max--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-max--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Analog.MaxLines

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `analog-max-lines--circuit--schedule` | 32 | `Analog.MaxLines.state_run`, `Analog.MaxLines.table`, `Analog.MaxLines.fed_back` | agrees |
| `circuit` | `analog-max-lines--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-max-lines--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Analog.MemoryCell

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `analog-memory-cell--circuit--schedule-fifteen-take-16-rest` | 36 (for ever as 20 ticks) | `Analog.MemoryCell.holds_for_ever`, `Analog.MemoryCell.resets_fifteen` | agrees |
| `circuit` | `analog-memory-cell--circuit--schedule-fifteen` | 29 | `Analog.MemoryCell.full_run`, `Analog.MemoryCell.resets_fifteen` | agrees |
| `circuit` | `analog-memory-cell--circuit--schedule-take-16-rest` | 36 (for ever as 20 ticks) | `Analog.MemoryCell.holds_for_ever` | agrees |
| `circuit` | `analog-memory-cell--circuit--schedule-take-32-rest` | 52 (for ever as 20 ticks) | `Analog.MemoryCell.holds_for_ever` | agrees |
| `circuit` | `analog-memory-cell--circuit--schedule` | 55 | `Analog.MemoryCell.resets`, `Analog.MemoryCell.state_run`, `Analog.MemoryCell.keeps_the_stronger` and 2 more | agrees |
| `circuit` | `analog-memory-cell--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-memory-cell--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Analog.SideInput

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `analog-side-input--circuit--schedule` | 34 | `Analog.SideInput.repeater_is_side_input`, `Analog.SideInput.state_run`, `Analog.SideInput.redstone_block_is_side_input` and 3 more | agrees |
| `circuit` | `analog-side-input--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-side-input--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Analog.Sources

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `anchor` | `analog-sources--anchor--anchor-schedule` | 16 | `Analog.Sources.an_run`, `Analog.Sources.anchor_table` | agrees |
| `anchor` | `analog-sources--anchor--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `anchor` | `analog-sources--anchor--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `cauldron` | `analog-sources--cauldron--cauldron-schedule` | 28 | `Analog.Sources.cauldron_table`, `Analog.Sources.cd_run`, `Analog.Sources.cauldron_delay` | agrees |
| `cauldron` | `analog-sources--cauldron--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `cauldron` | `analog-sources--cauldron--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `frame` | `analog-sources--frame--frame-schedule` | 8 | `Analog.Sources.fr_run`, `Analog.Sources.frame_table` | agrees |
| `frame` | `analog-sources--frame--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `frame` | `analog-sources--frame--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `statue` | `analog-sources--statue--statue-schedule` | 20 | `Analog.Sources.st_run`, `Analog.Sources.statue_table` | agrees |

### Analog.Stored

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `bookshelf` | `analog-stored--bookshelf--bookshelf-schedule` | 8 | `Analog.Stored.bookshelf_table`, `Analog.Stored.bs_run` | agrees |
| `bookshelf` | `analog-stored--bookshelf--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `bookshelf` | `analog-stored--bookshelf--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `jukebox` | `analog-stored--jukebox--jukebox-schedule` | 6 | `Analog.Stored.jb_run`, `Analog.Stored.jukebox_plays` | agrees |
| `jukebox` | `analog-stored--jukebox--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `jukebox` | `analog-stored--jukebox--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `lectern` | `analog-stored--lectern--lectern-schedule` | 4 | `Analog.Stored.lb_run`, `Analog.Stored.lectern_book` | agrees |
| `lectern` | `analog-stored--lectern--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `lectern` | `analog-stored--lectern--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `paged` | `analog-stored--paged--paged-schedule` | 4 | `Analog.Stored.lectern_page`, `Analog.Stored.pg_run` | agrees |
| `paged` | `analog-stored--paged--settle-idle` | 30 (rest check) |  | agrees; reacts to the poke |
| `paged` | `analog-stored--paged--settle-poke` | 30 (rest check) |  | agrees; reacts to the poke |

### Analog.SubtractionChain

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `analog-subtraction-chain--circuit--schedule` | 49 | `Analog.SubtractionChain.state_run`, `Analog.SubtractionChain.rests`, `Analog.SubtractionChain.subtracts` and 1 more | agrees |
| `circuit` | `analog-subtraction-chain--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-subtraction-chain--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Analog.Thermometer

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `analog-thermometer--circuit--schedule` | 28 | `Analog.Thermometer.state_run`, `Analog.Thermometer.table`, `Analog.Thermometer.lights_trace` | agrees |
| `circuit` | `analog-thermometer--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-thermometer--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Analog.ThroughBlock

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `analog-through-block--circuit--schedule` | 12 | `Analog.ThroughBlock.full_signal_wins`, `Analog.ThroughBlock.state_run`, `Analog.ThroughBlock.reads_through` | agrees |
| `circuit` | `analog-through-block--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `analog-through-block--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Arithmetic.AnalogAdder

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `arithmetic-analog-adder--circuit--schedule-rest` | 1582 (for ever as 20 ticks) | `Arithmetic.AnalogAdder.saturated_for_ever`, `Arithmetic.AnalogAdder.adds`, `Arithmetic.AnalogAdder.state_run` | agrees |
| `circuit` | `arithmetic-analog-adder--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `arithmetic-analog-adder--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Arithmetic.ComparatorFullAdder

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `arithmetic-comparator-full-adder--circuit--schedule-rest` | 180 (for ever as 20 ticks) | `Arithmetic.ComparatorFullAdder.rests_for_ever`, `Arithmetic.ComparatorFullAdder.state_run`, `Arithmetic.ComparatorFullAdder.table` and 1 more | agrees |
| `circuit` | `arithmetic-comparator-full-adder--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `arithmetic-comparator-full-adder--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Arithmetic.Decoder

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `arithmetic-decoder--circuit--schedule-first-inputs-f-f` | 27 (a bound number as 20) | `Arithmetic.Decoder.decodes`, `Arithmetic.Decoder.decodes00`, `Arithmetic.Decoder.run00_run` | agrees |
| `circuit` | `arithmetic-decoder--circuit--schedule-first-inputs-f-t` | 27 (a bound number as 20) | `Arithmetic.Decoder.decodes`, `Arithmetic.Decoder.decodes01`, `Arithmetic.Decoder.run01_run` | agrees |
| `circuit` | `arithmetic-decoder--circuit--schedule-first-inputs-t-f` | 27 (a bound number as 20) | `Arithmetic.Decoder.decodes`, `Arithmetic.Decoder.decodes10`, `Arithmetic.Decoder.run10_run` and 1 more | agrees |
| `circuit` | `arithmetic-decoder--circuit--schedule-first-inputs-t-t` | 27 (a bound number as 20) | `Arithmetic.Decoder.decodes`, `Arithmetic.Decoder.decodes11`, `Arithmetic.Decoder.run11_run` | agrees |
| `circuit` | `arithmetic-decoder--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `arithmetic-decoder--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Arithmetic.FourBitAdder

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `arithmetic-four-bit-adder--circuit--schedule-first-inputs-0-0-f` | 51 (a bound number as 20) | `Arithmetic.FourBitAdder.case_0_0_0`, `Arithmetic.FourBitAdder.run_0_0_0_run` | agrees |
| `circuit` | `arithmetic-four-bit-adder--circuit--schedule-first-inputs-0-0-t` | 51 (a bound number as 20) | `Arithmetic.FourBitAdderMore.case_0_0_1`, `Arithmetic.FourBitAdderMore.run_0_0_1_run` | agrees |
| `circuit` | `arithmetic-four-bit-adder--circuit--schedule-first-inputs-0-15-t` | 51 (a bound number as 20) | `Arithmetic.FourBitAdderCells.case_0_15_1`, `Arithmetic.FourBitAdderCells.run_0_15_1_run` | agrees |
| `circuit` | `arithmetic-four-bit-adder--circuit--schedule-first-inputs-15-0-t` | 51 (a bound number as 20) | `Arithmetic.FourBitAdder.case_15_0_1`, `Arithmetic.FourBitAdder.run_15_0_1_run`, `Arithmetic.FourBitAdder.carry_ripples` | agrees |
| `circuit` | `arithmetic-four-bit-adder--circuit--schedule-first-inputs-15-15-t` | 51 (a bound number as 20) | `Arithmetic.FourBitAdderMore.case_15_15_1`, `Arithmetic.FourBitAdderMore.run_15_15_1_run` | agrees |
| `circuit` | `arithmetic-four-bit-adder--circuit--schedule-first-inputs-2-2-f` | 51 (a bound number as 20) | `Arithmetic.FourBitAdderCells.case_2_2_0`, `Arithmetic.FourBitAdderCells.run_2_2_0_run` | agrees |
| `circuit` | `arithmetic-four-bit-adder--circuit--schedule-first-inputs-20-20-f` | 51 (a bound number as 20) | `Arithmetic.FourBitAdder.adds`, `Arithmetic.FourBitAdderCells.adds`, `Arithmetic.FourBitAdderCells.ten_inputs` and 2 more | agrees |
| `circuit` | `arithmetic-four-bit-adder--circuit--schedule-first-inputs-20-20-t` | 51 (a bound number as 20) | `Arithmetic.FourBitAdder.adds`, `Arithmetic.FourBitAdderCells.adds`, `Arithmetic.FourBitAdderCells.ten_inputs` and 2 more | agrees |
| `circuit` | `arithmetic-four-bit-adder--circuit--schedule-first-inputs-5-10-f` | 51 (a bound number as 20) | `Arithmetic.FourBitAdder.case_5_10_0`, `Arithmetic.FourBitAdder.run_5_10_0_run` | agrees |
| `circuit` | `arithmetic-four-bit-adder--circuit--schedule-first-inputs-6-5-f` | 51 (a bound number as 20) | `Arithmetic.FourBitAdderCells.case_6_5_0`, `Arithmetic.FourBitAdderCells.run_6_5_0_run` | agrees |
| `circuit` | `arithmetic-four-bit-adder--circuit--schedule-first-inputs-8-8-f` | 51 (a bound number as 20) | `Arithmetic.FourBitAdderMore.case_8_8_0`, `Arithmetic.FourBitAdderMore.run_8_8_0_run` | agrees |
| `circuit` | `arithmetic-four-bit-adder--circuit--schedule-first-inputs-9-5-f` | 51 (a bound number as 20) | `Arithmetic.FourBitAdderCells.case_9_5_0`, `Arithmetic.FourBitAdderCells.run_9_5_0_run` | agrees |
| `circuit` | `arithmetic-four-bit-adder--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `arithmetic-four-bit-adder--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Arithmetic.FullAdder

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `arithmetic-full-adder--circuit--schedule-first-inputs-f-f-f` | 33 (a bound number as 20) | `Arithmetic.FullAdder.adds`, `Arithmetic.FullAdder.case_000`, `Arithmetic.FullAdder.run_000_run` | agrees |
| `circuit` | `arithmetic-full-adder--circuit--schedule-first-inputs-f-f-t` | 33 (a bound number as 20) | `Arithmetic.FullAdder.adds`, `Arithmetic.FullAdder.case_001`, `Arithmetic.FullAdder.run_001_run` | agrees |
| `circuit` | `arithmetic-full-adder--circuit--schedule-first-inputs-f-t-f` | 33 (a bound number as 20) | `Arithmetic.FullAdder.adds`, `Arithmetic.FullAdder.case_010`, `Arithmetic.FullAdder.run_010_run` | agrees |
| `circuit` | `arithmetic-full-adder--circuit--schedule-first-inputs-f-t-t` | 33 (a bound number as 20) | `Arithmetic.FullAdder.adds`, `Arithmetic.FullAdder.case_011`, `Arithmetic.FullAdder.run_011_run` | agrees |
| `circuit` | `arithmetic-full-adder--circuit--schedule-first-inputs-t-f-f` | 33 (a bound number as 20) | `Arithmetic.FullAdder.adds`, `Arithmetic.FullAdder.case_100`, `Arithmetic.FullAdder.run_100_run` | agrees |
| `circuit` | `arithmetic-full-adder--circuit--schedule-first-inputs-t-f-t` | 33 (a bound number as 20) | `Arithmetic.FullAdder.adds`, `Arithmetic.FullAdder.case_101`, `Arithmetic.FullAdder.run_101_run` and 1 more | agrees |
| `circuit` | `arithmetic-full-adder--circuit--schedule-first-inputs-t-t-f` | 33 (a bound number as 20) | `Arithmetic.FullAdder.adds`, `Arithmetic.FullAdder.case_110`, `Arithmetic.FullAdder.run_110_run` | agrees |
| `circuit` | `arithmetic-full-adder--circuit--schedule-first-inputs-t-t-t` | 33 (a bound number as 20) | `Arithmetic.FullAdder.adds`, `Arithmetic.FullAdder.case_111`, `Arithmetic.FullAdder.run_111_run` | agrees |
| `circuit` | `arithmetic-full-adder--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `arithmetic-full-adder--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Arithmetic.HalfAdder

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `arithmetic-half-adder--circuit--schedule-first-inputs-f-f` | 25 (a bound number as 20) | `Arithmetic.HalfAdder.adds`, `Arithmetic.HalfAdder.adds00`, `Arithmetic.HalfAdder.run00_run` | agrees |
| `circuit` | `arithmetic-half-adder--circuit--schedule-first-inputs-f-t` | 25 (a bound number as 20) | `Arithmetic.HalfAdder.adds`, `Arithmetic.HalfAdder.adds01`, `Arithmetic.HalfAdder.run01_run` and 1 more | agrees |
| `circuit` | `arithmetic-half-adder--circuit--schedule-first-inputs-t-f` | 25 (a bound number as 20) | `Arithmetic.HalfAdder.adds`, `Arithmetic.HalfAdder.adds10` | agrees |
| `circuit` | `arithmetic-half-adder--circuit--schedule-first-inputs-t-t` | 25 (a bound number as 20) | `Arithmetic.HalfAdder.adds`, `Arithmetic.HalfAdder.adds11`, `Arithmetic.HalfAdder.run11_run` and 1 more | agrees |
| `circuit` | `arithmetic-half-adder--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `arithmetic-half-adder--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `arithmetic-half-adder--circuit--walk-schedule-rest` | 60 (for ever as 20 ticks) | `Arithmetic.HalfAdder.walk`, `Arithmetic.HalfAdder.step_run`, `Arithmetic.HalfAdder.run10_run` and 1 more | agrees |

### Arithmetic.SevenSegment

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `arithmetic-seven-segment--circuit--schedule-first-inputs-f-f` | 28 (a bound number as 20) | `Arithmetic.SevenSegment.shows`, `Arithmetic.SevenSegment.shows0`, `Arithmetic.SevenSegment.run0_run` | agrees |
| `circuit` | `arithmetic-seven-segment--circuit--schedule-first-inputs-f-t` | 28 (a bound number as 20) | `Arithmetic.SevenSegment.shows`, `Arithmetic.SevenSegment.shows2`, `Arithmetic.SevenSegment.run2_run` | agrees |
| `circuit` | `arithmetic-seven-segment--circuit--schedule-first-inputs-t-f` | 28 (a bound number as 20) | `Arithmetic.SevenSegment.shows`, `Arithmetic.SevenSegment.shows1`, `Arithmetic.SevenSegment.run1_run` and 1 more | agrees |
| `circuit` | `arithmetic-seven-segment--circuit--schedule-first-inputs-t-t` | 28 (a bound number as 20) | `Arithmetic.SevenSegment.shows`, `Arithmetic.SevenSegment.shows3`, `Arithmetic.SevenSegment.run3_run` | agrees |
| `circuit` | `arithmetic-seven-segment--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `arithmetic-seven-segment--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Arithmetic.SevenSegmentDecimal

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `arithmetic-seven-segment-decimal--circuit--schedule` | 80 (a bound number as 20) | `Arithmetic.SevenSegmentDecimal.shows`, `Arithmetic.SevenSegmentDecimal.shows6`, `Arithmetic.SevenSegmentDecimal.run6_run` | agrees |
| `circuit` | `arithmetic-seven-segment-decimal--circuit--schedule-2` | 80 (a bound number as 20) | `Arithmetic.SevenSegmentDecimal.shows`, `Arithmetic.SevenSegmentDecimal.shows1`, `Arithmetic.SevenSegmentDecimal.run1_run` | agrees |
| `circuit` | `arithmetic-seven-segment-decimal--circuit--schedule-3` | 80 (a bound number as 20) | `Arithmetic.SevenSegmentDecimal.shows`, `Arithmetic.SevenSegmentDecimal.shows8`, `Arithmetic.SevenSegmentDecimal.run8_run` and 1 more | agrees |
| `circuit` | `arithmetic-seven-segment-decimal--circuit--schedule-4` | 80 (a bound number as 20) | `Arithmetic.SevenSegmentDecimal.shows`, `Arithmetic.SevenSegmentDecimal.shows3`, `Arithmetic.SevenSegmentDecimal.run3_run` | agrees |
| `circuit` | `arithmetic-seven-segment-decimal--circuit--schedule-5` | 80 (a bound number as 20) | `Arithmetic.SevenSegmentDecimal.shows`, `Arithmetic.SevenSegmentDecimal.shows5`, `Arithmetic.SevenSegmentDecimal.run5_run` | agrees |
| `circuit` | `arithmetic-seven-segment-decimal--circuit--schedule-6` | 80 (a bound number as 20) | `Arithmetic.SevenSegmentDecimal.shows`, `Arithmetic.SevenSegmentDecimal.shows4`, `Arithmetic.SevenSegmentDecimal.run4_run` | agrees |
| `circuit` | `arithmetic-seven-segment-decimal--circuit--schedule-7` | 80 (a bound number as 20) | `Arithmetic.SevenSegmentDecimal.shows`, `Arithmetic.SevenSegmentDecimal.shows9`, `Arithmetic.SevenSegmentDecimal.run9_run` | agrees |
| `circuit` | `arithmetic-seven-segment-decimal--circuit--schedule-8` | 80 (a bound number as 20) | `Arithmetic.SevenSegmentDecimal.shows`, `Arithmetic.SevenSegmentDecimal.shows0`, `Arithmetic.SevenSegmentDecimal.run0_run` | agrees |
| `circuit` | `arithmetic-seven-segment-decimal--circuit--schedule-9` | 80 (a bound number as 20) | `Arithmetic.SevenSegmentDecimal.shows`, `Arithmetic.SevenSegmentDecimal.shows2`, `Arithmetic.SevenSegmentDecimal.run2_run` | agrees |
| `circuit` | `arithmetic-seven-segment-decimal--circuit--schedule-10` | 80 (a bound number as 20) | `Arithmetic.SevenSegmentDecimal.shows`, `Arithmetic.SevenSegmentDecimal.shows7`, `Arithmetic.SevenSegmentDecimal.run7_run` | agrees |
| `circuit` | `arithmetic-seven-segment-decimal--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `arithmetic-seven-segment-decimal--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Arithmetic.TwoBitAdder

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-f-f-f-f-f-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_0_0_0`, `Arithmetic.TwoBitAdder.adds_low` and 4 more | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-f-f-f-f-t-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_0_0_1`, `Arithmetic.TwoBitAdder.adds_low` and 4 more | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-f-f-f-t-f-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_0_2_0`, `Arithmetic.TwoBitAdder.run_0_2_0_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-f-f-f-t-t-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_0_2_1`, `Arithmetic.TwoBitAdder.run_0_2_1_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-f-f-t-f-f-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_0_1_0`, `Arithmetic.TwoBitAdder.adds_low` and 4 more | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-f-f-t-f-t-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_0_1_1`, `Arithmetic.TwoBitAdder.adds_low` and 4 more | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-f-f-t-t-f-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_0_3_0`, `Arithmetic.TwoBitAdder.run_0_3_0_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-f-f-t-t-t-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_0_3_1`, `Arithmetic.TwoBitAdder.run_0_3_1_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-f-t-f-f-f-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_2_0_0`, `Arithmetic.TwoBitAdder.run_2_0_0_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-f-t-f-f-t-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_2_0_1`, `Arithmetic.TwoBitAdder.run_2_0_1_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-f-t-f-t-f-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_2_2_0`, `Arithmetic.TwoBitAdder.run_2_2_0_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-f-t-f-t-t-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_2_2_1`, `Arithmetic.TwoBitAdder.run_2_2_1_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-f-t-t-f-f-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_2_1_0`, `Arithmetic.TwoBitAdder.run_2_1_0_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-f-t-t-f-t-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_2_1_1`, `Arithmetic.TwoBitAdder.run_2_1_1_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-f-t-t-t-f-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_2_3_0`, `Arithmetic.TwoBitAdder.run_2_3_0_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-f-t-t-t-t-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_2_3_1`, `Arithmetic.TwoBitAdder.run_2_3_1_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-first-inputs-t-t-f-f-t` | 39 (a bound number as 20) | `Arithmetic.TwoBitAdder.at_once_3_0_1`, `Arithmetic.TwoBitAdder.once_3_0_1_run`, `Arithmetic.TwoBitAdder.carry_ripples` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-t-f-f-f-f-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_1_0_0`, `Arithmetic.TwoBitAdder.adds_low` and 4 more | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-t-f-f-f-t-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_1_0_1`, `Arithmetic.TwoBitAdder.adds_low` and 4 more | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-t-f-f-t-f-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_1_2_0`, `Arithmetic.TwoBitAdder.run_1_2_0_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-t-f-f-t-t-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_1_2_1`, `Arithmetic.TwoBitAdder.run_1_2_1_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-t-f-t-f-f-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_1_1_0`, `Arithmetic.TwoBitAdder.adds_low` and 4 more | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-t-f-t-f-t-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_1_1_1`, `Arithmetic.TwoBitAdder.adds_low` and 4 more | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-t-f-t-t-f-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_1_3_0`, `Arithmetic.TwoBitAdder.run_1_3_0_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-t-f-t-t-t-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_1_3_1`, `Arithmetic.TwoBitAdder.run_1_3_1_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-t-t-f-f-f-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_3_0_0`, `Arithmetic.TwoBitAdder.run_3_0_0_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-t-t-f-f-t-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_3_0_1`, `Arithmetic.TwoBitAdder.run_3_0_1_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-t-t-f-t-f-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_3_2_0`, `Arithmetic.TwoBitAdder.run_3_2_0_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-t-t-f-t-t-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_3_2_1`, `Arithmetic.TwoBitAdder.run_3_2_1_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-t-t-t-f-f-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_3_1_0`, `Arithmetic.TwoBitAdder.run_3_1_0_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-t-t-t-f-t-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_3_1_1`, `Arithmetic.TwoBitAdder.run_3_1_1_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-t-t-t-t-f-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_3_3_0`, `Arithmetic.TwoBitAdder.run_3_3_0_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--schedule-t-t-t-t-t-20` | 50 (a bound number as 20) | `Arithmetic.TwoBitAdder.adds`, `Arithmetic.TwoBitAdder.case_3_3_1`, `Arithmetic.TwoBitAdder.run_3_3_1_run` | agrees |
| `circuit` | `arithmetic-two-bit-adder--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `arithmetic-two-bit-adder--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Basics.DustDecay

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `basics-dust-decay--circuit--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `Basics.DustDecay.stays_on`, `Basics.DustDecay.decay` | agrees |
| `circuit` | `basics-dust-decay--circuit--schedule` | 4 | `Basics.DustDecay.state_run`, `Basics.DustDecay.switches_off` | agrees |
| `circuit` | `basics-dust-decay--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `basics-dust-decay--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Basics.HopperPair

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `basics-hopper-pair--circuit--schedule` | 10 | `Basics.HopperPair.all_moved`, `Basics.HopperPair.state_run`, `Basics.HopperPair.second_item` and 2 more | agrees |
| `circuit` | `basics-hopper-pair--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `basics-hopper-pair--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Basics.LeverLamp

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `basics-lever-lamp--circuit--schedule-rest` | 27 (for ever as 20 ticks) | `Basics.LeverLamp.lamp_stays_dark`, `Basics.LeverLamp.state_run`, `Basics.LeverLamp.lamp_off_delay` and 2 more | agrees |
| `circuit` | `basics-lever-lamp--circuit--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `Basics.LeverLamp.lamp_stays_lit` | agrees |
| `circuit` | `basics-lever-lamp--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `basics-lever-lamp--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Basics.RSLatch

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `basics-rslatch--circuit--memory-rsnor-latch-race-schedule-r-75172` | 16 | `Memory.RSNorLatch.raceReset_run`, `Memory.RSNorLatch.release_both_reset_first` | agrees |
| `circuit` | `basics-rslatch--circuit--memory-rsnor-latch-race-schedule` | 16 | `Memory.RSNorLatch.race_run`, `Memory.RSNorLatch.release_both` | agrees |
| `circuit` | `basics-rslatch--circuit--memory-rsnor-latch-schedule-take-15-rest` | 35 (for ever as 20 ticks) | `Memory.RSNorLatch.both_from_reset` | agrees |
| `circuit` | `basics-rslatch--circuit--memory-rsnor-latch-schedule-take-49-rest` | 69 (for ever as 20 ticks) | `Memory.RSNorLatch.both_from_set`, `Memory.RSNorLatch.release_set_first`, `Memory.RSNorLatch.set_ignores_set` and 3 more | agrees |
| `circuit` | `basics-rslatch--circuit--memory-rsnor-latch-schedule` | 68 | `Memory.RSNorLatch.release_set_first`, `Memory.RSNorLatch.state_run` | agrees |
| `circuit` | `basics-rslatch--circuit--rest` | 20 (for ever as 20 ticks) | `Basics.RSLatch.holds_reset` | agrees |
| `circuit` | `basics-rslatch--circuit--schedule-take-13-rest` | 33 (for ever as 20 ticks) | `Basics.RSLatch.back_to_start`, `Basics.RSLatch.state_run`, `Basics.RSLatch.reset` and 2 more | agrees |
| `circuit` | `basics-rslatch--circuit--schedule-take-5-rest` | 25 (for ever as 20 ticks) | `Basics.RSLatch.holds_set` | agrees |
| `circuit` | `basics-rslatch--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `basics-rslatch--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Basics.RepeaterClock

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `basics-repeater-clock--circuit--schedule-take-10-rest` | 30 (for ever as 20 ticks) | `Clock.ForeverRepeaterClock.runs_for_ever`, `Basics.RepeaterClock.cycle`, `Basics.RepeaterClock.state_run` and 2 more | agrees |
| `circuit` | `basics-repeater-clock--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `basics-repeater-clock--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Basics.RepeaterDelay

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit1` | `basics-repeater-delay--circuit1--schedule1` | 3 | `Basics.RepeaterDelay.delay_one`, `Basics.RepeaterDelay.one_run` | agrees |
| `circuit1` | `basics-repeater-delay--circuit1--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit1` | `basics-repeater-delay--circuit1--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit2` | `basics-repeater-delay--circuit2--schedule2` | 5 | `Basics.RepeaterDelay.delay_two`, `Basics.RepeaterDelay.two_run` | agrees |
| `circuit2` | `basics-repeater-delay--circuit2--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit2` | `basics-repeater-delay--circuit2--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit3` | `basics-repeater-delay--circuit3--schedule3` | 7 | `Basics.RepeaterDelay.delay_three`, `Basics.RepeaterDelay.three_run` | agrees |
| `circuit3` | `basics-repeater-delay--circuit3--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit3` | `basics-repeater-delay--circuit3--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit4` | `basics-repeater-delay--circuit4--schedule4` | 9 | `Basics.RepeaterDelay.delay_four`, `Basics.RepeaterDelay.four_run`, `Basics.RepeaterDelay.delay_four_pending` | agrees |
| `circuit4` | `basics-repeater-delay--circuit4--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit4` | `basics-repeater-delay--circuit4--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Basics.StickyPiston

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `basics-sticky-piston--circuit--schedule-take-4-rest` | 24 (for ever as 20 ticks) | `Basics.StickyPiston.stays_extended`, `Basics.StickyPiston.piston_extends`, `PistonBasic.BlockDropping.pulse_of_three_pulls` and 2 more | agrees |
| `circuit` | `basics-sticky-piston--circuit--schedule` | 8 | `Basics.StickyPiston.back_to_start`, `Basics.StickyPiston.state_run`, `Basics.StickyPiston.piston_retracts` | agrees |
| `circuit` | `basics-sticky-piston--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `basics-sticky-piston--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Basics.TorchInverter

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `basics-torch-inverter--circuit--rest` | 20 (for ever as 20 ticks) | `Basics.TorchInverter.off_gives_on` | agrees |
| `circuit` | `basics-torch-inverter--circuit--schedule-rest` | 26 (for ever as 20 ticks) | `Basics.TorchInverter.back_to_start`, `Basics.TorchInverter.state_run`, `Basics.TorchInverter.off_gives_on_after_two` and 1 more | agrees |
| `circuit` | `basics-torch-inverter--circuit--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `Basics.TorchInverter.on_gives_off` | agrees |
| `circuit` | `basics-torch-inverter--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `basics-torch-inverter--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Clock.ComparatorFader

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `clock-comparator-fader--circuit--schedule-take-37-cycle36` | 109 (cycle of period 36) | `Clock.ComparatorFader.cycle`, `Clock.ComparatorFader.state_run`, `Clock.ComparatorFader.one_period` and 2 more | agrees |
| `circuit` | `clock-comparator-fader--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `clock-comparator-fader--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Clock.ComparatorSubtraction

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `clock-comparator-subtraction--circuit--schedule-take-6-rest` | 26 (for ever as 20 ticks) | `Clock.ForeverComparatorSubtraction.runs_for_ever`, `Clock.ComparatorSubtraction.state_run`, `Clock.ComparatorSubtraction.alternates` and 2 more | agrees |
| `circuit` | `clock-comparator-subtraction--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `clock-comparator-subtraction--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Clock.RapidClock

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `clock-rapid-clock--circuit--schedule-early-rest` | 84 (for ever as 20 ticks) | `Clock.RapidClock.poke_too_early`, `Clock.RapidClock.estate_run` | agrees |
| `circuit` | `clock-rapid-clock--circuit--schedule-late-rest` | 116 (for ever as 20 ticks) | `Clock.RapidClock.poke_relights`, `Clock.RapidClock.lstate_run`, `Clock.RapidClock.burnt_out` and 2 more | agrees |
| `circuit` | `clock-rapid-clock--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `clock-rapid-clock--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Clock.RepeaterLoop

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `clock-repeater-loop--circuit--pulse-schedule` | 15 (cycle of period 4) | `Clock.RepeaterLoop.pstate_run`, `Clock.RepeaterLoop.pulse_alternates`, `Clock.RepeaterLoop.pulse_cycle` | agrees |
| `circuit` | `clock-repeater-loop--circuit--schedule-take-7-rest` | 27 (for ever as 20 ticks) | `Clock.ForeverRepeaterLoop.runs_for_ever`, `Clock.RepeaterLoop.state_run`, `Clock.RepeaterLoop.alternates` and 3 more | agrees |
| `circuit` | `clock-repeater-loop--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `clock-repeater-loop--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `slow` | `clock-repeater-loop--slow--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `slow` | `clock-repeater-loop--slow--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `slow` | `clock-repeater-loop--slow--slow-schedule-take-24-cycle16` | 56 (cycle of period 16) | `Clock.RepeaterLoop.slow_cycle`, `Clock.ForeverRepeaterLoop.slow_runs_for_ever`, `Clock.RepeaterLoop.sstate_run` and 2 more | agrees |

### Clock.RepeaterRing

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `clock-repeater-ring--circuit--schedule-take-10-rest` | 30 (for ever as 20 ticks) | `Clock.RepeaterRing.runs_for_ever`, `Clock.RepeaterRing.cycle`, `Clock.RepeaterRing.state_run` and 1 more | agrees |
| `circuit` | `clock-repeater-ring--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `clock-repeater-ring--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `mixed` | `clock-repeater-ring--mixed--mixed-schedule` | 62 (cycle of period 20) | `Clock.RepeaterRing.mstate_run`, `Clock.RepeaterRing.mixed_period`, `Clock.RepeaterRing.mixed_cycle` and 2 more | agrees |
| `mixed` | `clock-repeater-ring--mixed--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `mixed` | `clock-repeater-ring--mixed--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `slow` | `clock-repeater-ring--slow--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `slow` | `clock-repeater-ring--slow--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `slow` | `clock-repeater-ring--slow--slow-schedule` | 74 (cycle of period 32) | `Clock.RepeaterRing.sstate_run`, `Clock.RepeaterRing.slow_pulse_goes_round`, `Clock.RepeaterRing.slow_cycle` and 1 more | agrees |

### Clock.TorchBurnout

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `clock-torch-burnout--circuit--schedule-take-1-cycle220` | 441 (cycle of period 220) | `Clock.TorchBurnout.cycle`, `Clock.TorchBurnout.restarts`, `Clock.TorchBurnout.state_run` and 6 more | agrees |
| `circuit` | `clock-torch-burnout--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `clock-torch-burnout--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Clock.TorchRepeater

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `clock-torch-repeater--circuit--schedule-take-60-cycle24` | 108 (cycle of period 24) | `Clock.TorchRepeater.cycle`, `Clock.TorchRepeater.state_run`, `Clock.TorchRepeater.signal_goes_round` and 2 more | agrees |
| `circuit` | `clock-torch-repeater--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `clock-torch-repeater--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Clock.TorchRing3

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `clock-torch-ring3--circuit--schedule-take-60-cycle12` | 84 (cycle of period 12) | `Clock.TorchRing3.cycle`, `Clock.ForeverTorchRing3.runs_for_ever`, `Clock.TorchRing3.state_run` and 2 more | agrees |
| `circuit` | `clock-torch-ring3--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `clock-torch-ring3--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Clock.TorchRing5

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `clock-torch-ring5--circuit--schedule-take-60-cycle20` | 100 (cycle of period 20) | `Clock.TorchRing5.cycle`, `Clock.TorchRing5.state_run`, `Clock.TorchRing5.signal_goes_round` and 2 more | agrees |
| `circuit` | `clock-torch-ring5--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `clock-torch-ring5--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### ContainerSignal.BarrelFilling

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `container-signal-barrel-filling--circuit--schedule-rest` | 40 (for ever as 20 ticks) | `ContainerSignal.BarrelFilling.full_reading_for_ever`, `ContainerSignal.BarrelFilling.fills_and_reads`, `ContainerSignal.BarrelFilling.state_run` | agrees |
| `circuit` | `container-signal-barrel-filling--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `container-signal-barrel-filling--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### ContainerSignal.DropperHopperPulse

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `container-signal-dropper-hopper-pulse--circuit--long-pulse` | 34 | `ContainerSignal.DropperHopperPulse.long_run`, `ContainerSignal.DropperHopperPulse.long_pulse`, `ContainerSignal.DropperHopperPulse.short_pulse` | agrees |
| `circuit` | `container-signal-dropper-hopper-pulse--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `container-signal-dropper-hopper-pulse--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `container-signal-dropper-hopper-pulse--circuit--short-pulse` | 20 | `ContainerSignal.DropperHopperPulse.short_run`, `ContainerSignal.DropperHopperPulse.short_pulse` | agrees |

### ContainerSignal.DropperPair

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `item-above` | `container-signal-dropper-pair--item-above--schedule-rest` | 36 (for ever as 20 ticks) | `ContainerSignal.DropperPair.item_stays_below`, `ContainerSignal.DropperPair.above_run`, `ContainerSignal.DropperPair.pulse_from_above` | agrees |
| `item-above` | `container-signal-dropper-pair--item-above--schedule-take-16-schedule` | 32 | `ContainerSignal.DropperPair.again_run`, `ContainerSignal.DropperPair.second_pulse` | agrees |
| `item-above` | `container-signal-dropper-pair--item-above--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `item-above` | `container-signal-dropper-pair--item-above--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `item-below` | `container-signal-dropper-pair--item-below--schedule-rest` | 36 (for ever as 20 ticks) | `ContainerSignal.DropperPair.item_stays_below`, `ContainerSignal.DropperPair.below_run`, `ContainerSignal.DropperPair.pulse_from_below` | agrees |
| `item-below` | `container-signal-dropper-pair--item-below--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `item-below` | `container-signal-dropper-pair--item-below--settle-poke` | 30 (rest check) |  | agrees; at rest |

### ContainerSignal.DropperTFF

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `item-in-first` | `container-signal-dropper-tff--item-in-first--schedule-rest` | 36 (for ever as 20 ticks) | `ContainerSignal.DropperTFF.stays`, `ContainerSignal.DropperTFF.first_run`, `ContainerSignal.DropperTFF.toggles` and 1 more | agrees |
| `item-in-first` | `container-signal-dropper-tff--item-in-first--schedule-take-16-schedule` | 32 | `ContainerSignal.DropperTFF.again_run`, `ContainerSignal.DropperTFF.two_pulses` | agrees |
| `item-in-first` | `container-signal-dropper-tff--item-in-first--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `item-in-first` | `container-signal-dropper-tff--item-in-first--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `item-in-second` | `container-signal-dropper-tff--item-in-second--schedule-rest` | 36 (for ever as 20 ticks) | `ContainerSignal.DropperTFF.stays`, `ContainerSignal.DropperTFF.second_run`, `ContainerSignal.DropperTFF.toggles` and 1 more | agrees |
| `item-in-second` | `container-signal-dropper-tff--item-in-second--schedule-take-16-schedule` | 32 | `ContainerSignal.DropperTFF.back_run`, `ContainerSignal.DropperTFF.two_pulses` | agrees |
| `item-in-second` | `container-signal-dropper-tff--item-in-second--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `item-in-second` | `container-signal-dropper-tff--item-in-second--settle-poke` | 30 (rest check) |  | agrees; at rest |

### ContainerSignal.ForeverHopperClock

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `clock-one` | `container-signal-forever-hopper-clock--clock-one--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `ContainerSignal.ForeverHopperClock.counts_for_ever_one`, `ContainerSignal.ForeverHopperClock.lamp_for_ever_one`, `ContainerSignal.ForeverHopperClock.level_for_ever_one` and 5 more | agrees |
| `clock-one` | `container-signal-forever-hopper-clock--clock-one--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `clock-one` | `container-signal-forever-hopper-clock--clock-one--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `clock-three` | `container-signal-forever-hopper-clock--clock-three--schedule-many-take-10-rest` | 30 (for ever as 20 ticks) | `ContainerSignal.ForeverHopperClock.counts_for_ever_three`, `ContainerSignal.ForeverHopperClock.lamp_for_ever_three`, `ContainerSignal.ForeverHopperClock.level_for_ever_three` and 5 more | agrees |
| `clock-three` | `container-signal-forever-hopper-clock--clock-three--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `clock-three` | `container-signal-forever-hopper-clock--clock-three--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `clock-two` | `container-signal-forever-hopper-clock--clock-two--schedule-many-take-10-rest` | 30 (for ever as 20 ticks) | `ContainerSignal.ForeverHopperClock.counts_for_ever_two`, `ContainerSignal.ForeverHopperClock.lamp_for_ever_two`, `ContainerSignal.ForeverHopperClock.level_for_ever_two` and 5 more | agrees |
| `clock-two` | `container-signal-forever-hopper-clock--clock-two--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `clock-two` | `container-signal-forever-hopper-clock--clock-two--settle-poke` | 30 (rest check) |  | agrees; at rest |

### ContainerSignal.Fullness

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `barrel` | `container-signal-fullness--barrel--barrel-schedule` | 2 | `ContainerSignal.Fullness.barrel_reads` | agrees |
| `barrel` | `container-signal-fullness--barrel--settle-idle` | 30 (rest check) |  | agrees; reacts to the poke |
| `barrel` | `container-signal-fullness--barrel--settle-poke` | 30 (rest check) |  | agrees; reacts to the poke |
| `passive` | `container-signal-fullness--passive--schedule-rest` | 24 (for ever as 20 ticks) | `ContainerSignal.Fullness.reads_for_ever`, `ContainerSignal.Fullness.state_run`, `ContainerSignal.Fullness.reads_after_two_ticks` and 1 more | agrees |
| `passive` | `container-signal-fullness--passive--settle-idle` | 30 (rest check) |  | agrees; reacts to the poke |
| `passive` | `container-signal-fullness--passive--settle-poke` | 30 (rest check) |  | agrees; reacts to the poke |
| `ticking` | `container-signal-fullness--ticking--settle-idle` | 30 (rest check) |  | agrees; reacts to the poke |
| `ticking` | `container-signal-fullness--ticking--settle-poke` | 30 (rest check) |  | agrees; reacts to the poke |
| `ticking` | `container-signal-fullness--ticking--ticking-schedule` | 4 | `ContainerSignal.Fullness.tick_run`, `ContainerSignal.Fullness.ticking_read` | agrees |

### ContainerSignal.HopperClock

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit1` | `container-signal-hopper-clock--circuit1--schedule1` | 33 | `ContainerSignal.HopperClock.one_run`, `ContainerSignal.HopperClock.ticks_one`, `ContainerSignal.HopperClock.cycle_one` | agrees |
| `circuit1` | `container-signal-hopper-clock--circuit1--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit1` | `container-signal-hopper-clock--circuit1--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit2` | `container-signal-hopper-clock--circuit2--schedule2` | 48 | `ContainerSignal.HopperClock.two_run`, `ContainerSignal.HopperClock.ticks_two`, `ContainerSignal.HopperClock.cycle_two` | agrees |
| `circuit2` | `container-signal-hopper-clock--circuit2--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit2` | `container-signal-hopper-clock--circuit2--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit3` | `container-signal-hopper-clock--circuit3--schedule3` | 80 | `ContainerSignal.HopperClock.three_run`, `ContainerSignal.HopperClock.ticks_three`, `ContainerSignal.HopperClock.cycle_three` | agrees |
| `circuit3` | `container-signal-hopper-clock--circuit3--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit3` | `container-signal-hopper-clock--circuit3--settle-poke` | 30 (rest check) |  | agrees; at rest |

### ContainerSignal.ItemCounter

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `container-signal-item-counter--circuit--schedule` | 24 | `ContainerSignal.ItemCounter.state_run`, `ContainerSignal.ItemCounter.counts` | agrees |
| `circuit` | `container-signal-item-counter--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `container-signal-item-counter--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `resting` | `container-signal-item-counter--resting--rest-schedule` | 4 | `ContainerSignal.ItemCounter.rest_run`, `ContainerSignal.ItemCounter.below_threshold` | agrees |
| `resting` | `container-signal-item-counter--resting--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `resting` | `container-signal-item-counter--resting--settle-poke` | 30 (rest check) |  | agrees; at rest |

### ContainerSignal.ItemSorter

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `backed-up` | `container-signal-item-sorter--backed-up--schedule` | 16 | `ContainerSignal.ItemSorter.spill_run`, `ContainerSignal.ItemSorter.overflow_triggers_neighbour` | agrees |
| `backed-up` | `container-signal-item-sorter--backed-up--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `backed-up` | `container-signal-item-sorter--backed-up--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `backed-up-idle` | `container-signal-item-sorter--backed-up-idle--idle-schedule` | 4 | `ContainerSignal.ItemSorter.full_run`, `ContainerSignal.ItemSorter.backed_up_holds` | agrees |
| `backed-up-idle` | `container-signal-item-sorter--backed-up-idle--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `backed-up-idle` | `container-signal-item-sorter--backed-up-idle--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `container-signal-item-sorter--circuit--schedule-rest` | 36 (for ever as 20 ticks) | `ContainerSignal.ForeverItemSorter.locked_for_ever`, `ContainerSignal.ForeverItemSorter.sorts_whenever`, `ContainerSignal.ItemSorter.back_at_rest` and 3 more | agrees |
| `circuit` | `container-signal-item-sorter--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `container-signal-item-sorter--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit-other` | `container-signal-item-sorter--circuit-other--schedule-other` | 12 | `ContainerSignal.ItemSorter.other_run`, `ContainerSignal.ItemSorter.other_item_passes` | agrees |
| `circuit-other` | `container-signal-item-sorter--circuit-other--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit-other` | `container-signal-item-sorter--circuit-other--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit2` | `container-signal-item-sorter--circuit2--schedule2-rest` | 44 (for ever as 20 ticks) | `ContainerSignal.ForeverItemSorter.two_locked_for_ever`, `ContainerSignal.ForeverItemSorter.sorts_two_whenever`, `ContainerSignal.ItemSorter.second_run` and 1 more | agrees |
| `circuit2` | `container-signal-item-sorter--circuit2--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit2` | `container-signal-item-sorter--circuit2--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `idle-sorter` | `container-signal-item-sorter--idle-sorter--idle-schedule-rest` | 24 (for ever as 20 ticks) | `ContainerSignal.ForeverItemSorter.idle_for_ever`, `ContainerSignal.ItemSorter.idle_run`, `ContainerSignal.ItemSorter.rest_holds` | agrees |
| `idle-sorter` | `container-signal-item-sorter--idle-sorter--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `idle-sorter` | `container-signal-item-sorter--idle-sorter--settle-poke` | 30 (rest check) |  | agrees; at rest |

### ContainerSignal.ItemSorter41

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `container-signal-item-sorter41--circuit--schedule` | 16 | `ContainerSignal.ItemSorter41.back_at_rest`, `ContainerSignal.ItemSorter41.state_run`, `ContainerSignal.ItemSorter41.neighbour_not_triggered` and 1 more | agrees |
| `circuit` | `container-signal-item-sorter41--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `container-signal-item-sorter41--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `idle-sorter` | `container-signal-item-sorter41--idle-sorter--idle-schedule` | 4 | `ContainerSignal.ItemSorter41.idle_run`, `ContainerSignal.ItemSorter41.rest_holds` | agrees |
| `idle-sorter` | `container-signal-item-sorter41--idle-sorter--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `idle-sorter` | `container-signal-item-sorter41--idle-sorter--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Dropper.Crafter

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `dropper-crafter--circuit--schedule` | 36 | `Dropper.Crafter.final`, `Dropper.Crafter.state_run`, `Dropper.Crafter.empty_grid` and 5 more | agrees |
| `circuit` | `dropper-crafter--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `dropper-crafter--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Dropper.CrafterDisabledSlots

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `dropper-crafter-disabled-slots--circuit--schedule` | 20 | `Dropper.CrafterDisabledSlots.nothing_to_craft`, `Dropper.CrafterDisabledSlots.state_run`, `Dropper.CrafterDisabledSlots.crafts` | agrees |
| `circuit` | `dropper-crafter-disabled-slots--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `dropper-crafter-disabled-slots--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Dropper.DispenserTrigger

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `dropper-dispenser-trigger--circuit--schedule-rest` | 28 (for ever as 20 ticks) | `Dropper.DispenserTrigger.falling_edge`, `Dropper.DispenserTrigger.state_run`, `Dropper.DispenserTrigger.rising_edge` | agrees |
| `circuit` | `dropper-dispenser-trigger--circuit--schedule-take-4-rest` | 24 (for ever as 20 ticks) | `Dropper.DispenserTrigger.stays_triggered` | agrees |
| `circuit` | `dropper-dispenser-trigger--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `dropper-dispenser-trigger--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Dropper.Elevator

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `dropper-elevator--circuit--schedule-rest` | 92 (for ever as 20 ticks) | `Dropper.Elevator.final`, `Dropper.Elevator.state_run`, `Dropper.Elevator.third_pulse` and 5 more | agrees |
| `circuit` | `dropper-elevator--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `dropper-elevator--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Dropper.FullTarget

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `dropper-full-target--circuit--schedule-rest` | 36 (for ever as 20 ticks) | `Dropper.FullTarget.final`, `Dropper.FullTarget.state_run`, `Dropper.FullTarget.nothing_moves` and 2 more | agrees |
| `circuit` | `dropper-full-target--circuit--schedule-take-12-rest` | 32 (for ever as 20 ticks) | `Dropper.FullTarget.nothing_moves` | agrees |
| `circuit` | `dropper-full-target--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `dropper-full-target--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Dropper.HopperLoop

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `dropper-hopper-loop--circuit--schedule` | 24 | `Dropper.HopperLoop.final`, `Dropper.HopperLoop.state_run`, `Dropper.HopperLoop.conservation` and 6 more | agrees |
| `circuit` | `dropper-hopper-loop--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `dropper-hopper-loop--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Dropper.IntoContainer

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `dropper-into-container--circuit--schedule-rest` | 44 (for ever as 20 ticks) | `Dropper.IntoContainer.final`, `Dropper.IntoContainer.state_run`, `Dropper.IntoContainer.conservation` and 5 more | agrees |
| `circuit` | `dropper-into-container--circuit--schedule-take-4-rest` | 24 (for ever as 20 ticks) | `Dropper.IntoContainer.one_item_while_on` | agrees |
| `circuit` | `dropper-into-container--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `dropper-into-container--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Dropper.ObserverClockElevator

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `dropper-observer-clock-elevator--circuit--schedule-rest` | 56 (for ever as 20 ticks) | `Dropper.ObserverClockElevator.stopped`, `Dropper.ObserverClockElevator.state_run`, `Dropper.ObserverClockElevator.lifting` and 2 more | agrees |
| `circuit` | `dropper-observer-clock-elevator--circuit--settle-idle` | 30 (rest check) |  | agrees; reacts to the poke |
| `circuit` | `dropper-observer-clock-elevator--circuit--settle-poke` | 30 (rest check) |  | agrees; reacts to the poke |

### Dropper.QuasiConnectivity

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `dropper-quasi-connectivity--circuit--schedule-rest` | 38 (for ever as 20 ticks) | `Dropper.QuasiConnectivity.update_clears`, `Dropper.QuasiConnectivity.state_run`, `Dropper.QuasiConnectivity.stays_triggered` and 2 more | agrees |
| `circuit` | `dropper-quasi-connectivity--circuit--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `Dropper.QuasiConnectivity.powered_not_triggered` | agrees |
| `circuit` | `dropper-quasi-connectivity--circuit--schedule-take-13-rest` | 33 (for ever as 20 ticks) | `Dropper.QuasiConnectivity.stays_triggered` | agrees |
| `circuit` | `dropper-quasi-connectivity--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `dropper-quasi-connectivity--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Dropper.Randomizer

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `dropper-randomizer--circuit--schedule` | 96 | `Dropper.Randomizer.picks`, `Dropper.Randomizer.state_run`, `Dropper.Randomizer.output_trace` | agrees |
| `circuit` | `dropper-randomizer--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `dropper-randomizer--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Dropper.SeveralSlots

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `dropper-several-slots--circuit--schedule-rest` | 56 (for ever as 20 ticks) | `Dropper.SeveralSlots.final`, `Dropper.SeveralSlots.state_run`, `Dropper.SeveralSlots.arrivals` and 2 more | agrees |
| `circuit` | `dropper-several-slots--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `dropper-several-slots--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Dropper.TorchTowerElevator

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `dropper-torch-tower-elevator--circuit--schedule-rest` | 140 (for ever as 20 ticks) | `Dropper.TorchTowerElevator.final`, `Dropper.TorchTowerElevator.state_run`, `Dropper.TorchTowerElevator.fourth_pulse` and 6 more | agrees |
| `circuit` | `dropper-torch-tower-elevator--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `dropper-torch-tower-elevator--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Hopper.Bounce

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `hopper-bounce--circuit--schedule-take-15-cycle14` | 43 (cycle of period 14) | `Hopper.Bounce.not_cycle_without_stamps`, `Hopper.ForeverBounce.blocks_for_ever`, `Hopper.ForeverBounce.counts_for_ever` and 8 more | agrees |
| `circuit` | `hopper-bounce--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `hopper-bounce--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Hopper.BrewingStandSlots

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `hopper-brewing-stand-slots--circuit--schedule` | 10 | `Hopper.BrewingStandSlots.fuelled`, `Hopper.BrewingStandSlots.state_run`, `Hopper.BrewingStandSlots.routing` | agrees |
| `circuit` | `hopper-brewing-stand-slots--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `hopper-brewing-stand-slots--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Hopper.Chain

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `hopper-chain--circuit--schedule` | 34 | `Hopper.Chain.eight_between_items`, `Hopper.Chain.state_run`, `Hopper.Chain.order_independent` and 1 more | agrees |
| `circuit` | `hopper-chain--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `hopper-chain--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit-rev` | `hopper-chain--circuit-rev--schedule` | 34 | `Hopper.Chain.order_independent`, `Hopper.Chain.rev_run` | agrees |
| `circuit-rev` | `hopper-chain--circuit-rev--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit-rev` | `hopper-chain--circuit-rev--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Hopper.ChestPipe

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `hopper-chest-pipe--circuit--schedule-rest` | 64 (for ever as 20 ticks) | `Hopper.ChestPipe.finished_for_ever`, `Hopper.ChestPipe.state_run`, `Hopper.ChestPipe.conserved` and 4 more | agrees |
| `circuit` | `hopper-chest-pipe--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `hopper-chest-pipe--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Hopper.Composter

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `hopper-composter--circuit--schedule` | 72 | `Hopper.Composter.starts_again`, `Hopper.Composter.state_run`, `Hopper.Composter.bone_meal` and 1 more | agrees |
| `circuit` | `hopper-composter--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `hopper-composter--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Hopper.DoubleChest

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `under-left` | `hopper-double-chest--under-left--schedule` | 12 | `Hopper.DoubleChest.left_run`, `Hopper.DoubleChest.under_left` | agrees |
| `under-left` | `hopper-double-chest--under-left--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `under-left` | `hopper-double-chest--under-left--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `under-right` | `hopper-double-chest--under-right--schedule` | 12 | `Hopper.DoubleChest.right_run`, `Hopper.DoubleChest.under_right` | agrees |
| `under-right` | `hopper-double-chest--under-right--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `under-right` | `hopper-double-chest--under-right--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Hopper.DustLock

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `hopper-dust-lock--circuit--schedule-take-40-rest` | 60 (for ever as 20 ticks) | `Hopper.DustLock.locked_for_ever` | agrees |
| `circuit` | `hopper-dust-lock--circuit--schedule` | 72 | `Hopper.DustLock.a_waits_b_runs`, `Hopper.DustLock.state_run`, `Hopper.DustLock.locks_at_once` | agrees |
| `circuit` | `hopper-dust-lock--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `hopper-dust-lock--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Hopper.ForeverRing

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `hopper-forever-ring--circuit--schedule` | 57 | `Hopper.ForeverRing.state_run`, `Hopper.ForeverRing.cycle`, `Hopper.ForeverRing.period` and 5 more | agrees |
| `circuit` | `hopper-forever-ring--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `hopper-forever-ring--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Hopper.FullStack

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `hopper-full-stack--circuit--schedule-rest` | 540 (for ever as 20 ticks) | `Hopper.FullStack.finished_for_ever`, `Hopper.FullStack.state_run`, `Hopper.FullStack.arrival` and 4 more | agrees |
| `circuit` | `hopper-full-stack--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `hopper-full-stack--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Hopper.FurnaceSlots

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `hopper-furnace-slots--circuit--schedule` | 12 | `Hopper.FurnaceSlots.settled`, `Hopper.FurnaceSlots.state_run`, `Hopper.FurnaceSlots.routing` | agrees |
| `circuit` | `hopper-furnace-slots--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `hopper-furnace-slots--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Hopper.Locking

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `hopper-locking--circuit--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `Hopper.Locking.locked_for_ever` | agrees |
| `circuit` | `hopper-locking--circuit--schedule` | 40 | `Hopper.Locking.resumes`, `Hopper.Locking.state_run`, `Hopper.Locking.holds_while_locked` and 3 more | agrees |
| `circuit` | `hopper-locking--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `hopper-locking--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Hopper.PairOrder

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `lower-first` | `hopper-pair-order--lower-first--schedule` | 18 | `Hopper.PairOrder.low_run`, `Hopper.PairOrder.lower_first`, `Hopper.PairOrder.order_matters` | agrees |
| `lower-first` | `hopper-pair-order--lower-first--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `lower-first` | `hopper-pair-order--lower-first--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `upper-first` | `hopper-pair-order--upper-first--schedule` | 18 | `Hopper.PairOrder.order_matters`, `Hopper.PairOrder.up_run`, `Hopper.PairOrder.upper_first` | agrees |
| `upper-first` | `hopper-pair-order--upper-first--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `upper-first` | `hopper-pair-order--upper-first--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Logic.And

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `logic-and--circuit--rest` | 20 (for ever as 20 ticks) | `Logic.And.row_00`, `Logic.And.truth_table` | agrees |
| `circuit` | `logic-and--circuit--reverse` | 20 | `Logic.And.back_run`, `Logic.And.a_off_from_10`, `Logic.And.reverse_agrees` and 3 more | agrees |
| `circuit` | `logic-and--circuit--schedule-take-10-rest` | 30 (for ever as 20 ticks) | `Logic.And.row_11`, `Logic.And.truth_table` | agrees |
| `circuit` | `logic-and--circuit--schedule-take-15-rest` | 35 (for ever as 20 ticks) | `Logic.And.row_01`, `Logic.And.truth_table`, `Logic.And.a_off_from_11` and 5 more | agrees |
| `circuit` | `logic-and--circuit--schedule-take-5-rest` | 25 (for ever as 20 ticks) | `Logic.And.truth_table`, `Logic.And.row_10` | agrees |
| `circuit` | `logic-and--circuit--schedule` | 20 | `Logic.And.back_to_start`, `Logic.And.state_run`, `Logic.And.b_off_from_01` | agrees |
| `circuit` | `logic-and--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `logic-and--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Logic.And3

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `logic-and3--circuit--others` | 80 | `Logic.And3.rest_run`, `Logic.And3.a_off_from_100`, `Logic.And3.others_agrees` and 15 more | agrees |
| `circuit` | `logic-and3--circuit--rest` | 20 (for ever as 20 ticks) | `Logic.And3.row_000`, `Logic.And3.truth_table` | agrees |
| `circuit` | `logic-and3--circuit--schedule-take-10-rest` | 30 (for ever as 20 ticks) | `Logic.And3.row_110`, `Logic.And3.truth_table` | agrees |
| `circuit` | `logic-and3--circuit--schedule-take-15-rest` | 35 (for ever as 20 ticks) | `Logic.And3.truth_table`, `Logic.And3.row_010` | agrees |
| `circuit` | `logic-and3--circuit--schedule-take-20-rest` | 40 (for ever as 20 ticks) | `Logic.And3.truth_table`, `Logic.And3.row_011` | agrees |
| `circuit` | `logic-and3--circuit--schedule-take-25-rest` | 45 (for ever as 20 ticks) | `Logic.And3.row_111`, `Logic.And3.truth_table` | agrees |
| `circuit` | `logic-and3--circuit--schedule-take-30-rest` | 50 (for ever as 20 ticks) | `Logic.And3.row_101`, `Logic.And3.truth_table` | agrees |
| `circuit` | `logic-and3--circuit--schedule-take-35-rest` | 55 (for ever as 20 ticks) | `Logic.And3.truth_table`, `Logic.And3.row_001`, `Logic.And3.a_off_from_101` and 13 more | agrees |
| `circuit` | `logic-and3--circuit--schedule-take-5-rest` | 25 (for ever as 20 ticks) | `Logic.And3.row_100`, `Logic.And3.truth_table` | agrees |
| `circuit` | `logic-and3--circuit--schedule` | 40 | `Logic.And3.back_to_start`, `Logic.And3.state_run`, `Logic.And3.c_off_from_001` | agrees |
| `circuit` | `logic-and3--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `logic-and3--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Logic.Implies

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `logic-implies--circuit--rest` | 20 (for ever as 20 ticks) | `Logic.Implies.row_00`, `Logic.Implies.truth_table` | agrees |
| `circuit` | `logic-implies--circuit--reverse` | 12 | `Logic.Implies.back_run`, `Logic.Implies.a_off_from_10`, `Logic.Implies.reverse_agrees` and 3 more | agrees |
| `circuit` | `logic-implies--circuit--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `Logic.Implies.row_10`, `Logic.Implies.truth_table` | agrees |
| `circuit` | `logic-implies--circuit--schedule-take-6-rest` | 26 (for ever as 20 ticks) | `Logic.Implies.truth_table`, `Logic.Implies.row_11` | agrees |
| `circuit` | `logic-implies--circuit--schedule-take-9-rest` | 29 (for ever as 20 ticks) | `Logic.Implies.truth_table`, `Logic.Implies.row_01`, `Logic.Implies.a_off_from_11` and 5 more | agrees |
| `circuit` | `logic-implies--circuit--schedule` | 12 | `Logic.Implies.back_to_start`, `Logic.Implies.state_run`, `Logic.Implies.b_off_from_01` | agrees |
| `circuit` | `logic-implies--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `logic-implies--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Logic.Majority3

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `logic-majority3--circuit--majority3-others-schedule` | 96 | `Logic.Majority3Others.back_to_start`, `Logic.Majority3Others.others`, `Logic.Majority3Others.state_run` and 2 more | agrees |
| `circuit` | `logic-majority3--circuit--rest` | 20 (for ever as 20 ticks) | `Logic.Majority3.row_000`, `Logic.Majority3.truth_table` | agrees |
| `circuit` | `logic-majority3--circuit--schedule-take-12-rest` | 32 (for ever as 20 ticks) | `Logic.Majority3.row_110`, `Logic.Majority3.truth_table` | agrees |
| `circuit` | `logic-majority3--circuit--schedule-take-18-rest` | 38 (for ever as 20 ticks) | `Logic.Majority3.row_010`, `Logic.Majority3.truth_table` | agrees |
| `circuit` | `logic-majority3--circuit--schedule-take-24-rest` | 44 (for ever as 20 ticks) | `Logic.Majority3.row_011`, `Logic.Majority3.truth_table` | agrees |
| `circuit` | `logic-majority3--circuit--schedule-take-30-rest` | 50 (for ever as 20 ticks) | `Logic.Majority3.truth_table`, `Logic.Majority3.row_111` | agrees |
| `circuit` | `logic-majority3--circuit--schedule-take-36-rest` | 56 (for ever as 20 ticks) | `Logic.Majority3.truth_table`, `Logic.Majority3.row_101` | agrees |
| `circuit` | `logic-majority3--circuit--schedule-take-42-rest` | 62 (for ever as 20 ticks) | `Logic.Majority3.truth_table`, `Logic.Majority3.row_001`, `Logic.Majority3.row_101` and 6 more | agrees |
| `circuit` | `logic-majority3--circuit--schedule-take-6-rest` | 26 (for ever as 20 ticks) | `Logic.Majority3.truth_table`, `Logic.Majority3.row_100` | agrees |
| `circuit` | `logic-majority3--circuit--schedule` | 48 | `Logic.Majority3.back_to_start`, `Logic.Majority3.state_run`, `Logic.Majority3.trace` | agrees |
| `circuit` | `logic-majority3--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `logic-majority3--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Logic.Mux

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `logic-mux--circuit--others` | 80 | `Logic.Mux.rest_run`, `Logic.Mux.a_off_from_100`, `Logic.Mux.others_agrees` and 15 more | agrees |
| `circuit` | `logic-mux--circuit--rest` | 20 (for ever as 20 ticks) | `Logic.Mux.row_000`, `Logic.Mux.truth_table` | agrees |
| `circuit` | `logic-mux--circuit--schedule-take-10-rest` | 30 (for ever as 20 ticks) | `Logic.Mux.row_110`, `Logic.Mux.truth_table` | agrees |
| `circuit` | `logic-mux--circuit--schedule-take-15-rest` | 35 (for ever as 20 ticks) | `Logic.Mux.row_010`, `Logic.Mux.truth_table` | agrees |
| `circuit` | `logic-mux--circuit--schedule-take-20-rest` | 40 (for ever as 20 ticks) | `Logic.Mux.truth_table`, `Logic.Mux.row_011` | agrees |
| `circuit` | `logic-mux--circuit--schedule-take-25-rest` | 45 (for ever as 20 ticks) | `Logic.Mux.truth_table`, `Logic.Mux.row_111` | agrees |
| `circuit` | `logic-mux--circuit--schedule-take-30-rest` | 50 (for ever as 20 ticks) | `Logic.Mux.row_101`, `Logic.Mux.truth_table` | agrees |
| `circuit` | `logic-mux--circuit--schedule-take-35-rest` | 55 (for ever as 20 ticks) | `Logic.Mux.truth_table`, `Logic.Mux.row_001`, `Logic.Mux.a_off_from_101` and 13 more | agrees |
| `circuit` | `logic-mux--circuit--schedule-take-5-rest` | 25 (for ever as 20 ticks) | `Logic.Mux.truth_table`, `Logic.Mux.row_100` | agrees |
| `circuit` | `logic-mux--circuit--schedule` | 40 | `Logic.Mux.back_to_start`, `Logic.Mux.state_run`, `Logic.Mux.s_off_from_001` | agrees |
| `circuit` | `logic-mux--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `logic-mux--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Logic.Nand

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `logic-nand--circuit--rest` | 20 (for ever as 20 ticks) | `Logic.Nand.row_00`, `Logic.Nand.truth_table` | agrees |
| `circuit` | `logic-nand--circuit--reverse` | 12 | `Logic.Nand.back_run`, `Logic.Nand.a_off_from_10`, `Logic.Nand.reverse_agrees` and 3 more | agrees |
| `circuit` | `logic-nand--circuit--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `Logic.Nand.truth_table`, `Logic.Nand.row_10` | agrees |
| `circuit` | `logic-nand--circuit--schedule-take-6-rest` | 26 (for ever as 20 ticks) | `Logic.Nand.truth_table`, `Logic.Nand.row_11` | agrees |
| `circuit` | `logic-nand--circuit--schedule-take-9-rest` | 29 (for ever as 20 ticks) | `Logic.Nand.row_01`, `Logic.Nand.truth_table`, `Logic.Nand.a_off_from_11` and 5 more | agrees |
| `circuit` | `logic-nand--circuit--schedule` | 12 | `Logic.Nand.back_to_start`, `Logic.Nand.state_run`, `Logic.Nand.b_off_from_01` | agrees |
| `circuit` | `logic-nand--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `logic-nand--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Logic.Nor

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `logic-nor--circuit--rest` | 20 (for ever as 20 ticks) | `Logic.Nor.row_00`, `Logic.Nor.truth_table` | agrees |
| `circuit` | `logic-nor--circuit--reverse-take-6-rest` | 26 (for ever as 20 ticks) | `Logic.Nor.truth_table`, `Logic.Nor.a_on_from_01`, `Logic.Nor.reverse_agrees` and 1 more | agrees |
| `circuit` | `logic-nor--circuit--reverse` | 12 | `Logic.Nor.back_run`, `Logic.Nor.a_off_from_10`, `Logic.Nor.reverse_agrees` and 1 more | agrees |
| `circuit` | `logic-nor--circuit--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `Logic.Nor.row_10`, `Logic.Nor.truth_table` | agrees |
| `circuit` | `logic-nor--circuit--schedule-take-6-rest` | 26 (for ever as 20 ticks) | `Logic.Nor.row_11` | agrees |
| `circuit` | `logic-nor--circuit--schedule-take-9-rest` | 29 (for ever as 20 ticks) | `Logic.Nor.truth_table`, `Logic.Nor.row_01`, `Logic.Nor.a_off_from_11` and 5 more | agrees |
| `circuit` | `logic-nor--circuit--schedule` | 12 | `Logic.Nor.back_to_start`, `Logic.Nor.state_run`, `Logic.Nor.b_off_from_01` | agrees |
| `circuit` | `logic-nor--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `logic-nor--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Logic.NotSide

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `logic-not-side--circuit--rest` | 20 (for ever as 20 ticks) | `Logic.NotSide.row_0`, `Logic.NotSide.truth_table` | agrees |
| `circuit` | `logic-not-side--circuit--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `Logic.NotSide.truth_table`, `Logic.NotSide.row_1`, `Logic.NotSide.a_on_from_0` | agrees |
| `circuit` | `logic-not-side--circuit--schedule` | 6 | `Logic.NotSide.back_to_start`, `Logic.NotSide.state_run`, `Logic.NotSide.a_off_from_1` | agrees |
| `circuit` | `logic-not-side--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `logic-not-side--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Logic.NotTop

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `logic-not-top--circuit--rest` | 20 (for ever as 20 ticks) | `Logic.NotTop.row_0`, `Logic.NotTop.truth_table` | agrees |
| `circuit` | `logic-not-top--circuit--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `Logic.NotTop.row_1`, `Logic.NotTop.truth_table`, `Logic.NotTop.a_on_from_0` | agrees |
| `circuit` | `logic-not-top--circuit--schedule` | 6 | `Logic.NotTop.back_to_start`, `Logic.NotTop.state_run`, `Logic.NotTop.a_off_from_1` | agrees |
| `circuit` | `logic-not-top--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `logic-not-top--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Logic.Or

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `logic-or--circuit--rest` | 20 (for ever as 20 ticks) | `Logic.Or.row_00`, `Logic.Or.truth_table` | agrees |
| `circuit` | `logic-or--circuit--reverse-take-2-rest` | 22 (for ever as 20 ticks) | `Logic.Or.truth_table`, `Logic.Or.a_on_from_01`, `Logic.Or.reverse_agrees` and 1 more | agrees |
| `circuit` | `logic-or--circuit--reverse` | 4 | `Logic.Or.back_run`, `Logic.Or.a_off_from_10`, `Logic.Or.reverse_agrees` and 1 more | agrees |
| `circuit` | `logic-or--circuit--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `Logic.Or.row_10`, `Logic.Or.truth_table` | agrees |
| `circuit` | `logic-or--circuit--schedule-take-2-rest` | 22 (for ever as 20 ticks) | `Logic.Or.row_11` | agrees |
| `circuit` | `logic-or--circuit--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `Logic.Or.row_01`, `Logic.Or.truth_table`, `Logic.Or.a_off_from_11` and 5 more | agrees |
| `circuit` | `logic-or--circuit--schedule` | 4 | `Logic.Or.back_to_start`, `Logic.Or.state_run`, `Logic.Or.b_off_from_01` | agrees |
| `circuit` | `logic-or--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `logic-or--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Logic.Or3

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `logic-or3--circuit--others-take-4-rest` | 24 (for ever as 20 ticks) | `Logic.Or3.truth_table` | agrees |
| `circuit` | `logic-or3--circuit--others-take-6-rest` | 26 (for ever as 20 ticks) | `Logic.Or3.truth_table`, `Logic.Or3.a_on_from_001`, `Logic.Or3.others_agrees` and 5 more | agrees |
| `circuit` | `logic-or3--circuit--others` | 16 | `Logic.Or3.rest_run`, `Logic.Or3.a_off_from_100`, `Logic.Or3.others_agrees` and 9 more | agrees |
| `circuit` | `logic-or3--circuit--rest` | 20 (for ever as 20 ticks) | `Logic.Or3.row_000`, `Logic.Or3.truth_table` | agrees |
| `circuit` | `logic-or3--circuit--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `Logic.Or3.row_100`, `Logic.Or3.truth_table` | agrees |
| `circuit` | `logic-or3--circuit--schedule-take-2-rest` | 22 (for ever as 20 ticks) | `Logic.Or3.truth_table`, `Logic.Or3.row_110` | agrees |
| `circuit` | `logic-or3--circuit--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `Logic.Or3.row_010`, `Logic.Or3.truth_table` | agrees |
| `circuit` | `logic-or3--circuit--schedule-take-4-rest` | 24 (for ever as 20 ticks) | `Logic.Or3.row_011` | agrees |
| `circuit` | `logic-or3--circuit--schedule-take-5-rest` | 25 (for ever as 20 ticks) | `Logic.Or3.row_111`, `Logic.Or3.truth_table` | agrees |
| `circuit` | `logic-or3--circuit--schedule-take-6-rest` | 26 (for ever as 20 ticks) | `Logic.Or3.row_101` | agrees |
| `circuit` | `logic-or3--circuit--schedule-take-7-rest` | 27 (for ever as 20 ticks) | `Logic.Or3.truth_table`, `Logic.Or3.row_001`, `Logic.Or3.a_off_from_101` and 13 more | agrees |
| `circuit` | `logic-or3--circuit--schedule` | 8 | `Logic.Or3.back_to_start`, `Logic.Or3.state_run`, `Logic.Or3.c_off_from_001` | agrees |
| `circuit` | `logic-or3--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `logic-or3--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Logic.PistonAnd

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `logic-piston-and--circuit--rest` | 20 (for ever as 20 ticks) | `Logic.PistonAnd.row_00`, `Logic.PistonAnd.truth_table` | agrees |
| `circuit` | `logic-piston-and--circuit--reverse-take-16-rest` | 36 (for ever as 20 ticks) | `Logic.PistonAnd.truth_table`, `Logic.PistonAnd.reverse_agrees` | agrees |
| `circuit` | `logic-piston-and--circuit--reverse` | 32 | `Logic.PistonAnd.back_run`, `Logic.PistonAnd.reverse_round`, `Logic.PistonAnd.reverse_agrees` | agrees |
| `circuit` | `logic-piston-and--circuit--schedule-take-16-rest` | 36 (for ever as 20 ticks) | `Logic.PistonAnd.row_11` | agrees |
| `circuit` | `logic-piston-and--circuit--schedule-take-24-rest` | 44 (for ever as 20 ticks) | `Logic.PistonAnd.truth_table`, `Logic.PistonAnd.row_01`, `Logic.PistonAnd.reverse_agrees` and 3 more | agrees |
| `circuit` | `logic-piston-and--circuit--schedule-take-8-rest` | 28 (for ever as 20 ticks) | `Logic.PistonAnd.truth_table`, `Logic.PistonAnd.row_10` | agrees |
| `circuit` | `logic-piston-and--circuit--schedule` | 32 | `Logic.PistonAnd.back_to_start`, `Logic.PistonAnd.round`, `Logic.PistonAnd.state_run` | agrees |
| `circuit` | `logic-piston-and--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `logic-piston-and--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Logic.PistonXor

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `logic-piston-xor--circuit--rest` | 20 (for ever as 20 ticks) | `Logic.PistonXor.row_00`, `Logic.PistonXor.truth_table` | agrees |
| `circuit` | `logic-piston-xor--circuit--schedule-take-14-rest` | 34 (for ever as 20 ticks) | `Logic.PistonXor.row_10`, `Logic.PistonXor.truth_table` | agrees |
| `circuit` | `logic-piston-xor--circuit--schedule-take-28-rest` | 48 (for ever as 20 ticks) | `Logic.PistonXor.row_11`, `Logic.PistonXor.truth_table` | agrees |
| `circuit` | `logic-piston-xor--circuit--schedule-take-42-rest` | 62 (for ever as 20 ticks) | `Logic.PistonXor.row_01`, `Logic.PistonXor.truth_table` | agrees |
| `circuit` | `logic-piston-xor--circuit--schedule` | 112 | `Logic.PistonXor.back_to_start`, `Logic.PistonXor.round`, `Logic.PistonXor.state_run` and 4 more | agrees |
| `circuit` | `logic-piston-xor--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `logic-piston-xor--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `logic-piston-xor--circuit--together` | 28 | `Logic.PistonXor.both_at_once`, `Logic.PistonXor.both_run` | agrees |

### Logic.SimultaneousAnd

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `logic-simultaneous-and--circuit--schedule-ba` | 48 | `Logic.SimultaneousAnd.order_irrelevant`, `Logic.SimultaneousAnd.other_run` | agrees |
| `circuit` | `logic-simultaneous-and--circuit--schedule` | 48 | `Logic.SimultaneousAnd.order_irrelevant`, `Logic.SimultaneousAnd.state_run`, `Logic.SimultaneousAnd.trace` and 1 more | agrees |

### Logic.SimultaneousXor

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `logic-simultaneous-xor--circuit--schedule` | 60 | `Logic.SimultaneousXor.state_run`, `Logic.SimultaneousXor.trace`, `Logic.SimultaneousXor.settles` | agrees |
| `circuit` | `logic-simultaneous-xor--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `logic-simultaneous-xor--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Logic.Xnor

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `logic-xnor--circuit--rest` | 20 (for ever as 20 ticks) | `Logic.Xnor.row_00`, `Logic.Xnor.truth_table` | agrees |
| `circuit` | `logic-xnor--circuit--reverse` | 20 | `Logic.Xnor.back_run`, `Logic.Xnor.a_off_from_10`, `Logic.Xnor.reverse_agrees` and 3 more | agrees |
| `circuit` | `logic-xnor--circuit--schedule-take-10-rest` | 30 (for ever as 20 ticks) | `Logic.Xnor.row_11`, `Logic.Xnor.truth_table` | agrees |
| `circuit` | `logic-xnor--circuit--schedule-take-15-rest` | 35 (for ever as 20 ticks) | `Logic.Xnor.row_01`, `Logic.Xnor.truth_table`, `Logic.Xnor.a_off_from_11` and 5 more | agrees |
| `circuit` | `logic-xnor--circuit--schedule-take-5-rest` | 25 (for ever as 20 ticks) | `Logic.Xnor.truth_table`, `Logic.Xnor.row_10` | agrees |
| `circuit` | `logic-xnor--circuit--schedule` | 20 | `Logic.Xnor.back_to_start`, `Logic.Xnor.state_run`, `Logic.Xnor.b_off_from_01` | agrees |
| `circuit` | `logic-xnor--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `logic-xnor--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Logic.XnorInverter

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `logic-xnor-inverter--circuit--rest` | 20 (for ever as 20 ticks) | `Logic.XnorInverter.row_00`, `Logic.XnorInverter.truth_table` | agrees |
| `circuit` | `logic-xnor-inverter--circuit--schedule-take-12-rest` | 32 (for ever as 20 ticks) | `Logic.XnorInverter.row_10`, `Logic.XnorInverter.truth_table` | agrees |
| `circuit` | `logic-xnor-inverter--circuit--schedule-take-24-rest` | 44 (for ever as 20 ticks) | `Logic.XnorInverter.truth_table`, `Logic.XnorInverter.row_11` | agrees |
| `circuit` | `logic-xnor-inverter--circuit--schedule-take-36-rest` | 56 (for ever as 20 ticks) | `Logic.XnorInverter.row_01`, `Logic.XnorInverter.truth_table`, `Logic.XnorInverter.row_11` and 2 more | agrees |
| `circuit` | `logic-xnor-inverter--circuit--schedule` | 48 | `Logic.XnorInverter.back_to_start`, `Logic.XnorInverter.round`, `Logic.XnorInverter.state_run` | agrees |
| `circuit` | `logic-xnor-inverter--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `logic-xnor-inverter--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Logic.Xor

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `logic-xor--circuit--rest` | 20 (for ever as 20 ticks) | `Logic.Xor.row_00`, `Logic.Xor.truth_table` | agrees |
| `circuit` | `logic-xor--circuit--reverse` | 28 | `Logic.Xor.back_run`, `Logic.Xor.a_off_from_10`, `Logic.Xor.reverse_agrees` and 3 more | agrees |
| `circuit` | `logic-xor--circuit--schedule-take-14-rest` | 34 (for ever as 20 ticks) | `Logic.Xor.row_11`, `Logic.Xor.truth_table` | agrees |
| `circuit` | `logic-xor--circuit--schedule-take-21-rest` | 41 (for ever as 20 ticks) | `Logic.Xor.truth_table`, `Logic.Xor.row_01`, `Logic.Xor.a_off_from_11` and 5 more | agrees |
| `circuit` | `logic-xor--circuit--schedule-take-7-rest` | 27 (for ever as 20 ticks) | `Logic.Xor.truth_table`, `Logic.Xor.row_10` | agrees |
| `circuit` | `logic-xor--circuit--schedule` | 28 | `Logic.Xor.back_to_start`, `Logic.Xor.state_run`, `Logic.Xor.b_off_from_01` | agrees |

### Logic.XorComparator

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `logic-xor-comparator--circuit--rest` | 20 (for ever as 20 ticks) | `Logic.XorComparator.row_00`, `Logic.XorComparator.truth_table` | agrees |
| `circuit` | `logic-xor-comparator--circuit--reverse-take-6-rest` | 26 (for ever as 20 ticks) | `Logic.XorComparator.truth_table`, `Logic.XorComparator.a_on_from_01`, `Logic.XorComparator.reverse_agrees` and 1 more | agrees |
| `circuit` | `logic-xor-comparator--circuit--reverse` | 12 | `Logic.XorComparator.back_run`, `Logic.XorComparator.a_off_from_10`, `Logic.XorComparator.reverse_agrees` and 1 more | agrees |
| `circuit` | `logic-xor-comparator--circuit--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `Logic.XorComparator.row_10`, `Logic.XorComparator.truth_table` | agrees |
| `circuit` | `logic-xor-comparator--circuit--schedule-take-6-rest` | 26 (for ever as 20 ticks) | `Logic.XorComparator.row_11` | agrees |
| `circuit` | `logic-xor-comparator--circuit--schedule-take-9-rest` | 29 (for ever as 20 ticks) | `Logic.XorComparator.row_01`, `Logic.XorComparator.truth_table`, `Logic.XorComparator.a_off_from_11` and 5 more | agrees |
| `circuit` | `logic-xor-comparator--circuit--schedule` | 12 | `Logic.XorComparator.back_to_start`, `Logic.XorComparator.state_run`, `Logic.XorComparator.b_off_from_01` | agrees |
| `circuit` | `logic-xor-comparator--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `logic-xor-comparator--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Memory.AnalogMemory

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `cell-0` | `memory-analog-memory--cell-0--reset-schedule` | 8 | `Memory.AnalogMemory.reset_clears`, `Memory.AnalogMemory.clears_0`, `Memory.AnalogMemory.reset0_run` | agrees |
| `cell-0` | `memory-analog-memory--cell-0--rest` | 20 (for ever as 20 ticks) | `Memory.AnalogMemory.holds_for_ever` | agrees |
| `cell-0` | `memory-analog-memory--cell-0--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `cell-0` | `memory-analog-memory--cell-0--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `cell-1` | `memory-analog-memory--cell-1--reset-schedule` | 8 | `Memory.AnalogMemory.reset_clears`, `Memory.AnalogMemory.clears_1`, `Memory.AnalogMemory.reset1_run` | agrees |
| `cell-1` | `memory-analog-memory--cell-1--rest` | 20 (for ever as 20 ticks) | `Memory.AnalogMemory.holds_for_ever` | agrees |
| `cell-1` | `memory-analog-memory--cell-1--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `cell-1` | `memory-analog-memory--cell-1--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `cell-10` | `memory-analog-memory--cell-10--reset-schedule` | 8 | `Memory.AnalogMemory.reset_clears`, `Memory.AnalogMemory.clears_10`, `Memory.AnalogMemory.reset10_run` | agrees |
| `cell-10` | `memory-analog-memory--cell-10--rest` | 20 (for ever as 20 ticks) | `Memory.AnalogMemory.holds_for_ever` | agrees |
| `cell-10` | `memory-analog-memory--cell-10--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `cell-10` | `memory-analog-memory--cell-10--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `cell-11` | `memory-analog-memory--cell-11--reset-schedule` | 8 | `Memory.AnalogMemory.reset_clears`, `Memory.AnalogMemory.clears_11`, `Memory.AnalogMemory.reset11_run` | agrees |
| `cell-11` | `memory-analog-memory--cell-11--rest` | 20 (for ever as 20 ticks) | `Memory.AnalogMemory.holds_for_ever` | agrees |
| `cell-11` | `memory-analog-memory--cell-11--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `cell-11` | `memory-analog-memory--cell-11--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `cell-12` | `memory-analog-memory--cell-12--reset-schedule` | 8 | `Memory.AnalogMemory.reset_clears`, `Memory.AnalogMemory.clears_12`, `Memory.AnalogMemory.reset12_run` | agrees |
| `cell-12` | `memory-analog-memory--cell-12--rest` | 20 (for ever as 20 ticks) | `Memory.AnalogMemory.holds_for_ever` | agrees |
| `cell-12` | `memory-analog-memory--cell-12--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `cell-12` | `memory-analog-memory--cell-12--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `cell-13` | `memory-analog-memory--cell-13--reset-schedule` | 8 | `Memory.AnalogMemory.reset_clears`, `Memory.AnalogMemory.clears_13`, `Memory.AnalogMemory.reset13_run` | agrees |
| `cell-13` | `memory-analog-memory--cell-13--rest` | 20 (for ever as 20 ticks) | `Memory.AnalogMemory.holds_for_ever` | agrees |
| `cell-13` | `memory-analog-memory--cell-13--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `cell-13` | `memory-analog-memory--cell-13--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `cell-14` | `memory-analog-memory--cell-14--reset-schedule` | 8 | `Memory.AnalogMemory.reset_clears`, `Memory.AnalogMemory.clears_14`, `Memory.AnalogMemory.reset14_run` | agrees |
| `cell-14` | `memory-analog-memory--cell-14--rest` | 20 (for ever as 20 ticks) | `Memory.AnalogMemory.holds_for_ever` | agrees |
| `cell-14` | `memory-analog-memory--cell-14--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `cell-14` | `memory-analog-memory--cell-14--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `cell-15` | `memory-analog-memory--cell-15--reset-schedule` | 8 | `Memory.AnalogMemory.reset_clears`, `Memory.AnalogMemory.clears_15`, `Memory.AnalogMemory.reset15_run` and 1 more | agrees |
| `cell-15` | `memory-analog-memory--cell-15--rest` | 20 (for ever as 20 ticks) | `Memory.AnalogMemory.holds_for_ever` | agrees |
| `cell-15` | `memory-analog-memory--cell-15--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `cell-15` | `memory-analog-memory--cell-15--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `cell-2` | `memory-analog-memory--cell-2--reset-schedule` | 8 | `Memory.AnalogMemory.reset_clears`, `Memory.AnalogMemory.clears_2`, `Memory.AnalogMemory.reset2_run` | agrees |
| `cell-2` | `memory-analog-memory--cell-2--rest` | 20 (for ever as 20 ticks) | `Memory.AnalogMemory.holds_for_ever` | agrees |
| `cell-2` | `memory-analog-memory--cell-2--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `cell-2` | `memory-analog-memory--cell-2--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `cell-3` | `memory-analog-memory--cell-3--reset-schedule` | 8 | `Memory.AnalogMemory.reset_clears`, `Memory.AnalogMemory.clears_3`, `Memory.AnalogMemory.reset3_run` | agrees |
| `cell-3` | `memory-analog-memory--cell-3--rest` | 20 (for ever as 20 ticks) | `Memory.AnalogMemory.holds_for_ever` | agrees |
| `cell-3` | `memory-analog-memory--cell-3--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `cell-3` | `memory-analog-memory--cell-3--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `cell-4` | `memory-analog-memory--cell-4--reset-schedule` | 8 | `Memory.AnalogMemory.reset_clears`, `Memory.AnalogMemory.clears_4`, `Memory.AnalogMemory.reset4_run` | agrees |
| `cell-4` | `memory-analog-memory--cell-4--rest` | 20 (for ever as 20 ticks) | `Memory.AnalogMemory.holds_for_ever` | agrees |
| `cell-4` | `memory-analog-memory--cell-4--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `cell-4` | `memory-analog-memory--cell-4--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `cell-5` | `memory-analog-memory--cell-5--reset-schedule` | 8 | `Memory.AnalogMemory.reset_clears`, `Memory.AnalogMemory.clears_5`, `Memory.AnalogMemory.reset5_run` | agrees |
| `cell-5` | `memory-analog-memory--cell-5--rest` | 20 (for ever as 20 ticks) | `Memory.AnalogMemory.holds_for_ever` | agrees |
| `cell-5` | `memory-analog-memory--cell-5--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `cell-5` | `memory-analog-memory--cell-5--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `cell-6` | `memory-analog-memory--cell-6--reset-schedule` | 8 | `Memory.AnalogMemory.reset_clears`, `Memory.AnalogMemory.clears_6`, `Memory.AnalogMemory.reset6_run` | agrees |
| `cell-6` | `memory-analog-memory--cell-6--rest` | 20 (for ever as 20 ticks) | `Memory.AnalogMemory.holds_for_ever` | agrees |
| `cell-6` | `memory-analog-memory--cell-6--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `cell-6` | `memory-analog-memory--cell-6--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `cell-7` | `memory-analog-memory--cell-7--reset-schedule` | 8 | `Memory.AnalogMemory.reset_clears`, `Memory.AnalogMemory.clears_7`, `Memory.AnalogMemory.reset7_run` | agrees |
| `cell-7` | `memory-analog-memory--cell-7--rest` | 20 (for ever as 20 ticks) | `Memory.AnalogMemory.holds_for_ever` | agrees |
| `cell-7` | `memory-analog-memory--cell-7--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `cell-7` | `memory-analog-memory--cell-7--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `cell-8` | `memory-analog-memory--cell-8--reset-schedule` | 8 | `Memory.AnalogMemory.reset_clears`, `Memory.AnalogMemory.clears_8`, `Memory.AnalogMemory.reset8_run` | agrees |
| `cell-8` | `memory-analog-memory--cell-8--rest` | 20 (for ever as 20 ticks) | `Memory.AnalogMemory.holds_for_ever` | agrees |
| `cell-8` | `memory-analog-memory--cell-8--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `cell-8` | `memory-analog-memory--cell-8--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `cell-9` | `memory-analog-memory--cell-9--reset-schedule` | 8 | `Memory.AnalogMemory.reset_clears`, `Memory.AnalogMemory.clears_9`, `Memory.AnalogMemory.reset9_run` | agrees |
| `cell-9` | `memory-analog-memory--cell-9--rest` | 20 (for ever as 20 ticks) | `Memory.AnalogMemory.holds_for_ever` | agrees |
| `cell-9` | `memory-analog-memory--cell-9--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `cell-9` | `memory-analog-memory--cell-9--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `empty` | `memory-analog-memory--empty--write-schedule` | 12 | `Memory.AnalogMemory.write_run`, `Memory.AnalogMemory.write_stores_15` | agrees |

### Memory.AnalogMemoryWrite

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `memory-analog-memory-write--circuit--schedule-take-68-rest` | 88 (for ever as 20 ticks) | `Memory.AnalogMemoryWrite.holds_eight` | agrees |
| `circuit` | `memory-analog-memory-write--circuit--schedule` | 94 | `Memory.AnalogMemoryWrite.state_run`, `Memory.AnalogMemoryWrite.table`, `Memory.AnalogMemoryWrite.write_trace` | agrees |
| `circuit` | `memory-analog-memory-write--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `memory-analog-memory-write--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Memory.CopperBulbTFF

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `memory-copper-bulb-tff--circuit--run` | 1176 (a bound number as 20) | `Memory.ForeverCopperBulbTFF.toggles_for_ever`, `Memory.ForeverCopperBulbTFF.every_round`, `Memory.CopperBulbTFF.back_to_start` and 6 more | agrees |
| `circuit` | `memory-copper-bulb-tff--circuit--schedule-take-21-rest` | 41 (for ever as 20 ticks) | `Memory.CopperBulbTFF.lit_for_ever` | agrees |
| `circuit` | `memory-copper-bulb-tff--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `memory-copper-bulb-tff--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Memory.Counter3

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `memory-counter3--circuit--schedule-take-110-rest` | 130 (for ever as 20 ticks) | `Memory.Counter3.holds_five` | agrees |
| `circuit` | `memory-counter3--circuit--schedule` | 176 | `Memory.Counter3.back_to_start`, `Memory.Counter3.counts`, `Memory.Counter3.state_run` and 2 more | agrees |
| `circuit` | `memory-counter3--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `memory-counter3--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Memory.DFlipFlop

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `memory-dflip-flop--circuit--schedule-take-10-rest` | 30 (for ever as 20 ticks) | `Memory.DFlipFlop.low_holds_zero` | agrees |
| `circuit` | `memory-dflip-flop--circuit--schedule-take-21-rest` | 41 (for ever as 20 ticks) | `Memory.DFlipFlop.high_holds_one` | agrees |
| `circuit` | `memory-dflip-flop--circuit--schedule-take-51-rest` | 71 (for ever as 20 ticks) | `Memory.DFlipFlop.high_holds_zero` | agrees |
| `circuit` | `memory-dflip-flop--circuit--schedule` | 180 | `Memory.DFlipFlop.back_to_start`, `Memory.DFlipFlop.state_run`, `Memory.DFlipFlop.rising_keeps_zero` and 7 more | agrees |
| `circuit` | `memory-dflip-flop--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `memory-dflip-flop--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Memory.JKFlipFlop

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `memory-jkflip-flop--circuit--schedule-take-230-rest` | 250 (for ever as 20 ticks) | `Memory.JKFlipFlop.toggled_holds` | agrees |
| `circuit` | `memory-jkflip-flop--circuit--schedule-take-264-rest` | 284 (for ever as 20 ticks) | `Memory.JKFlipFlop.toggled_holds`, `Memory.JKFlipFlop.toggle_one`, `Memory.JKFlipFlop.toggle_zero` and 7 more | agrees |
| `circuit` | `memory-jkflip-flop--circuit--schedule` | 280 | `Memory.JKFlipFlop.back_to_start`, `Memory.JKFlipFlop.state_run`, `Memory.JKFlipFlop.holds_after_edge` | agrees |
| `circuit` | `memory-jkflip-flop--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `memory-jkflip-flop--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Memory.PistonMemoryBit

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `memory-piston-memory-bit--circuit--schedule-take-28-rest` | 48 (for ever as 20 ticks) | `Memory.PistonMemoryBit.zero_for_ever`, `Memory.PistonMemoryBit.reset_again_keeps`, `Memory.PistonMemoryBit.reset_moves_block` and 2 more | agrees |
| `circuit` | `memory-piston-memory-bit--circuit--schedule-take-8-rest` | 28 (for ever as 20 ticks) | `Memory.PistonMemoryBit.one_for_ever` | agrees |
| `circuit` | `memory-piston-memory-bit--circuit--schedule` | 40 | `Memory.PistonMemoryBit.back_to_start`, `Memory.PistonMemoryBit.state_run`, `Memory.PistonMemoryBit.reset_again_keeps` | agrees |
| `circuit` | `memory-piston-memory-bit--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `memory-piston-memory-bit--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Memory.PistonTFF

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `memory-piston-tff--circuit--run` | 1008 (a bound number as 20) | `Memory.ForeverPistonTFF.toggles_for_ever`, `Memory.ForeverPistonTFF.every_round`, `Memory.ForeverPistonTFF.round` and 6 more | agrees |
| `circuit` | `memory-piston-tff--circuit--schedule-take-12-rest` | 32 (for ever as 20 ticks) | `Memory.PistonTFF.far_for_ever` | agrees |
| `circuit` | `memory-piston-tff--circuit--schedule-take-24-rest` | 44 (for ever as 20 ticks) | `Memory.PistonTFF.near_for_ever` | agrees |
| `circuit` | `memory-piston-tff--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `memory-piston-tff--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Memory.RSNorCompact

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `memory-rsnor-compact--circuit--both-schedule` | 300 | `Memory.RSNorCompact.both_run`, `Memory.RSNorCompact.release_together_overflow`, `Memory.RSNorCompact.release_together_again` and 3 more | agrees |
| `circuit` | `memory-rsnor-compact--circuit--reset-first-schedule` | 30 | `Memory.RSNorCompact.release_reset_first`, `Memory.RSNorCompact.resetFirst_run` | agrees |
| `circuit` | `memory-rsnor-compact--circuit--schedule-rest` | 100 (for ever as 20 ticks) | `Memory.RSNorCompact.holds_zero`, `Memory.RSNorCompact.state_run`, `Memory.RSNorCompact.transitions` and 4 more | agrees |
| `circuit` | `memory-rsnor-compact--circuit--schedule-take-40-rest` | 60 (for ever as 20 ticks) | `Memory.RSNorCompact.holds_one` | agrees |
| `circuit` | `memory-rsnor-compact--circuit--set-first-schedule` | 30 | `Memory.RSNorCompact.release_set_first`, `Memory.RSNorCompact.setFirst_run` | agrees |
| `circuit` | `memory-rsnor-compact--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `memory-rsnor-compact--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `memory-rsnor-compact--circuit--short-schedule-rest` | 240 (for ever as 20 ticks) | `Memory.RSNorCompact.short_pulse_settles`, `Memory.RSNorCompact.short_run`, `Memory.RSNorCompact.short_pulse_oscillates` | agrees |

### Memory.Ram2x2

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `memory-ram2x2--circuit--schedule-rest` | 780 (for ever as 20 ticks) | `Memory.Ram2x2.stays`, `Memory.Ram2x2.back_to_start`, `Memory.Ram2x2.state_run` and 10 more | agrees |
| `circuit` | `memory-ram2x2--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `memory-ram2x2--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Memory.RepeaterLatch

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `memory-repeater-latch--circuit--schedule-take-17-rest` | 37 (for ever as 20 ticks) | `Memory.RepeaterLatch.holds_one` | agrees |
| `circuit` | `memory-repeater-latch--circuit--schedule-take-57-rest` | 77 (for ever as 20 ticks) | `Memory.RepeaterLatch.holds_zero` | agrees |
| `circuit` | `memory-repeater-latch--circuit--schedule` | 96 | `Memory.RepeaterLatch.back_to_start`, `Memory.RepeaterLatch.state_run`, `Memory.RepeaterLatch.follows_off` and 5 more | agrees |
| `circuit` | `memory-repeater-latch--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `memory-repeater-latch--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Memory.RippleCounter

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `memory-ripple-counter--circuit--run` | 2464 (a bound number as 20) | `Memory.ForeverRippleCounter.counts_for_ever`, `Memory.ForeverRippleCounter.every_round`, `Memory.ForeverRippleCounter.round` and 8 more | agrees |
| `circuit` | `memory-ripple-counter--circuit--schedule-take-28-rest` | 48 (for ever as 20 ticks) | `Memory.RippleCounter.holds_one` | agrees |
| `circuit` | `memory-ripple-counter--circuit--schedule-take-56-rest` | 76 (for ever as 20 ticks) | `Memory.RippleCounter.holds_two` | agrees |
| `circuit` | `memory-ripple-counter--circuit--schedule-take-84-rest` | 104 (for ever as 20 ticks) | `Memory.RippleCounter.holds_three` | agrees |
| `circuit` | `memory-ripple-counter--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `memory-ripple-counter--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Memory.ShiftRegister

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `memory-shift-register--circuit--schedule-rest` | 204 (for ever as 20 ticks) | `Memory.ShiftRegister.holds_for_ever`, `Memory.ShiftRegister.shifts`, `Memory.ShiftRegister.state_run` and 2 more | agrees |
| `circuit` | `memory-shift-register--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `memory-shift-register--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Memory.TorchJKFlipFlop

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `memory-torch-jkflip-flop--circuit--schedule-schedule-two` | 428 | `Memory.TorchJKFlipFlop.back_to_start`, `Memory.TorchJKFlipFlop.second_run`, `Memory.TorchJKFlipFlop.rests_set_toggle` and 6 more | agrees |
| `circuit` | `memory-torch-jkflip-flop--circuit--settle-idle` | 30 (rest check) |  | agrees; reacts to the poke |
| `circuit` | `memory-torch-jkflip-flop--circuit--settle-poke` | 30 (rest check) |  | agrees; reacts to the poke |

### Memory.TorchRepeaterTFF

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `memory-torch-repeater-tff--circuit--run` | 1408 (a bound number as 20) | `Memory.ForeverTorchRepeaterTFF.toggles_for_ever`, `Memory.ForeverTorchRepeaterTFF.every_round`, `Memory.ForeverTorchRepeaterTFF.round` and 7 more | agrees |
| `circuit` | `memory-torch-repeater-tff--circuit--schedule-take-13-rest` | 33 (for ever as 20 ticks) | `Memory.TorchRepeaterTFF.high_holds_on` | agrees |
| `circuit` | `memory-torch-repeater-tff--circuit--schedule-take-22-rest` | 42 (for ever as 20 ticks) | `Memory.TorchRepeaterTFF.falling_keeps_on` | agrees |
| `circuit` | `memory-torch-repeater-tff--circuit--schedule-take-45-rest` | 65 (for ever as 20 ticks) | `Memory.TorchRepeaterTFF.high_holds_off` | agrees |
| `circuit` | `memory-torch-repeater-tff--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `memory-torch-repeater-tff--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Memory.TorchTFF

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `memory-torch-tff--circuit--pulse` | 22 | `Memory.TorchTFF.pulseRun_run`, `Memory.TorchTFF.short_pulse` | agrees |
| `circuit` | `memory-torch-tff--circuit--schedule-take-20-rest` | 40 (for ever as 20 ticks) | `Memory.TorchTFF.holds_while_on` | agrees |
| `circuit` | `memory-torch-tff--circuit--schedule-take-60-rest` | 80 (for ever as 20 ticks) | `Memory.TorchTFF.holds_while_on` | agrees |
| `circuit` | `memory-torch-tff--circuit--schedule` | 80 | `Memory.TorchTFF.back_to_start`, `Memory.TorchTFF.state_run`, `Memory.TorchTFF.toggles` and 1 more | agrees |
| `circuit` | `memory-torch-tff--circuit--settle-idle` | 30 (rest check) |  | agrees; reacts to the poke |
| `circuit` | `memory-torch-tff--circuit--settle-poke` | 30 (rest check) |  | agrees; reacts to the poke |

### Memory.TwoPistonTFF

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `memory-two-piston-tff--circuit--held-take-10-rest` | 30 (for ever as 20 ticks) | `Memory.TwoPistonTFF.held_for_ever` | agrees |
| `circuit` | `memory-two-piston-tff--circuit--held-take-16-rest` | 36 (for ever as 20 ticks) | `Memory.TwoPistonTFF.released_for_ever`, `Memory.TwoPistonTFF.held_for_ever` | agrees |
| `circuit` | `memory-two-piston-tff--circuit--held` | 32 | `Memory.TwoPistonTFF.back_to_start`, `Memory.TwoPistonTFF.state_run`, `Memory.TwoPistonTFF.toggles_held` | agrees |
| `circuit` | `memory-two-piston-tff--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `memory-two-piston-tff--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `memory-two-piston-tff--circuit--short` | 24 | `Memory.TwoPistonTFF.quick_run`, `Memory.TwoPistonTFF.toggles_short` | agrees |

### Misc.ABBA

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `misc-abba--circuit--schedule` | 40 | `Misc.ABBA.abba`, `Misc.ABBA.state_run` | agrees |
| `circuit` | `misc-abba--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `misc-abba--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Misc.CombinationLock

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `misc-combination-lock--circuit--set-fff-rest` | 32 (for ever as 20 ticks) | `Misc.CombinationLock.for_ever`, `Misc.CombinationLock.fff_run`, `Misc.CombinationLock.stays_locked` | agrees |
| `circuit` | `misc-combination-lock--circuit--set-fft-rest` | 32 (for ever as 20 ticks) | `Misc.CombinationLock.for_ever`, `Misc.CombinationLock.fft_run`, `Misc.CombinationLock.stays_locked` | agrees |
| `circuit` | `misc-combination-lock--circuit--set-ftf-rest` | 32 (for ever as 20 ticks) | `Misc.CombinationLock.for_ever`, `Misc.CombinationLock.ftf_run`, `Misc.CombinationLock.stays_locked` | agrees |
| `circuit` | `misc-combination-lock--circuit--set-ftt-rest` | 32 (for ever as 20 ticks) | `Misc.CombinationLock.for_ever`, `Misc.CombinationLock.ftt_run`, `Misc.CombinationLock.stays_locked` | agrees |
| `circuit` | `misc-combination-lock--circuit--set-tff-rest` | 32 (for ever as 20 ticks) | `Misc.CombinationLock.for_ever`, `Misc.CombinationLock.stays_locked`, `Misc.CombinationLock.tff_run` | agrees |
| `circuit` | `misc-combination-lock--circuit--set-tft-rest` | 32 (for ever as 20 ticks) | `Misc.CombinationLock.for_ever`, `Misc.CombinationLock.tft_run`, `Misc.CombinationLock.unlocks` | agrees |
| `circuit` | `misc-combination-lock--circuit--set-ttf-rest` | 32 (for ever as 20 ticks) | `Misc.CombinationLock.for_ever`, `Misc.CombinationLock.stays_locked`, `Misc.CombinationLock.ttf_run` | agrees |
| `circuit` | `misc-combination-lock--circuit--set-ttt-rest` | 32 (for ever as 20 ticks) | `Misc.CombinationLock.for_ever`, `Misc.CombinationLock.stays_locked`, `Misc.CombinationLock.ttt_run` | agrees |
| `circuit` | `misc-combination-lock--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `misc-combination-lock--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Misc.HopperDelayLine

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `misc-hopper-delay-line--circuit--schedule-rest` | 70 (for ever as 20 ticks) | `Misc.HopperDelayLine.lit_for_ever`, `Misc.HopperDelayLine.delay`, `Misc.HopperDelayLine.state_run` | agrees |
| `circuit` | `misc-hopper-delay-line--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `misc-hopper-delay-line--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Misc.Sequencer

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `misc-sequencer--circuit--schedule` | 52 | `Misc.Sequencer.sequence`, `Misc.Sequencer.state_run` | agrees |
| `circuit` | `misc-sequencer--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `misc-sequencer--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Observer.Chain

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `observer-chain--circuit--schedule-rest` | 35 (for ever as 20 ticks) | `Observer.Chain.rests_after_pulse`, `Observer.Chain.state_run`, `Observer.Chain.pulse_travels` | agrees |
| `circuit` | `observer-chain--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `observer-chain--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Observer.Clock

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `observer-clock--circuit--schedule-take-8-rest` | 28 (for ever as 20 ticks) | `Observer.ForeverClock.runs_for_ever`, `Observer.Clock.cycle`, `Observer.Clock.state_run` and 3 more | agrees |
| `circuit` | `observer-clock--circuit--settle-idle` | 30 (rest check) |  | agrees; reacts to the poke |
| `circuit` | `observer-clock--circuit--settle-poke` | 30 (rest check) |  | agrees; reacts to the poke |

### Observer.Doorbell

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `observer-doorbell--circuit--schedule-rest` | 30 (for ever as 20 ticks) | `Observer.Doorbell.rests_after_ringing`, `Observer.Doorbell.rings_once`, `Observer.Doorbell.state_run` and 3 more | agrees |
| `circuit` | `observer-doorbell--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `observer-doorbell--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `muffled` | `observer-doorbell--muffled--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `muffled` | `observer-doorbell--muffled--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `muffled` | `observer-doorbell--muffled--use-lower` | 5 | `Observer.Doorbell.mstate_run`, `Observer.Doorbell.muffled_bell` | agrees |

### Observer.DustPower

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `observer-dust-power--circuit--schedule-take-9-rest` | 29 (for ever as 20 ticks) | `Observer.DustPower.no_pulse_without_change` | agrees |
| `circuit` | `observer-dust-power--circuit--schedule` | 36 | `Observer.DustPower.rests_between_changes`, `Observer.DustPower.state_run`, `Observer.DustPower.pulse_on_both_edges` and 2 more | agrees |
| `circuit` | `observer-dust-power--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `observer-dust-power--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Observer.LeverPulse

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `observer-lever-pulse--circuit--schedule-rest` | 40 (for ever as 20 ticks) | `Observer.LeverPulse.rests_after_second_pulse`, `Observer.LeverPulse.state_run`, `Observer.LeverPulse.pulse_on_falling` and 5 more | agrees |
| `circuit` | `observer-lever-pulse--circuit--schedule-take-10-rest` | 30 (for ever as 20 ticks) | `Observer.LeverPulse.rests_after_pulse` | agrees |
| `circuit` | `observer-lever-pulse--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `observer-lever-pulse--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Observer.MovedByPiston

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `observer-moved-by-piston--circuit--schedule-on-rest` | 30 (for ever as 20 ticks) | `Observer.MovedByPiston.stays_off_after_move_while_on`, `Observer.MovedByPiston.lit_run`, `Observer.MovedByPiston.switched_off_when_moved_while_on` | agrees |
| `circuit` | `observer-moved-by-piston--circuit--schedule` | 20 | `Observer.MovedByPiston.fires_after_being_pulled`, `Observer.MovedByPiston.state_run`, `Observer.MovedByPiston.fires_after_being_pushed` | agrees |
| `circuit` | `observer-moved-by-piston--circuit--settle-idle` | 30 (rest check) |  | agrees; reacts to the poke |
| `circuit` | `observer-moved-by-piston--circuit--settle-poke` | 30 (rest check) |  | agrees; reacts to the poke |

### Observer.NoRetrigger

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `observer-no-retrigger--circuit--schedule-after` | 13 | `Observer.NoRetrigger.after_run`, `Observer.NoRetrigger.second_change_after_pulse` | agrees |
| `circuit` | `observer-no-retrigger--circuit--schedule-last-rest` | 29 (for ever as 20 ticks) | `Observer.NoRetrigger.stays_off_after_missed_change`, `Observer.NoRetrigger.last_run`, `Observer.NoRetrigger.second_change_before_switch_off` | agrees |
| `circuit` | `observer-no-retrigger--circuit--schedule-on-rest` | 29 (for ever as 20 ticks) | `Observer.NoRetrigger.stays_off_after_missed_change`, `Observer.NoRetrigger.during_run`, `Observer.NoRetrigger.second_change_while_on` | agrees |
| `circuit` | `observer-no-retrigger--circuit--schedule-waiting-rest` | 29 (for ever as 20 ticks) | `Observer.NoRetrigger.stays_off_after_missed_change`, `Observer.NoRetrigger.waiting_run`, `Observer.NoRetrigger.second_change_while_tick_waits` | agrees |

### Observer.NoteBlockTuned

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `observer-note-block-tuned--circuit--schedule-rest` | 40 (for ever as 20 ticks) | `Observer.NoteBlockTuned.rests_after_tuning`, `Observer.NoteBlockTuned.state_run`, `Observer.NoteBlockTuned.pulse_on_second_tuning` and 1 more | agrees |
| `circuit` | `observer-note-block-tuned--circuit--settle-idle` | 30 (rest check) |  | agrees; reacts to the poke |
| `circuit` | `observer-note-block-tuned--circuit--settle-poke` | 30 (rest check) |  | agrees; reacts to the poke |

### Observer.PistonWatched

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `observer-piston-watched--circuit--schedule-rest` | 44 (for ever as 20 ticks) | `Observer.PistonWatched.rests_retracted`, `Observer.PistonWatched.state_run`, `Observer.PistonWatched.one_pulse_on_retraction` and 1 more | agrees |
| `circuit` | `observer-piston-watched--circuit--schedule-take-12-rest` | 32 (for ever as 20 ticks) | `Observer.PistonWatched.rests_extended` | agrees |
| `circuit` | `observer-piston-watched--circuit--settle-idle` | 30 (rest check) |  | agrees; reacts to the poke |
| `circuit` | `observer-piston-watched--circuit--settle-poke` | 30 (rest check) |  | agrees; reacts to the poke |

### Observer.PulseMultiplier

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `observer-pulse-multiplier--circuit--schedule` | 52 | `Observer.PulseMultiplier.state_run`, `Observer.PulseMultiplier.three_pulses_off`, `Observer.PulseMultiplier.three_pulses_on` | agrees |
| `circuit` | `observer-pulse-multiplier--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `observer-pulse-multiplier--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Observer.RepeaterLock

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `observer-repeater-lock--circuit--schedule-rest` | 44 (for ever as 20 ticks) | `Observer.RepeaterLock.rests_unlocked`, `Observer.RepeaterLock.state_run`, `Observer.RepeaterLock.pulse_on_unlocking` and 1 more | agrees |
| `circuit` | `observer-repeater-lock--circuit--schedule-take-12-rest` | 32 (for ever as 20 ticks) | `Observer.RepeaterLock.rests_locked` | agrees |
| `circuit` | `observer-repeater-lock--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `observer-repeater-lock--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Observer.StrongPower

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `observer-strong-power--circuit--schedule-rest` | 29 (for ever as 20 ticks) | `Observer.StrongPower.rests_after_pulse`, `Observer.StrongPower.state_run`, `Observer.StrongPower.powers_through_block` | agrees |
| `circuit` | `observer-strong-power--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `observer-strong-power--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Observer.UpdateDetector

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `observer-update-detector--circuit--schedule-rest` | 56 (for ever as 20 ticks) | `Observer.UpdateDetector.rests_until_next_change`, `Observer.UpdateDetector.state_run`, `Observer.UpdateDetector.stroke_on_placing_again` and 2 more | agrees |
| `circuit` | `observer-update-detector--circuit--schedule-take-12-rest` | 32 (for ever as 20 ticks) | `Observer.UpdateDetector.rests_until_next_change` | agrees |
| `circuit` | `observer-update-detector--circuit--schedule-take-24-rest` | 44 (for ever as 20 ticks) | `Observer.UpdateDetector.rests_until_next_change` | agrees |
| `circuit` | `observer-update-detector--circuit--settle-idle` | 30 (rest check) |  | agrees; reacts to the poke |
| `circuit` | `observer-update-detector--circuit--settle-poke` | 30 (rest check) |  | agrees; reacts to the poke |

### Observer.VerticalChain

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `observer-vertical-chain--circuit--schedule-rest` | 35 (for ever as 20 ticks) | `Observer.VerticalChain.rests_after_pulse`, `Observer.VerticalChain.state_run`, `Observer.VerticalChain.pulse_travels_down` | agrees |
| `circuit` | `observer-vertical-chain--circuit--settle-idle` | 30 (rest check) |  | agrees; reacts to the poke |
| `circuit` | `observer-vertical-chain--circuit--settle-poke` | 30 (rest check) |  | agrees; reacts to the poke |

### Observer.WatchesBulb

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `observer-watches-bulb--circuit--schedule-rest` | 54 (for ever as 20 ticks) | `Observer.WatchesBulb.back_to_rest`, `Observer.WatchesBulb.state_run`, `Observer.WatchesBulb.one_pulse_per_edge` | agrees |
| `circuit` | `observer-watches-bulb--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `observer-watches-bulb--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Observer.WatchesComposter

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `observer-watches-composter--circuit--schedule-rest` | 100 (for ever as 20 ticks) | `Observer.WatchesComposter.full_for_ever`, `Observer.WatchesComposter.eight_pulses`, `Observer.WatchesComposter.state_run` | agrees |
| `circuit` | `observer-watches-composter--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `observer-watches-composter--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonBasic.BlockDropping

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-basic-block-dropping--circuit--pulse-of-three` | 8 | `PistonBasic.BlockDropping.pulse_of_three_pulls`, `PistonBasic.BlockDropping.three_run` | agrees |
| `circuit` | `piston-basic-block-dropping--circuit--pulses-of-one` | 12 | `PistonBasic.BlockDropping.next_pulse_of_one_picks_up`, `PistonBasic.BlockDropping.one_run`, `PistonBasic.BlockDropping.pulse_of_one_drops` | agrees |
| `circuit` | `piston-basic-block-dropping--circuit--pulses-of-two` | 14 | `PistonBasic.BlockDropping.next_pulse_of_two_picks_up`, `PistonBasic.BlockDropping.two_run`, `PistonBasic.BlockDropping.pulse_of_two_drops` | agrees |

### PistonBasic.BreaksWhenPushed

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-basic-breaks-when-pushed--circuit--schedule` | 4 | `PistonBasic.BreaksWhenPushed.state_run`, `PistonBasic.BreaksWhenPushed.torch_is_destroyed` | agrees |
| `circuit` | `piston-basic-breaks-when-pushed--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-basic-breaks-when-pushed--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonBasic.BudSwitch

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-basic-bud-switch--circuit--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `PistonBasic.BudSwitch.stays_retracted_for_ever` | agrees |
| `circuit` | `piston-basic-bud-switch--circuit--schedule-take-9-rest` | 29 (for ever as 20 ticks) | `PistonBasic.BudSwitch.stays_extended_for_ever`, `PistonBasic.BudSwitch.update_retracts`, `PistonBasic.BudSwitch.unpowered_but_not_updated` and 2 more | agrees |
| `circuit` | `piston-basic-bud-switch--circuit--schedule` | 16 | `PistonBasic.BudSwitch.state_run`, `PistonBasic.BudSwitch.update_retracts` | agrees |
| `circuit` | `piston-basic-bud-switch--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-basic-bud-switch--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonBasic.DoubleExtender

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-basic-double-extender--circuit--schedule-take-7-rest` | 27 (for ever as 20 ticks) | `PistonBasic.DoubleExtender.stays_extended`, `PistonBasic.DoubleExtender.retracts_in_three_steps`, `PistonBasic.DoubleExtender.extends_two_cells` | agrees |
| `circuit` | `piston-basic-double-extender--circuit--schedule` | 24 | `PistonBasic.DoubleExtender.retracts_in_three_steps`, `PistonBasic.DoubleExtender.state_run` | agrees |
| `circuit` | `piston-basic-double-extender--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-basic-double-extender--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonBasic.Downward

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `normal` | `piston-basic-downward--normal--schedule` | 8 | `PistonBasic.Downward.normalState_run`, `PistonBasic.Downward.normal_retracts`, `PistonBasic.Downward.normal_extends` | agrees |
| `normal` | `piston-basic-downward--normal--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `normal` | `piston-basic-downward--normal--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `sticky` | `piston-basic-downward--sticky--schedule` | 8 | `PistonBasic.Downward.stickyState_run`, `PistonBasic.Downward.sticky_retracts`, `PistonBasic.Downward.sticky_extends` | agrees |
| `sticky` | `piston-basic-downward--sticky--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `sticky` | `piston-basic-downward--sticky--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonBasic.Horizontal

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-basic-horizontal--circuit--schedule-take-4-rest` | 24 (for ever as 20 ticks) | `PistonBasic.Horizontal.stays_extended`, `PistonBasic.Horizontal.piston_extends` | agrees |
| `circuit` | `piston-basic-horizontal--circuit--schedule` | 16 | `PistonBasic.Horizontal.second_stroke`, `PistonBasic.Horizontal.state_run`, `PistonBasic.Horizontal.piston_retracts` | agrees |
| `circuit` | `piston-basic-horizontal--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-basic-horizontal--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonBasic.Immovable

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `behind-stone` | `piston-basic-immovable--behind-stone--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `PistonBasic.Immovable.stone_before_obsidian_stays_for_ever`, `PistonBasic.Immovable.stoneState_run`, `PistonBasic.Immovable.stone_before_obsidian_stays` | agrees |
| `behind-stone` | `piston-basic-immovable--behind-stone--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `behind-stone` | `piston-basic-immovable--behind-stone--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `pulling` | `piston-basic-immovable--pulling--pull-schedule` | 4 | `PistonBasic.Immovable.obsidian_is_not_pulled`, `PistonBasic.Immovable.pullState_run` | agrees |
| `pulling` | `piston-basic-immovable--pulling--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `pulling` | `piston-basic-immovable--pulling--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `with-chest` | `piston-basic-immovable--with-chest--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `PistonBasic.Immovable.chest_stays_for_ever`, `PistonBasic.Immovable.chestState_run`, `PistonBasic.Immovable.chest_stays` | agrees |
| `with-chest` | `piston-basic-immovable--with-chest--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `with-chest` | `piston-basic-immovable--with-chest--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `with-obsidian` | `piston-basic-immovable--with-obsidian--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `PistonBasic.Immovable.obsidian_stays_for_ever`, `PistonBasic.Immovable.obsidianState_run`, `PistonBasic.Immovable.obsidian_stays` | agrees |
| `with-obsidian` | `piston-basic-immovable--with-obsidian--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `with-obsidian` | `piston-basic-immovable--with-obsidian--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `with-piston` | `piston-basic-immovable--with-piston--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `PistonBasic.Immovable.extended_piston_stays_for_ever`, `PistonBasic.Immovable.pistonState_run`, `PistonBasic.Immovable.extended_piston_stays` | agrees |
| `with-piston` | `piston-basic-immovable--with-piston--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `with-piston` | `piston-basic-immovable--with-piston--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonBasic.InstantWire

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-basic-instant-wire--circuit--schedule` | 30 | `PistonBasic.InstantWire.falling`, `PistonBasic.InstantWire.state_run`, `PistonBasic.InstantWire.retract_together` and 1 more | agrees |
| `circuit` | `piston-basic-instant-wire--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-basic-instant-wire--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonBasic.PushLimit

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `thirteen` | `piston-basic-push-limit--thirteen--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `PistonBasic.PushLimit.thirteen_stay_for_ever`, `PistonBasic.PushLimit.thirteenState_run`, `PistonBasic.PushLimit.thirteen_stay` | agrees |
| `thirteen` | `piston-basic-push-limit--thirteen--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `thirteen` | `piston-basic-push-limit--thirteen--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `twelve` | `piston-basic-push-limit--twelve--schedule` | 4 | `PistonBasic.PushLimit.twelveState_run`, `PistonBasic.PushLimit.twelve_move` | agrees |
| `twelve` | `piston-basic-push-limit--twelve--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `twelve` | `piston-basic-push-limit--twelve--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonBasic.QuasiConnectivity

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-basic-quasi-connectivity--circuit--schedule` | 8 | `PistonBasic.QuasiConnectivity.piston_retracts`, `PistonBasic.QuasiConnectivity.state_run`, `PistonBasic.QuasiConnectivity.powered_through_the_position_above` and 1 more | agrees |
| `circuit` | `piston-basic-quasi-connectivity--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-basic-quasi-connectivity--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonBasic.RedstoneBlockLamp

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-basic-redstone-block-lamp--circuit--schedule-take-4-rest` | 24 (for ever as 20 ticks) | `PistonBasic.RedstoneBlockLamp.lamp_stays_lit`, `PistonBasic.RedstoneBlockLamp.lamp_goes_off`, `PistonBasic.RedstoneBlockLamp.lamp_goes_on` | agrees |
| `circuit` | `piston-basic-redstone-block-lamp--circuit--schedule` | 14 | `PistonBasic.RedstoneBlockLamp.lamp_goes_off`, `PistonBasic.RedstoneBlockLamp.state_run` | agrees |
| `circuit` | `piston-basic-redstone-block-lamp--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-basic-redstone-block-lamp--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonBasic.StickyPistonClock

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-basic-sticky-piston-clock--circuit--schedule-take-7-rest` | 27 (for ever as 20 ticks) | `PistonBasic.ForeverStickyPistonClock.level_for_ever`, `PistonBasic.ForeverStickyPistonClock.runs_for_ever`, `PistonBasic.StickyPistonClock.state_run` and 4 more | agrees |
| `circuit` | `piston-basic-sticky-piston-clock--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-basic-sticky-piston-clock--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `climbing` | `piston-basic-sticky-piston-clock--climbing--schedule` | 13 | `PistonBasic.StickyPistonClock.climb_run`, `PistonBasic.StickyPistonClock.climbing_dust`, `PistonBasic.StickyPistonClock.climbing_runs` and 1 more | agrees |
| `climbing` | `piston-basic-sticky-piston-clock--climbing--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `climbing` | `piston-basic-sticky-piston-clock--climbing--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonBasic.TwoPistonClock

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-basic-two-piston-clock--circuit--schedule-take-10-rest` | 30 (for ever as 20 ticks) | `PistonBasic.ForeverTwoPistonClock.level_for_ever`, `PistonBasic.ForeverTwoPistonClock.runs_for_ever`, `PistonBasic.TwoPistonClock.state_run` and 4 more | agrees |
| `circuit` | `piston-basic-two-piston-clock--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-basic-two-piston-clock--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonBasic.UpdateOrder

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `up-and-south` | `piston-basic-update-order--up-and-south--schedule-rest` | 24 (for ever as 20 ticks) | `PistonBasic.UpdateOrder.up_wins_for_ever`, `PistonBasic.UpdateOrder.southState_run`, `PistonBasic.UpdateOrder.up_wins` | agrees |
| `up-and-south` | `piston-basic-update-order--up-and-south--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `up-and-south` | `piston-basic-update-order--up-and-south--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `west-and-up` | `piston-basic-update-order--west-and-up--schedule-rest` | 24 (for ever as 20 ticks) | `PistonBasic.UpdateOrder.west_wins_for_ever`, `PistonBasic.UpdateOrder.westState_run`, `PistonBasic.UpdateOrder.west_wins` | agrees |
| `west-and-up` | `piston-basic-update-order--west-and-up--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `west-and-up` | `piston-basic-update-order--west-and-up--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonBasic.Upward

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `normal` | `piston-basic-upward--normal--schedule` | 8 | `PistonBasic.Upward.normalState_run`, `PistonBasic.Upward.normal_retracts`, `PistonBasic.Upward.normal_extends` | agrees |
| `normal` | `piston-basic-upward--normal--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `normal` | `piston-basic-upward--normal--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `sticky` | `piston-basic-upward--sticky--schedule` | 8 | `PistonBasic.Upward.stickyState_run`, `PistonBasic.Upward.sticky_retracts`, `PistonBasic.Upward.sticky_extends` | agrees |
| `sticky` | `piston-basic-upward--sticky--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `sticky` | `piston-basic-upward--sticky--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonDoor.Airlock

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `bare` | `piston-door-airlock--bare--schedule` | 10 (a bound number as 20) | `PistonDoor.Airlock.bareState_run`, `PistonDoor.Airlock.bare_overlap` | agrees |
| `bare` | `piston-door-airlock--bare--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `bare` | `piston-door-airlock--bare--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-door-airlock--circuit--schedule-rest` | 30 (for ever as 20 ticks) | `PistonDoor.Airlock.rest_closed`, `PistonDoor.Airlock.never_both_open`, `PistonDoor.Airlock.state_run` | agrees |
| `circuit` | `piston-door-airlock--circuit--schedule-take-5-rest` | 25 (for ever as 20 ticks) | `PistonDoor.Airlock.rest_open` | agrees |
| `circuit` | `piston-door-airlock--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-door-airlock--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonDoor.ButtonDoors

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-door-button-doors--circuit--schedule-rest` | 41 (for ever as 20 ticks) | `PistonDoor.ButtonDoors.back_to_rest`, `PistonDoor.ButtonDoors.state_run`, `PistonDoor.ButtonDoors.open_for_twenty` | agrees |
| `circuit` | `piston-door-button-doors--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-door-button-doors--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonDoor.DoubleDoor

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-door-double-door--circuit--on-and-off-rest` | 24 (for ever as 20 ticks) | `PistonDoor.DoubleDoor.off_closes`, `PistonDoor.DoubleDoor.toggled_run`, `PistonDoor.DoubleDoor.opened_run` and 1 more | agrees |
| `circuit` | `piston-door-double-door--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-door-double-door--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-door-double-door--circuit--switch-on-rest` | 22 (for ever as 20 ticks) | `PistonDoor.DoubleDoor.on_opens` | agrees |

### PistonDoor.LeverDoors

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-door-lever-doors--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-door-lever-doors--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-door-lever-doors--circuit--step-rest` | 21 (for ever as 20 ticks) | `PistonDoor.LeverDoors.stays_open`, `PistonDoor.LeverDoors.opens_at_once` | agrees |
| `circuit` | `piston-door-lever-doors--circuit--step-step` | 2 | `PistonDoor.LeverDoors.closes_at_once` | agrees |

### PistonDoor.Simple2x2

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-door-simple2x2--circuit--schedule-take-14-again` | 28 | `PistonDoor.Simple2x2.second_run`, `PistonDoor.Simple2x2.second_round_trip` | agrees |

### PistonStructure.BlockEventOrder

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit-a` | `piston-structure-block-event-order--circuit-a--schedule-rest` | 24 (for ever as 20 ticks) | `PistonStructure.BlockEventOrder.loser_stays_retracted_A`, `PistonStructure.BlockEventOrder.runA_run`, `PistonStructure.BlockEventOrder.west_before_south` | agrees |
| `circuit-a` | `piston-structure-block-event-order--circuit-a--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit-a` | `piston-structure-block-event-order--circuit-a--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit-b` | `piston-structure-block-event-order--circuit-b--schedule-rest` | 24 (for ever as 20 ticks) | `PistonStructure.BlockEventOrder.loser_stays_retracted_B`, `PistonStructure.BlockEventOrder.runB_run`, `PistonStructure.BlockEventOrder.west_before_north` | agrees |
| `circuit-b` | `piston-structure-block-event-order--circuit-b--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit-b` | `piston-structure-block-event-order--circuit-b--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonStructure.DustEventOrder

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit-east` | `piston-structure-dust-event-order--circuit-east--schedule-east-rest` | 24 (for ever as 20 ticks) | `PistonStructure.DustEventOrder.loser_stays_retracted_east`, `PistonStructure.DustEventOrder.east_run`, `PistonStructure.DustEventOrder.side_piston_wins_east` | agrees |
| `circuit-east` | `piston-structure-dust-event-order--circuit-east--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit-east` | `piston-structure-dust-event-order--circuit-east--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit-west` | `piston-structure-dust-event-order--circuit-west--schedule-west-rest` | 24 (for ever as 20 ticks) | `PistonStructure.DustEventOrder.loser_stays_retracted_west`, `PistonStructure.DustEventOrder.bottom_piston_wins_west`, `PistonStructure.DustEventOrder.west_run` | agrees |
| `circuit-west` | `piston-structure-dust-event-order--circuit-west--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit-west` | `piston-structure-dust-event-order--circuit-west--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonStructure.FlyingMachine

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-structure-flying-machine--circuit--schedule` | 20 | `PistonStructure.FlyingMachine.second_cycle`, `PistonStructure.FlyingMachine.state_run`, `PistonStructure.FlyingMachine.glides` and 2 more | agrees |
| `circuit` | `piston-structure-flying-machine--circuit--settle-idle` | 30 (rest check) |  | agrees; reacts to the poke |
| `circuit` | `piston-structure-flying-machine--circuit--settle-poke` | 30 (rest check) |  | agrees; reacts to the poke |

### PistonStructure.FlyingMachineStop

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-structure-flying-machine-stop--circuit--schedule-rest` | 50 (for ever as 20 ticks) | `PistonStructure.FlyingMachineStop.parked_for_ever`, `PistonStructure.FlyingMachineStop.state_run`, `PistonStructure.FlyingMachineStop.third_stroke_fails` and 1 more | agrees |
| `circuit` | `piston-structure-flying-machine-stop--circuit--settle-idle` | 30 (rest check) |  | agrees; reacts to the poke |
| `circuit` | `piston-structure-flying-machine-stop--circuit--settle-poke` | 30 (rest check) |  | agrees; reacts to the poke |

### PistonStructure.FlyingMachineWest

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-structure-flying-machine-west--circuit--schedule` | 20 | `PistonStructure.FlyingMachineWest.second_cycle`, `PistonStructure.FlyingMachineWest.state_run`, `PistonStructure.FlyingMachineWest.glides` and 1 more | agrees |
| `circuit` | `piston-structure-flying-machine-west--circuit--settle-idle` | 30 (rest check) |  | agrees; reacts to the poke |
| `circuit` | `piston-structure-flying-machine-west--circuit--settle-poke` | 30 (rest check) |  | agrees; reacts to the poke |

### PistonStructure.HoneyStructure

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-structure-honey-structure--circuit--schedule-rest` | 24 (for ever as 20 ticks) | `PistonStructure.HoneyStructure.stays_pushed`, `PistonStructure.HoneyStructure.state_run`, `PistonStructure.HoneyStructure.structure_moves` | agrees |
| `circuit` | `piston-structure-honey-structure--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-structure-honey-structure--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonStructure.PushLimit

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit12` | `piston-structure-push-limit--circuit12--schedule` | 4 | `PistonStructure.PushLimit.twelve_blocks_move`, `PistonStructure.PushLimit.twelve_run` | agrees |
| `circuit12` | `piston-structure-push-limit--circuit12--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit12` | `piston-structure-push-limit--circuit12--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit13` | `piston-structure-push-limit--circuit13--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `PistonStructure.PushLimit.thirteen_blocks_stay_forever`, `PistonStructure.PushLimit.thirteen_run`, `PistonStructure.PushLimit.thirteen_blocks_stay` | agrees |
| `circuit13` | `piston-structure-push-limit--circuit13--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit13` | `piston-structure-push-limit--circuit13--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonStructure.SlimeHoney

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-structure-slime-honey--circuit--schedule-rest` | 28 (for ever as 20 ticks) | `PistonStructure.SlimeHoney.stays`, `PistonStructure.SlimeHoney.state_run`, `PistonStructure.SlimeHoney.honey_moves_alone` and 1 more | agrees |
| `circuit` | `piston-structure-slime-honey--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-structure-slime-honey--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonStructure.SlimeStructure

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-structure-slime-structure--circuit--schedule-take-4-rest` | 24 (for ever as 20 ticks) | `PistonStructure.SlimeStructure.stays_pushed`, `PistonStructure.SlimeStructure.structure_moves` | agrees |
| `circuit` | `piston-structure-slime-structure--circuit--schedule` | 8 | `PistonStructure.SlimeStructure.piston_leaves_structure`, `PistonStructure.SlimeStructure.state_run` | agrees |
| `circuit` | `piston-structure-slime-structure--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-structure-slime-structure--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonStructure.StickyPull

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `piston-structure-sticky-pull--circuit--schedule` | 8 | `PistonStructure.StickyPull.back_to_start`, `PistonStructure.StickyPull.state_run`, `PistonStructure.StickyPull.structure_pulled_back` and 1 more | agrees |
| `circuit` | `piston-structure-sticky-pull--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `piston-structure-sticky-pull--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### PistonStructure.ZeroTick

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit-east` | `piston-structure-zero-tick--circuit-east--schedule-rest` | 25 (for ever as 20 ticks) | `PistonStructure.ZeroTick.dropped_block_stays`, `PistonStructure.ZeroTick.east_run`, `PistonStructure.ZeroTick.zero_tick_push` | agrees |
| `circuit-east` | `piston-structure-zero-tick--circuit-east--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit-east` | `piston-structure-zero-tick--circuit-east--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit-south` | `piston-structure-zero-tick--circuit-south--schedule-rest` | 25 (for ever as 20 ticks) | `PistonStructure.ZeroTick.never_extends`, `PistonStructure.ZeroTick.pulse_too_short`, `PistonStructure.ZeroTick.south_run` | agrees |
| `circuit-south` | `piston-structure-zero-tick--circuit-south--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit-south` | `piston-structure-zero-tick--circuit-south--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Pulse.BlockDualEdge

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `pulse-block-dual-edge--circuit--schedule-take-12-rest` | 32 (for ever as 20 ticks) | `Pulse.BlockDualEdge.rests_on` | agrees |
| `circuit` | `pulse-block-dual-edge--circuit--schedule` | 24 | `Pulse.BlockDualEdge.both_edges`, `Pulse.BlockDualEdge.state_run` | agrees |
| `circuit` | `pulse-block-dual-edge--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `pulse-block-dual-edge--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Pulse.ButtonPulse

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `oak` | `pulse-button-pulse--oak--oak-schedule-rest` | 51 (for ever as 20 ticks) | `Pulse.ButtonPulse.oak_back_to_rest`, `Pulse.ButtonPulse.oakState_run`, `Pulse.ButtonPulse.oak_pulse` | agrees |
| `oak` | `pulse-button-pulse--oak--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `oak` | `pulse-button-pulse--oak--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `stone` | `pulse-button-pulse--stone--again-schedule` | 21 | `Pulse.ButtonPulse.againState_run`, `Pulse.ButtonPulse.stone_pressed_again` | agrees |
| `stone` | `pulse-button-pulse--stone--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `stone` | `pulse-button-pulse--stone--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `stone` | `pulse-button-pulse--stone--stone-schedule-rest` | 41 (for ever as 20 ticks) | `Pulse.ButtonPulse.stone_back_to_rest`, `Pulse.ButtonPulse.stoneState_run`, `Pulse.ButtonPulse.stone_pulse` | agrees |

### Pulse.ComparatorLimiter

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit1` | `pulse-comparator-limiter--circuit1--schedule1` | 12 (a bound number as 20) | `Pulse.ComparatorLimiter.one_run`, `Pulse.ComparatorLimiter.release_one`, `Pulse.ComparatorLimiter.limit_one` | agrees |
| `circuit1` | `pulse-comparator-limiter--circuit1--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit1` | `pulse-comparator-limiter--circuit1--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit2` | `pulse-comparator-limiter--circuit2--schedule2-take-8-rest` | 28 (for ever as 20 ticks) | `Pulse.ComparatorLimiter.limited_for_ever`, `Pulse.ComparatorLimiter.limit_two` | agrees |
| `circuit2` | `pulse-comparator-limiter--circuit2--schedule2` | 16 (a bound number as 20) | `Pulse.ComparatorLimiter.release_two`, `Pulse.ComparatorLimiter.two_run`, `Pulse.ComparatorLimiter.limit_two` | agrees |
| `circuit2` | `pulse-comparator-limiter--circuit2--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit2` | `pulse-comparator-limiter--circuit2--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit3` | `pulse-comparator-limiter--circuit3--schedule3` | 20 (a bound number as 20) | `Pulse.ComparatorLimiter.release_three`, `Pulse.ComparatorLimiter.three_run`, `Pulse.ComparatorLimiter.limit_three` | agrees |
| `circuit3` | `pulse-comparator-limiter--circuit3--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit3` | `pulse-comparator-limiter--circuit3--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit4` | `pulse-comparator-limiter--circuit4--schedule4` | 24 | `Pulse.ComparatorLimiter.four_run`, `Pulse.ComparatorLimiter.release_four`, `Pulse.ComparatorLimiter.limit_four` | agrees |
| `circuit4` | `pulse-comparator-limiter--circuit4--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit4` | `pulse-comparator-limiter--circuit4--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Pulse.DualEdge

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `pulse-dual-edge--circuit--schedule-take-8-rest` | 28 (for ever as 20 ticks) | `Pulse.DualEdge.rests_on` | agrees |
| `circuit` | `pulse-dual-edge--circuit--schedule` | 16 (a bound number as 20) | `Pulse.DualEdge.both_edges`, `Pulse.DualEdge.state_run` | agrees |
| `circuit` | `pulse-dual-edge--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `pulse-dual-edge--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Pulse.FadeOutExtender

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `pulse-fade-out-extender--circuit--schedule-rest` | 60 (for ever as 20 ticks) | `Pulse.FadeOutExtender.back_to_rest`, `Pulse.FadeOutExtender.fade_out`, `Pulse.FadeOutExtender.state_run` and 2 more | agrees |
| `circuit` | `pulse-fade-out-extender--circuit--schedule-take-6-rest` | 26 (for ever as 20 ticks) | `Pulse.FadeOutExtender.charged_for_ever` | agrees |
| `circuit` | `pulse-fade-out-extender--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `pulse-fade-out-extender--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Pulse.FadeOutLonger.Four

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `pulse-fade-out-longer-four--circuit--schedule-take-6-rest` | 26 (for ever as 20 ticks) | `Pulse.FadeOutLonger.Four.charged_for_ever` | agrees |
| `circuit` | `pulse-fade-out-longer-four--circuit--schedule` | 20 (a bound number as 20) | `Pulse.FadeOutLonger.Four.dark`, `Pulse.FadeOutLonger.Four.fade_out`, `Pulse.FadeOutLonger.Four.state_run` | agrees |
| `circuit` | `pulse-fade-out-longer-four--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `pulse-fade-out-longer-four--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Pulse.FadeOutLonger.Three

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `pulse-fade-out-longer-three--circuit--schedule-take-6-rest` | 26 (for ever as 20 ticks) | `Pulse.FadeOutLonger.Three.charged_for_ever` | agrees |
| `circuit` | `pulse-fade-out-longer-three--circuit--schedule` | 24 | `Pulse.FadeOutLonger.Three.dark`, `Pulse.FadeOutLonger.Three.fade_out`, `Pulse.FadeOutLonger.Three.state_run` | agrees |
| `circuit` | `pulse-fade-out-longer-three--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `pulse-fade-out-longer-three--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Pulse.FallingEdgeLock

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit1` | `pulse-falling-edge-lock--circuit1--schedule-take-6-rest` | 26 (for ever as 20 ticks) | `Pulse.FallingEdgeLock.armed_for_ever`, `Pulse.FallingEdgeLock.rising_one` | agrees |
| `circuit1` | `pulse-falling-edge-lock--circuit1--schedule` | 16 (a bound number as 20) | `Pulse.FallingEdgeLock.falling_one`, `Pulse.FallingEdgeLock.one_run`, `Pulse.FallingEdgeLock.rising_one` | agrees |
| `circuit1` | `pulse-falling-edge-lock--circuit1--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit1` | `pulse-falling-edge-lock--circuit1--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit1` | `pulse-falling-edge-lock--circuit1--short-schedule` | 12 (a bound number as 20) | `Pulse.FallingEdgeLock.short_input`, `Pulse.FallingEdgeLock.short_run` | agrees |
| `circuit2` | `pulse-falling-edge-lock--circuit2--schedule` | 16 (a bound number as 20) | `Pulse.FallingEdgeLock.falling_two`, `Pulse.FallingEdgeLock.two_run`, `Pulse.FallingEdgeLock.rising_two` | agrees |
| `circuit2` | `pulse-falling-edge-lock--circuit2--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit2` | `pulse-falling-edge-lock--circuit2--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Pulse.LockLimiter

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `pulse-lock-limiter--circuit--four-schedule-rest` | 34 (for ever as 20 ticks) | `Pulse.LockLimiter.jammed_for_ever`, `Pulse.LockLimiter.four_jams`, `Pulse.LockLimiter.four_run` | agrees |
| `circuit` | `pulse-lock-limiter--circuit--schedule-take-12-rest` | 32 (for ever as 20 ticks) | `Pulse.LockLimiter.spent_for_ever`, `Pulse.LockLimiter.rising` | agrees |
| `circuit` | `pulse-lock-limiter--circuit--schedule` | 24 | `Pulse.LockLimiter.falling`, `Pulse.LockLimiter.long_run`, `Pulse.LockLimiter.rising` | agrees |
| `circuit` | `pulse-lock-limiter--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `pulse-lock-limiter--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `pulse-lock-limiter--circuit--six-schedule` | 18 (a bound number as 20) | `Pulse.LockLimiter.six`, `Pulse.LockLimiter.six_run` | agrees |
| `circuit` | `pulse-lock-limiter--circuit--two-schedule` | 10 (a bound number as 20) | `Pulse.LockLimiter.two`, `Pulse.LockLimiter.two_run` | agrees |

### Pulse.LockLimiterDelays

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `slow-delay` | `pulse-lock-limiter-delays--slow-delay--four-rest` | 34 (for ever as 20 ticks) | `Pulse.LockLimiterDelays.delay_jammed_for_ever`, `Pulse.LockLimiterDelays.dFour_run`, `Pulse.LockLimiterDelays.delay_four_jams` | agrees |
| `slow-delay` | `pulse-lock-limiter-delays--slow-delay--long` | 24 | `Pulse.LockLimiterDelays.dLong_run`, `Pulse.LockLimiterDelays.delay_long` | agrees |
| `slow-delay` | `pulse-lock-limiter-delays--slow-delay--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `slow-delay` | `pulse-lock-limiter-delays--slow-delay--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `slow-delay` | `pulse-lock-limiter-delays--slow-delay--six` | 18 (a bound number as 20) | `Pulse.LockLimiterDelays.dSix_run`, `Pulse.LockLimiterDelays.delay_six` | agrees |
| `slow-output` | `pulse-lock-limiter-delays--slow-output--four` | 14 (a bound number as 20) | `Pulse.LockLimiterDelays.oFour_run`, `Pulse.LockLimiterDelays.output_four` | agrees |
| `slow-output` | `pulse-lock-limiter-delays--slow-output--longer` | 28 | `Pulse.LockLimiterDelays.oLong_run`, `Pulse.LockLimiterDelays.output_long` | agrees |
| `slow-output` | `pulse-lock-limiter-delays--slow-output--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `slow-output` | `pulse-lock-limiter-delays--slow-output--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `slow-output` | `pulse-lock-limiter-delays--slow-output--six-rest` | 38 (for ever as 20 ticks) | `Pulse.LockLimiterDelays.output_jammed_for_ever`, `Pulse.LockLimiterDelays.oSix_run`, `Pulse.LockLimiterDelays.output_six_jams` | agrees |

### Pulse.Monostable

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit1` | `pulse-monostable--circuit1--schedule1` | 12 (a bound number as 20) | `Pulse.Monostable.one_run`, `Pulse.Monostable.release_one`, `Pulse.Monostable.pulse_one` | agrees |
| `circuit1` | `pulse-monostable--circuit1--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit1` | `pulse-monostable--circuit1--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit2` | `pulse-monostable--circuit2--schedule2` | 16 (a bound number as 20) | `Pulse.Monostable.release_two`, `Pulse.Monostable.two_run`, `Pulse.Monostable.pulse_two` | agrees |
| `circuit2` | `pulse-monostable--circuit2--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit2` | `pulse-monostable--circuit2--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit3` | `pulse-monostable--circuit3--schedule3` | 20 (a bound number as 20) | `Pulse.Monostable.release_three`, `Pulse.Monostable.three_run`, `Pulse.Monostable.pulse_three` | agrees |
| `circuit3` | `pulse-monostable--circuit3--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit3` | `pulse-monostable--circuit3--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit4` | `pulse-monostable--circuit4--schedule4-take-12-rest` | 32 (for ever as 20 ticks) | `Pulse.Monostable.waiting_for_ever`, `Pulse.Monostable.pulse_four` | agrees |
| `circuit4` | `pulse-monostable--circuit4--schedule4` | 24 | `Pulse.Monostable.four_run`, `Pulse.Monostable.release_four`, `Pulse.Monostable.pulse_four` | agrees |
| `circuit4` | `pulse-monostable--circuit4--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit4` | `pulse-monostable--circuit4--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Pulse.PistonLimiter

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `pulse-piston-limiter--circuit--four-schedule` | 18 (a bound number as 20) | `Pulse.PistonLimiter.four`, `Pulse.PistonLimiter.four_run` | agrees |
| `circuit` | `pulse-piston-limiter--circuit--schedule-take-14-rest` | 34 (for ever as 20 ticks) | `Pulse.PistonLimiter.spent_for_ever`, `Pulse.PistonLimiter.rising` | agrees |
| `circuit` | `pulse-piston-limiter--circuit--schedule` | 28 | `Pulse.PistonLimiter.falling`, `Pulse.PistonLimiter.long_run`, `Pulse.PistonLimiter.rising` | agrees |
| `circuit` | `pulse-piston-limiter--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `pulse-piston-limiter--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `pulse-piston-limiter--circuit--two-schedule-rest` | 36 (for ever as 20 ticks) | `Pulse.PistonLimiter.broken_for_ever`, `Pulse.PistonLimiter.two_breaks`, `Pulse.PistonLimiter.two_run` | agrees |

### Pulse.RepeaterExtender

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit1` | `pulse-repeater-extender--circuit1--schedule1` | 12 (a bound number as 20) | `Pulse.RepeaterExtender.extend_one`, `Pulse.RepeaterExtender.one_run` | agrees |
| `circuit1` | `pulse-repeater-extender--circuit1--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit1` | `pulse-repeater-extender--circuit1--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit2` | `pulse-repeater-extender--circuit2--gap-schedule` | 16 (a bound number as 20) | `Pulse.RepeaterExtender.gap_run`, `Pulse.RepeaterExtender.gap_two` | agrees |
| `circuit2` | `pulse-repeater-extender--circuit2--schedule2` | 20 (a bound number as 20) | `Pulse.RepeaterExtender.extend_two`, `Pulse.RepeaterExtender.two_run` | agrees |
| `circuit2` | `pulse-repeater-extender--circuit2--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit2` | `pulse-repeater-extender--circuit2--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Pulse.RepeaterStretch

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit1` | `pulse-repeater-stretch--circuit1--schedule1` | 5 (a bound number as 20) | `Pulse.RepeaterStretch.one_run`, `Pulse.RepeaterStretch.stretch_one` | agrees |
| `circuit1` | `pulse-repeater-stretch--circuit1--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit1` | `pulse-repeater-stretch--circuit1--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit2` | `pulse-repeater-stretch--circuit2--schedule2` | 9 (a bound number as 20) | `Pulse.RepeaterStretch.stretch_two`, `Pulse.RepeaterStretch.two_run` | agrees |
| `circuit2` | `pulse-repeater-stretch--circuit2--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit2` | `pulse-repeater-stretch--circuit2--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit3` | `pulse-repeater-stretch--circuit3--schedule3` | 13 (a bound number as 20) | `Pulse.RepeaterStretch.stretch_three`, `Pulse.RepeaterStretch.three_run` | agrees |
| `circuit3` | `pulse-repeater-stretch--circuit3--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit3` | `pulse-repeater-stretch--circuit3--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit4` | `pulse-repeater-stretch--circuit4--schedule-two` | 17 (a bound number as 20) | `Pulse.RepeaterStretch.fourTwo_run`, `Pulse.RepeaterStretch.stretch_four_of_two` | agrees |
| `circuit4` | `pulse-repeater-stretch--circuit4--schedule4` | 17 (a bound number as 20) | `Pulse.RepeaterStretch.four_run`, `Pulse.RepeaterStretch.stretch_four` | agrees |
| `circuit4` | `pulse-repeater-stretch--circuit4--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit4` | `pulse-repeater-stretch--circuit4--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Pulse.TorchFallingEdge

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `pulse-torch-falling-edge--circuit--schedule-take-8-rest` | 28 (for ever as 20 ticks) | `Pulse.TorchFallingEdge.on_for_ever`, `Pulse.TorchFallingEdge.rising_edge_no_pulse` | agrees |
| `circuit` | `pulse-torch-falling-edge--circuit--schedule` | 18 (a bound number as 20) | `Pulse.TorchFallingEdge.back_to_start`, `Pulse.TorchFallingEdge.falling_edge_pulse`, `Pulse.TorchFallingEdge.state_run` and 1 more | agrees |
| `circuit` | `pulse-torch-falling-edge--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `pulse-torch-falling-edge--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### RailMisc.ActivatorRailLine

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `rail-misc-activator-rail-line--circuit--rest` | 20 (for ever as 20 ticks) | `RailMisc.ActivatorRailLine.off_all_off` | agrees |
| `circuit` | `rail-misc-activator-rail-line--circuit--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `RailMisc.ActivatorRailLine.on_nine_stay_on` | agrees |
| `circuit` | `rail-misc-activator-rail-line--circuit--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `RailMisc.ActivatorRailLine.off_again`, `RailMisc.ActivatorRailLine.state_run`, `RailMisc.ActivatorRailLine.on_nine_on` | agrees |
| `circuit` | `rail-misc-activator-rail-line--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `rail-misc-activator-rail-line--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### RailMisc.Bell

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `rail-misc-bell--circuit--idle1` | 1 | `RailMisc.Bell.idle_is_silent` | agrees |
| `circuit` | `rail-misc-bell--circuit--schedule` | 8 | `RailMisc.Bell.state_run`, `RailMisc.Bell.use_rings_while_powered`, `RailMisc.Bell.second_rising_edge_rings` and 2 more | agrees |
| `circuit` | `rail-misc-bell--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `rail-misc-bell--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### RailMisc.DripleafReset

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `rail-misc-dripleaf-reset--circuit--rest` | 20 (for ever as 20 ticks) | `RailMisc.DripleafReset.tilted_stays` | agrees |
| `circuit` | `rail-misc-dripleaf-reset--circuit--schedule-rest` | 26 (for ever as 20 ticks) | `RailMisc.DripleafReset.level_afterwards`, `RailMisc.DripleafReset.state_run`, `RailMisc.DripleafReset.signal_resets` | agrees |
| `circuit` | `rail-misc-dripleaf-reset--circuit--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `RailMisc.DripleafReset.level_while_on` | agrees |
| `circuit` | `rail-misc-dripleaf-reset--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `rail-misc-dripleaf-reset--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### RailMisc.IdleSensors

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `rail-misc-idle-sensors--circuit--rest` | 20 (for ever as 20 ticks) | `RailMisc.IdleSensors.stay_off` | agrees |
| `circuit` | `rail-misc-idle-sensors--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `rail-misc-idle-sensors--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### RailMisc.LampAndBulb

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `rail-misc-lamp-and-bulb--circuit--schedule-rest` | 36 (for ever as 20 ticks) | `RailMisc.LampAndBulb.two_pulses_restore`, `RailMisc.LampAndBulb.state_run`, `RailMisc.LampAndBulb.second_rising_edge` and 2 more | agrees |
| `circuit` | `rail-misc-lamp-and-bulb--circuit--schedule-take-8-rest` | 28 (for ever as 20 ticks) | `RailMisc.LampAndBulb.one_pulse_is_remembered` | agrees |
| `circuit` | `rail-misc-lamp-and-bulb--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `rail-misc-lamp-and-bulb--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### RailMisc.MixedRailLine

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `rail-misc-mixed-rail-line--circuit--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `RailMisc.MixedRailLine.on_three_stay_on` | agrees |
| `circuit` | `rail-misc-mixed-rail-line--circuit--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `RailMisc.MixedRailLine.off_again`, `RailMisc.MixedRailLine.state_run`, `RailMisc.MixedRailLine.on_three_on` | agrees |
| `circuit` | `rail-misc-mixed-rail-line--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `rail-misc-mixed-rail-line--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### RailMisc.NoteBlock

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `rail-misc-note-block--circuit--schedule-rest` | 34 (for ever as 20 ticks) | `RailMisc.NoteBlock.covered_is_mute`, `RailMisc.NoteBlock.state_run`, `RailMisc.NoteBlock.use_tunes_and_plays` and 4 more | agrees |
| `circuit` | `rail-misc-note-block--circuit--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `RailMisc.NoteBlock.held_signal_is_silent` | agrees |
| `circuit` | `rail-misc-note-block--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `rail-misc-note-block--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### RailMisc.Openables

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `rail-misc-openables--circuit--by-hand` | 1 | `RailMisc.Openables.by_hand`, `RailMisc.Openables.handled_run` | agrees |
| `circuit` | `rail-misc-openables--circuit--on-and-off-rest` | 23 (for ever as 20 ticks) | `RailMisc.Openables.off_closes`, `RailMisc.Openables.toggled_run`, `RailMisc.Openables.on_opens` and 1 more | agrees |
| `circuit` | `rail-misc-openables--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `rail-misc-openables--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `rail-misc-openables--circuit--switch-on-rest` | 21 (for ever as 20 ticks) | `RailMisc.Openables.on_opens` | agrees |

### RailMisc.PlacedSensors

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `rail-misc-placed-sensors--circuit--input` | 1 (inputs without a game tick: one tick added) | `RailMisc.PlacedSensors.target_resets_on_place` | agrees |
| `circuit` | `rail-misc-placed-sensors--circuit--schedule-rest` | 35 (for ever as 20 ticks) | `RailMisc.PlacedSensors.off_afterwards`, `RailMisc.PlacedSensors.state_run`, `RailMisc.PlacedSensors.rod_pulse_length` and 1 more | agrees |
| `circuit` | `rail-misc-placed-sensors--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `rail-misc-placed-sensors--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### RailMisc.PoweredRailBothWays

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `rail-misc-powered-rail-both-ways--circuit--rest` | 20 (for ever as 20 ticks) | `RailMisc.PoweredRailBothWays.off_all_off` | agrees |
| `circuit` | `rail-misc-powered-rail-both-ways--circuit--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `RailMisc.PoweredRailBothWays.on_seventeen_stay_on` | agrees |
| `circuit` | `rail-misc-powered-rail-both-ways--circuit--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `RailMisc.PoweredRailBothWays.off_again`, `RailMisc.PoweredRailBothWays.state_run`, `RailMisc.PoweredRailBothWays.on_seventeen_on` | agrees |
| `circuit` | `rail-misc-powered-rail-both-ways--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `rail-misc-powered-rail-both-ways--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### RailMisc.PoweredRailLine

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `rail-misc-powered-rail-line--circuit--rest` | 20 (for ever as 20 ticks) | `RailMisc.PoweredRailLine.off_all_off` | agrees |
| `circuit` | `rail-misc-powered-rail-line--circuit--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `RailMisc.PoweredRailLine.on_nine_stay_on` | agrees |
| `circuit` | `rail-misc-powered-rail-line--circuit--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `RailMisc.PoweredRailLine.off_again`, `RailMisc.PoweredRailLine.state_run`, `RailMisc.PoweredRailLine.on_nine_on` | agrees |
| `circuit` | `rail-misc-powered-rail-line--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `rail-misc-powered-rail-line--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### RailMisc.PoweredRailSlope

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `rail-misc-powered-rail-slope--circuit--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `RailMisc.PoweredRailSlope.on_stay_on` | agrees |
| `circuit` | `rail-misc-powered-rail-slope--circuit--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `RailMisc.PoweredRailSlope.off_again`, `RailMisc.PoweredRailSlope.state_run`, `RailMisc.PoweredRailSlope.on_all_on` | agrees |
| `circuit` | `rail-misc-powered-rail-slope--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `rail-misc-powered-rail-slope--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### RailMisc.RailJunction

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `rail-misc-rail-junction--circuit--rest` | 20 (for ever as 20 ticks) | `RailMisc.RailJunction.off_south` | agrees |
| `circuit` | `rail-misc-rail-junction--circuit--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `RailMisc.RailJunction.on_stays_north` | agrees |
| `circuit` | `rail-misc-rail-junction--circuit--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `RailMisc.RailJunction.off_again`, `RailMisc.RailJunction.state_run`, `RailMisc.RailJunction.use_eq_set` and 1 more | agrees |
| `circuit` | `rail-misc-rail-junction--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `rail-misc-rail-junction--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `rail-misc-rail-junction--circuit--use-schedule-take-3-rest` | 23 (for ever as 20 ticks) | `RailMisc.RailJunction.used_off_again`, `RailMisc.RailJunction.used_run`, `RailMisc.RailJunction.use_eq_set` and 1 more | agrees |

### RailMisc.TargetRedirect

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `rail-misc-target-redirect--circuit--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `RailMisc.TargetRedirect.with_target_stays_on` | agrees |
| `circuit` | `rail-misc-target-redirect--circuit--schedule-take-12-rest` | 32 (for ever as 20 ticks) | `RailMisc.TargetRedirect.without_target_on`, `RailMisc.TargetRedirect.state_run`, `RailMisc.TargetRedirect.target_removed` and 2 more | agrees |
| `circuit` | `rail-misc-target-redirect--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `rail-misc-target-redirect--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### RailMisc.TripwireHooks

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `rail-misc-tripwire-hooks--circuit--schedule-rest` | 52 (for ever as 20 ticks) | `RailMisc.TripwireHooks.detached_stays`, `RailMisc.TripwireHooks.state_run`, `RailMisc.TripwireHooks.pulse_length` and 4 more | agrees |
| `circuit` | `rail-misc-tripwire-hooks--circuit--schedule-take-15-rest` | 35 (for ever as 20 ticks) | `RailMisc.TripwireHooks.attached_stays` | agrees |
| `circuit` | `rail-misc-tripwire-hooks--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `rail-misc-tripwire-hooks--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Wire.DiagonalCut

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `covered` | `wire-diagonal-cut--covered--schedule-take-2-rest` | 22 (for ever as 20 ticks) | `Wire.DiagonalCut.cut_for_ever`, `Wire.DiagonalCut.set_cuts_powered`, `Wire.DiagonalCut.cut` | agrees |
| `covered` | `wire-diagonal-cut--covered--schedule` | 11 | `Wire.DiagonalCut.ends_open`, `Wire.DiagonalCut.state_run`, `Wire.DiagonalCut.restored` | agrees |
| `covered` | `wire-diagonal-cut--covered--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `covered` | `wire-diagonal-cut--covered--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `covered-near` | `wire-diagonal-cut--covered-near--near-schedule` | 5 | `Wire.DiagonalCut.near_run`, `Wire.DiagonalCut.restored_near` | agrees |
| `covered-near` | `wire-diagonal-cut--covered-near--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `covered-near` | `wire-diagonal-cut--covered-near--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `open` | `wire-diagonal-cut--open--cover-on-schedule` | 8 | `Wire.DiagonalCut.set_cuts_powered`, `Wire.DiagonalCut.shutOn_run`, `Wire.DiagonalCut.free_run` and 1 more | agrees |
| `open` | `wire-diagonal-cut--open--cover-schedule` | 2 | `Wire.DiagonalCut.set_cuts`, `Wire.DiagonalCut.shut_run` | agrees |
| `open` | `wire-diagonal-cut--open--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `open` | `wire-diagonal-cut--open--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Wire.DotCross

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `wire-dot-cross--circuit--schedule-take-5-rest` | 25 (for ever as 20 ticks) | `Wire.DotCross.dot_for_ever`, `Wire.DotCross.cross_powers_four`, `Wire.DotCross.dot_powers_nothing` | agrees |
| `circuit` | `wire-dot-cross--circuit--schedule` | 9 | `Wire.DotCross.back_to_start`, `Wire.DotCross.state_run`, `Wire.DotCross.cross_powers_four` | agrees |
| `circuit` | `wire-dot-cross--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `wire-dot-cross--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `direct` | `wire-dot-cross--direct--schedule` | 9 | `Wire.DotCross.close_run`, `Wire.DotCross.direct_lamps` | agrees |
| `direct` | `wire-dot-cross--direct--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `direct` | `wire-dot-cross--direct--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Wire.DustIntoBlock

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `wire-dust-into-block--circuit--schedule-take-5-rest` | 25 (for ever as 20 ticks) | `Wire.DustIntoBlock.stays_on`, `Wire.DustIntoBlock.weak_on` | agrees |
| `circuit` | `wire-dust-into-block--circuit--schedule` | 11 | `Wire.DustIntoBlock.back_to_start`, `Wire.DustIntoBlock.state_run`, `Wire.DustIntoBlock.weak_off` | agrees |
| `circuit` | `wire-dust-into-block--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `wire-dust-into-block--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Wire.DustRange

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `wire-dust-range--circuit--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `Wire.DustRange.stays`, `Wire.DustRange.beyond_range`, `Wire.DustRange.state_run` and 2 more | agrees |
| `circuit` | `wire-dust-range--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `wire-dust-range--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Wire.DustRedirect

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `wire-dust-redirect--circuit--schedule-take-1-rest` | 21 (for ever as 20 ticks) | `Wire.DustRedirect.stays`, `Wire.DustRedirect.points` | agrees |
| `circuit` | `wire-dust-redirect--circuit--schedule` | 9 | `Wire.DustRedirect.back_to_start`, `Wire.DustRedirect.state_run`, `Wire.DustRedirect.off` | agrees |
| `circuit` | `wire-dust-redirect--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `wire-dust-redirect--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Wire.LeverOnBlock

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `wire-lever-on-block--circuit--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `Wire.LeverOnBlock.stays_on`, `Wire.LeverOnBlock.strong_on` | agrees |
| `circuit` | `wire-lever-on-block--circuit--schedule` | 10 | `Wire.LeverOnBlock.back_to_start`, `Wire.LeverOnBlock.state_run`, `Wire.LeverOnBlock.strong_off` | agrees |
| `circuit` | `wire-lever-on-block--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `wire-lever-on-block--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Wire.RepeaterChain

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `wire-repeater-chain--circuit--schedule-take-21-rest` | 41 (for ever as 20 ticks) | `Wire.RepeaterChain.on_for_ever` | agrees |
| `circuit` | `wire-repeater-chain--circuit--schedule` | 48 | `Wire.RepeaterChain.back_to_start`, `Wire.RepeaterChain.state_run`, `Wire.RepeaterChain.lamp_goes_dark` and 2 more | agrees |
| `circuit` | `wire-repeater-chain--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `wire-repeater-chain--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Wire.RepeaterIntoBlock

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `wire-repeater-into-block--circuit--schedule-take-3-rest` | 23 (for ever as 20 ticks) | `Wire.RepeaterIntoBlock.stays_on`, `Wire.RepeaterIntoBlock.strong_on` | agrees |
| `circuit` | `wire-repeater-into-block--circuit--schedule` | 12 | `Wire.RepeaterIntoBlock.back_to_start`, `Wire.RepeaterIntoBlock.state_run`, `Wire.RepeaterIntoBlock.strong_off` | agrees |
| `circuit` | `wire-repeater-into-block--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `wire-repeater-into-block--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Wire.SlabStaircase

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `glass` | `wire-slab-staircase--glass--schedule-take-5-rest` | 25 (for ever as 20 ticks) | `Wire.SlabStaircase.glass_not_down_for_ever`, `Wire.SlabStaircase.glass_not_down`, `Wire.SlabStaircase.glass_up` | agrees |
| `glass` | `wire-slab-staircase--glass--schedule` | 8 | `Wire.SlabStaircase.back_to_start`, `Wire.SlabStaircase.onGlass_run` | agrees |
| `glass` | `wire-slab-staircase--glass--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `glass` | `wire-slab-staircase--glass--settle-poke` | 30 (rest check) |  | agrees; at rest |
| `slabs` | `wire-slab-staircase--slabs--schedule-take-5-rest` | 25 (for ever as 20 ticks) | `Wire.SlabStaircase.slabs_not_down_for_ever`, `Wire.SlabStaircase.slabs_not_down`, `Wire.SlabStaircase.slabs_up` | agrees |
| `slabs` | `wire-slab-staircase--slabs--schedule` | 8 | `Wire.SlabStaircase.back_to_start`, `Wire.SlabStaircase.onSlabs_run` | agrees |
| `slabs` | `wire-slab-staircase--slabs--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `slabs` | `wire-slab-staircase--slabs--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Wire.TorchLadder

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `wire-torch-ladder--circuit--rest` | 20 (for ever as 20 ticks) | `Wire.TorchLadder.off_state` | agrees |
| `circuit` | `wire-torch-ladder--circuit--schedule-take-11-rest` | 31 (for ever as 20 ticks) | `Wire.TorchLadder.on_state`, `Wire.TorchLadder.descends` | agrees |
| `circuit` | `wire-torch-ladder--circuit--schedule` | 24 | `Wire.TorchLadder.back_to_start`, `Wire.TorchLadder.state_run`, `Wire.TorchLadder.descends_back` | agrees |
| `circuit` | `wire-torch-ladder--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `wire-torch-ladder--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Wire.TorchTower

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `wire-torch-tower--circuit--rest` | 20 (for ever as 20 ticks) | `Wire.TorchTower.off_state` | agrees |
| `circuit` | `wire-torch-tower--circuit--schedule-take-9-rest` | 29 (for ever as 20 ticks) | `Wire.TorchTower.on_state`, `Wire.TorchTower.climbs` | agrees |
| `circuit` | `wire-torch-tower--circuit--schedule` | 24 | `Wire.TorchTower.back_to_start`, `Wire.TorchTower.state_run`, `Wire.TorchTower.climbs_back` | agrees |
| `circuit` | `wire-torch-tower--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `wire-torch-tower--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

### Wire.TwoWayRepeater

| circuit (initial level) | scenario | ticks | theorems | server |
|---|---|---|---|---|
| `circuit` | `wire-two-way-repeater--circuit--schedule` | 48 | `Wire.TwoWayRepeater.both_ways`, `Wire.TwoWayRepeater.state_run` | agrees |
| `circuit` | `wire-two-way-repeater--circuit--settle-idle` | 30 (rest check) |  | agrees; at rest |
| `circuit` | `wire-two-way-repeater--circuit--settle-poke` | 30 (rest check) |  | agrees; at rest |

## Not exported

What the export left out (`NOT-EXPORTED.txt`): lemmas about a run from an arbitrary level,
which have no circuit, and the files that state no run (overviews, shared definitions,
layouts used by other files).

```
NO RUN in Redstone.Theorems.Analog.Common
NO RUN in Redstone.Theorems.Analog.Index
NO RUN in Redstone.Theorems.Arithmetic.Cell
NO RUN in Redstone.Theorems.Arithmetic.TwoBitAdder.Layout
NO RUN in Redstone.Theorems.Basics.Overview
NO RUN in Redstone.Theorems.Clock.Overview
NO RUN in Redstone.Theorems.ContainerSignal.Overview
NO RUN in Redstone.Theorems.Dropper.Basic
NO RUN in Redstone.Theorems.Hopper.Common
NO RUN in Redstone.Theorems.Hopper.CycleStamps
NO RUN in Redstone.Theorems.Hopper.TraceTicks
NO RUN in Redstone.Theorems.Logic.Overview
NO RUN in Redstone.Theorems.Memory.Index
NO RUN in Redstone.Theorems.Memory.Observe
NO RUN in Redstone.Theorems.Misc.Overview
NO RUN in Redstone.Theorems.Observer.Overview
NO RUN in Redstone.Theorems.PistonBasic.Cycle
NO RUN in Redstone.Theorems.PistonBasic.Overview
NO RUN in Redstone.Theorems.PistonDoor.Overview
NO RUN in Redstone.Theorems.PistonDoor.SemiSeamlessMinimum
NO RUN in Redstone.Theorems.PistonDoor3x3
NO RUN in Redstone.Theorems.PistonStructure.Overview
NO RUN in Redstone.Theorems.Pulse.Trace
NO RUN in Redstone.Theorems.RailMisc.Overview
NO RUN in Redstone.Theorems.Wire.Overview
SKIP Redstone.Frame.StableLamp.not_stableConjecture: a run with a bound variable that is not a Boolean, a number or in a Fin
SKIP Redstone.Theorems.Arithmetic.runSchedule_first_of_quiescent: a run with a bound variable that is not a Boolean, a number or in a Fin
SKIP Redstone.Theorems.ContainerSignal.ForeverItemSorter.one_sorted_whenever: the level level-shift-stamped-item-sorter-circuit-20-20 is not a raw load (game time 20) and not a checkpoint of a run
SKIP Redstone.Theorems.ContainerSignal.ForeverItemSorter.sorts_two_whenever: the level level-shift-stamped-item-sorter-circuit2-20-20 is not a raw load (game time 20) and not a checkpoint of a run
SKIP Redstone.Theorems.Hopper.count_steps_of_hoppersLocked: a run with a bound variable that is not a Boolean, a number or in a Fin
SKIP Redstone.Theorems.Hopper.enabled_steps_of_hoppersLocked: a run with a bound variable that is not a Boolean, a number or in a Fin
SKIP Redstone.Theorems.Hopper.periodic_of_commute: a run with a bound variable that is not a Boolean, a number or in a Fin
SKIP Redstone.Theorems.Hopper.slots_steps_of_hoppersLocked: a run with a bound variable that is not a Boolean, a number or in a Fin
SKIP Redstone.Theorems.Hopper.steps_commute: a run with a bound variable that is not a Boolean, a number or in a Fin
SKIP Redstone.Theorems.Misc.CombinationLock.later_of_quiescent: a run with a bound variable that is not a Boolean, a number or in a Fin
SKIP Redstone.Theorems.PistonBasic.CycleUpToRandom.blockAt: a run with a bound variable that is not a Boolean, a number or in a Fin
SKIP Redstone.Theorems.PistonBasic.CycleUpToRandom.overflow: a run with a bound variable that is not a Boolean, a number or in a Fin
```
