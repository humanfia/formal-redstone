import Redstone.Theorems.Memory.RSNorLatch
import Redstone.Theorems.Memory.RepeaterLatch
import Redstone.Theorems.Memory.DFlipFlop
import Redstone.Theorems.Memory.JKFlipFlop
import Redstone.Theorems.Memory.CopperBulbTFF
import Redstone.Theorems.Memory.PistonTFF
import Redstone.Theorems.Memory.TorchRepeaterTFF
import Redstone.Theorems.Memory.RippleCounter
import Redstone.Theorems.Memory.AnalogMemory
import Redstone.Theorems.Memory.PistonMemoryBit

/-!
# Memory: latches, flip-flops and a counter

The circuits that remember one bit, each in its own file, each with its state-transition
table proved for the real rules, game tick by game tick, from a level at rest, together with
`overflow = false`. One redstone tick is two game ticks. "The lever is used before game tick
`k`" means that the input is applied and then game tick `k` runs.

* `RSNorLatch`: two cross-coupled torches (the level of `Basics.RSLatch`). Every state against
  every input, also both inputs at once and the ways of releasing them.
* `RepeaterLatch`: a repeater locked from the side, the gated D latch. Transparent: `Q` follows
  `D` in two game ticks; locked: `Q` holds through every change of `D`, for ever.
* `DFlipFlop`: two repeater latches, master and slave. `Q := D` on the rising clock edge only,
  for the four `(Q, D)`; nothing on the falling edge or between edges.
* `JKFlipFlop`: the D flip-flop with `D = (J - Q) or (Q - K)` from two subtracting
  comparators. The eight rows `(J, K, Q)`: hold, set, reset, toggle.
* `CopperBulbTFF`: button, copper bulb, comparator. Each press toggles in the same game tick;
  the release does not.
* `PistonTFF`: observer, sticky piston, redstone block. Each pulse of two game ticks drops the
  block or fetches it back.
* `TorchRepeaterTFF`: the D flip-flop with `not Q` fed back through a torch. Each rising edge
  toggles; holding the input does not.
* `RippleCounter`: two copper-bulb flip-flops with a torch as the carry. 0, 1, 2, 3, 0 over
  four presses.
* `ForeverCopperBulbTFF`, `ForeverPistonTFF`, `ForeverTorchRepeaterTFF`,
  `ForeverRippleCounter` (not imported here): with the input of each of these four files
  repeated for ever, every pulse toggles and the counter counts modulo four, in every round
  (`toggles_for_ever`, `counts_for_ever`). One round of the input takes the level to itself,
  moved on in time (`round`), and a run with inputs commutes with the time shift
  (`ShiftInvariant.runSchedule_cycle` in `Redstone/Lemmas/ShiftInvariant.lean`). The piston
  flip-flop has this up to the state of the random number generator, which its piston
  advances.
* `AnalogMemory`: two comparators in a loop through two blocks and two pieces of dust, with a
  reset line at the side of the subtracting one. It holds every strength 0 to 15 for ever;
  the write lever stores 15; the reset empties it from every strength.
* `PistonMemoryBit`: two pistons facing each other with one block between them. A pulse on
  one piston moves the block to the other cell, where it stays for ever; the table of the two
  states against the two pulses.

`Observe.lean` has the readers the theorems use. The generic lemmas about the two components
that carry these circuits are in `Redstone/Lemmas/RepeaterLock.lean` (a locked repeater does
not tick and does not look at its input; when a repeater is locked) and
`Redstone/Lemmas/CopperBulb.lean` (the bulb's state machine and its one reaction).

All of it is evaluation by the kernel through `checkpoints`. Measured with each file on its
own: about 350 s of processor time for the ten files together (120 s of it for the 280
game ticks of `JKFlipFlop`, 40 to 50 s each for `RSNorLatch` and `DFlipFlop`, 60 s for the sixteen
resets of `AnalogMemory`, 7 s for `PistonMemoryBit`), and a peak of 3.4 GB for `RSNorLatch`,
whose dust line switches off several times; every other file stays under 2.7 GB. No file is
heavy in the sense of `Redstone/Proof/README.md`; `RSNorLatch` is put at the end of the chain
of heavy files all the same. The model was not changed.

## Designs that differ from the ones usually named

Three of the circuits above have the state table of the classic circuit and another build.
The T flip-flop (`TorchRepeaterTFF`) and the JK flip-flop (`JKFlipFlop`) are the repeater D
flip-flop with one torch or two comparators in front of it, not the designs made of torches
only; the RS-NOR latch (`RSNorLatch`) is the one with a line of dust between the torches, not
the compact one; and the analog memory cell (`AnalogMemory`) is the loop of two comparators,
not a single comparator. What is missing is listed next.

## Not yet proved

* **The compact RS-NOR latch without a line of dust.** No layout with two torches and at most
  two pieces of dust was found here; that is all that is known. One candidate was evaluated
  (torch under block `A`, dust on block `B` next to `A`) and is not a latch: dust on a block
  is powered by any strongly powered block next to it, so the set lever lights the dust on
  `B` directly. No other layout was evaluated. The latch that is proved is the one with the
  dust line.
* **Writing a strength other than 15 into the analog memory cell.** `AnalogMemory` proves
  hold and reset for every strength from the level loaded with that strength, and reaches
  only 15 from the empty cell. An input line that brings a strength `s` to the cell (a lever
  and `15 - s` pieces of dust) was not built: the line switches off after every write, at
  the cost of a dust line in "What it costs".
* **The two-piston T flip-flop.** Two sticky pistons facing each other with a block between
  them, driven by one pulse, do not toggle in the model unless the pulse is as short as the
  observer's, and then one piston suffices (`PistonTFF`). A canonical two-piston layout with
  its wiring (the input line reaches both pistons through dust, and the block's position
  selects which one fires) was not built here; it needs a dust line of five or more that
  switches off at every pulse, about eight seconds of kernel time per pulse.
* **The T and JK flip-flops made of torches only.** The classic designs are five or more
  NOR gates joined by dust lines; every edge switches several lines off, at seven to fourteen
  seconds and three to five gigabytes each (`Redstone/Proof/README.md`, "What it costs"),
  which is beyond the budget of this directory. The flip-flops proved here have the same
  tables and are built from repeater latches, one torch or two comparators, and at most two
  pieces of dust.
* **The dropper and hopper T flip-flop** reads containers with a comparator and belongs to
  the directory of the container circuits.
* **For ever, across inputs, for every timing and for the other circuits.** The statements
  for ever of the T flip-flops and of the counter are for the schedule of their files (an
  input every 16, 28 or 12 game ticks), not for every timing of the input. For the latches,
  the D and JK flip-flops, the analog memory and the piston memory bit every "for ever" is
  between two inputs, by quiescence, with `back_to_start` (`release_set_first` in
  `RSNorLatch`) saying that the blocks and block entities return; the step that gives the
  flip-flops their statement for a periodic input is not taken for them.
-/
