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
import Redstone.Theorems.Memory.RSNorCompact
import Redstone.Theorems.Memory.Counter3
import Redstone.Theorems.Memory.AnalogMemoryWrite
import Redstone.Theorems.Memory.TwoPistonTFF
import Redstone.Theorems.Memory.ShiftRegister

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

* `RSNorCompact`: two torches, each read by a repeater that points into the block of the other:
  the latch without dust. The transition table for pulses of ten game ticks; and what happens
  when it is not given the time: both levers released together, or a set pulse of four game
  ticks, start an oscillation in which the torches burn out.
* `Counter3`: three copper-bulb flip-flops with two torches as the carries. 0 to 7 and back to
  0 over eight presses; the carry through all three bits.
* `AnalogMemoryWrite`: the cell of `AnalogMemory` with a gated input line (a cake, a
  subtracting comparator, and a torch and a repeater that close it). The strengths 14 and 8
  are written and held with the line closed; a signal of 6 does not overwrite the stored 8.

* `TwoPistonTFF`: two pistons facing each other across two cells, one block, and one input
  that is sent into both cells: only the cell with the block passes it on, to the piston behind
  the block. Every rising edge moves the block to the other cell, however long the input stays
  on; pulses of two game ticks toggle too.

* `ShiftRegister`: three D flip-flops of `DFlipFlop` in a row on one clock, the clock carried
  from stage to stage by a chain of repeaters; no dust. Six pulses shift `D = 1, 0, 1, 1, 1, 0`
  in: the state after each pulse, that the stages hold the old state six game ticks after the
  rising edge and the new one eleven after it, that a falling edge moves nothing, and the last
  state for ever.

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
of heavy files all the same. The model was not changed. The three files added later
(`RSNorCompact`, `Counter3`, `AnalogMemoryWrite`) are not in these numbers: measured the same
way they take about 200 s more (113 s for the 660 game ticks of `RSNorCompact`, 47 s for
`Counter3`, 40 s for `AnalogMemoryWrite`) and stay under 2.3 GB. `ShiftRegister`, added after
them, takes 54 s of processor time (41 s of it in the kernel, for 184 game ticks) and 1.5 GB.

## Designs that differ from the ones usually named

Several of the circuits above have the state table of the classic circuit and another build.
The T flip-flop (`TorchRepeaterTFF`) and the JK flip-flop (`JKFlipFlop`) are the repeater D
flip-flop with one torch or two comparators in front of it, not the designs made of torches
only; the RS-NOR latch (`RSNorLatch`) is the one with a line of dust between the torches, not
the compact one, and the compact one (`RSNorCompact`) has two repeaters where a layout of two
torches would need dust; and the analog memory cell (`AnalogMemory`) is the loop of two
comparators, not a single comparator. What is missing is listed next.

## Not yet proved

* **A compact RS-NOR latch of two torches and nothing else.** There is none: a torch powers
  only the block above it, so two torches cannot power each other's blocks, and in a layout of
  two blocks the two pieces of dust that would carry the signals lie side by side and join
  (`RSNorCompact`, where the two repeaters stand in their place, has the argument). A compact
  layout with dust on two levels was not looked for.
* **Writing every strength into the analog memory cell.** `AnalogMemoryWrite` writes 14 and 8
  through an input line whose source is a cake; the other strengths through that line are not
  proved (15 is written with a lever in `AnalogMemory`). An input line of a lever and
  `15 - s` pieces of dust was not built: the line switches off after every write, at the cost
  of a dust line in "What it costs".
* **The two-piston T flip-flop in other layouts, and under outside updates.** `TwoPistonTFF`
  is one layout, this directory's own, in which the block's position selects the piston that
  fires. While the input stays on, the piston on the side the block has arrived at is powered
  without extending, because no block update reaches it; what a block update from outside
  the circuit does in that state is not proved (it would push the block back). Two *sticky*
  pistons facing each other with a block between them, driven by one pulse, do not toggle in
  the model unless the pulse is as short as the observer's, and then one piston suffices
  (`PistonTFF`).
* **The T and JK flip-flops made of torches only.** Still not built. The obstacle is the
  wiring, not one evaluation: a torch strongly powers only the block above it, so without dust
  the block of a NOR gate takes at most one torch as an input (the one under it; several
  torches may stand on that block, so fan-out is not the limit). An edge-triggered flip-flop of
  NOR gates needs gates of fan-in two and three (six torches for the three-latch D flip-flop
  with its output fed back, nine for master and slave, three more for J and K), so most of its
  thirteen to seventeen connections are lines of dust.
  Each edge switches most of them. By `docs/theorem-build-times.md` a line of four pieces of
  dust that goes off costs about 5 s of kernel time (`Clock/TorchRing3`), so with ten such
  lines an edge is close to a minute and a table of eight edges several minutes, and only if
  every line stays that short. No layout that keeps them that short has been found or
  searched for systematically. The flip-flops proved
  here have the same tables and are built from repeater latches, one torch or two
  comparators, and at most two pieces of dust; `Redstone/Theorems/Pulse/TorchFallingEdge.lean`
  is an edge detector made of torches only.
* **A RAM or register file of two words of two bits** (write enable, address, read). Not
  built. Four repeater latches suffice for the store, and a latch is locked from either side,
  so "locked unless `WE` and the address match" is an OR of two lock repeaters per latch, one
  reading the address (a lever, or a torch on the lever's block for the other word) and one
  reading `not WE`. The two latches of one word, one per bit, can share the address source
  when they stand on both sides of it; but then the four `not WE` lock repeaters stand two by
  two at opposite ends of the row, eight blocks apart, and joining them is a line of about
  twenty pieces of dust with a repeater in it, switched twice for every write; with the read
  multiplexer (two subtracting comparators per bit) the layout was not finished.
* **A counter of more than three bits, and a press while the carry is on its way.** `Counter3`
  waits 22 game ticks between presses: the 20 game ticks of the button and two more for the
  level to come to rest.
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
