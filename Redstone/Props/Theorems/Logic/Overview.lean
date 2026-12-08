/-!
# Logic gates: what is proved, and what is not yet

The files of this directory prove the logic gates that redstone builds are made of, one gate
per file, with levers as inputs and a torch or a piece of dust as the output. The generic facts
about the two components they are made of are in `Redstone/Props/Lemmas/Torch.lean` and
`Redstone/Props/Lemmas/Lever.lean`.

| File | Gate | Output | Settles after (game ticks) |
|---|---|---|---|
| `NotSide.lean` | NOT, torch on the side of the block | dust, 15 or 0 | 2 |
| `NotTop.lean` | NOT, torch on top of the block | dust, 15 or 0 | 2 |
| `Or.lean` | OR, two lines of dust that merge | dust, 13 or 0 | 1 |
| `Nor.lean` | NOR, two levers on one block and a torch | dust, 15 or 0 | 2 |
| `And.lean` | AND, three torches | torch | 4 |
| `Nand.lean` | NAND, the AND gate without its last torch | dust, 15 or 0 | 2 |
| `Implies.lean` | IMPLIES, an inverted input merged with a plain one | dust, 14 or 0 | 2 |
| `Xor.lean` | XOR, five torches | torch | 6 |
| `Xnor.lean` | XNOR, the XOR gate without its last torch | dust, 15 or 14 or 0 | 4 |
| `XorComparator.lean` | XOR, two comparators that subtract | dust, 13 or 0 | 2 |
| `Mux.lean` | 2:1 multiplexer, two AND gates and a merge | dust, 15 or 0 | 4 |
| `And3.lean` | AND of three inputs, four torches | torch | 4 |
| `Or3.lean` | OR of three inputs, dust | dust, 14 or 13 or 0 | 1 |
| `Majority3.lean` | majority of three inputs, four torches | torch | 4 |
| `XnorInverter.lean` | XNOR, the XOR gate with a repeater and an inverter behind it | torch | 10 |
| `PistonAnd.lean` | AND, a piston that moves a block into the line | lamp | 6 |
| `PistonXor.lean` | XOR, two pistons that each take a block out of the other input's line | lamp | 12 |

`SimultaneousAnd.lean` and `SimultaneousXor.lean` are not new gates: they are the gates of
`And.lean` and `Xor.lean` with both levers used before the same game tick. `Majority3Others.lean`
is the gate of `Majority3.lean` with the sixteen switches of one lever that its round does not
make.

"Settles after" is the largest number in the last column of the table in the file: the output
is final that many game ticks after the lever, where 1 means in the game tick of the lever
itself. One redstone tick is two game ticks.

## What every file proves

* `circuit_quiescent`: the level as built, with all levers off, is at rest.
* `truth_table`: for **every** combination of the inputs there is a level at rest (`settled`)
  in which the levers are in that state, and from which the output has the value of the gate
  for ever, with the model within its bounds. The level of a combination is the one the circuit
  reaches from the level as built when the levers are switched one at a time. "For ever" is
  `Rules.steps_of_quiescent`: the level is at rest, so no number of game ticks changes it.
* One theorem for each switch of a lever (`a_on_from_00`, ...): the output after every game
  tick from the lever to the next lever, starting from the level at rest of the combination
  before. These are the delays; an output that changes and changes back in between would show
  here.
* `back_to_start`: after the round the blocks are those the circuit was built with.
* For the gates with two inputs, a second round with the levers in the other order, so that all
  eight switches of one lever are covered, and `reverse_agrees`: the blocks reached for a
  combination do not depend on the order, and the level is at rest there.
* For the gates with three inputs (`Mux.lean`, `And3.lean`, `Or3.lean`), a second round of
  sixteen switches, so that all 24 switches of one lever are covered (each lever on and off,
  for each state of the other two), and `others_agrees`, which says the same of that round.

So "Settles after" in the table above is the largest delay over **all** switches of one lever
from a level at rest.

Of the gates added later, `XnorInverter.lean` has less: the truth table, the output after every
game tick of one round, and `back_to_start`, for one order of the levers (four of the eight
switches of one lever), and the number in the table is the largest delay over those.
`Majority3.lean` has one round of eight switches and `Majority3Others.lean` the other sixteen,
with `all_switches` saying that the two rounds make all 24, and `others_agrees` that they reach
the same levels. `PistonAnd.lean` and `PistonXor.lean` have both orders.

## Both levers in the same game tick

`SimultaneousAnd.lean` and `SimultaneousXor.lean` use both levers before one game tick: both
on, both off, and a swap (one on, the other off). After each such step the gate is at rest in
the very blocks that one lever at a time reaches for the same inputs. For the AND gate the
output never shows anything but the old and the new value, and the order of the two inputs
within the game tick makes no difference to the output after any game tick of the run, nor to
the blocks at its end. **The XOR gate makes a
pulse when both levers go on together**: the output is 0 before and after, and the torch is
lit for two game ticks in between (`SimultaneousXor.trace`), because the torch for "neither"
goes out two game ticks before the torch for "both" is lit. Both off together, and the swaps,
make no pulse.

**The piston XOR makes a longer one**: with both levers on together the lamp of `PistonXor.lean`
is lit for eleven game ticks (`PistonXor.both_at_once`), until the two pistons, eight game ticks
of repeaters away, have taken both blocks out of the lines.

## The multiplexer glitches

With both inputs on, the output of `Mux.lean` is 15 whichever input is selected, but switching
the select lever on takes the output to 0 for two game ticks (`Mux.s_on_from_110`: the output
after the five game ticks that follow the lever is 15, 0, 0, 15, 15). The torch of `B ∧ ¬S`
goes out 2 game ticks after the lever and the torch of `A ∧ S` is lit after 4. Switching the
lever off has no gap (`Mux.s_off_from_111`). This is the static hazard of the gate, stated as a
theorem; the layout has no third product to cover it.

## What it costs

Each file checked on its own on a compute node (`lean` on the file, imports included), with the
peak resident memory. The first thirteen files of the table below are about 410 s in all,
the five added later about 170 s, the last two about 110 s. No file is heavy in the sense of
`Redstone/Props/Proof/README.md` (none needs 4 GB), so none is in the chain of heavy files. The time
goes where the dust is: the gates of torches alone take 8 to 14 s, a few pieces of dust that
change in every round cost more than all the torches.

| File | Time | Peak memory |
|---|---|---|
| `NotSide.lean`, `NotTop.lean` | 8 s each | 1.4 GB |
| `Nor.lean`, `Nand.lean`, `And.lean` | 11 to 14 s each | 1.4 to 1.5 GB |
| `Implies.lean` | 17 s | 2.1 GB |
| `Or.lean` | 24 to 31 s | 2.9 GB |
| `And3.lean` | 31 s | 1.5 GB |
| `Or3.lean` | 46 s | 3.0 GB |
| `Xnor.lean`, `Xor.lean` | 44 s, 48 s | 2.5 to 2.6 GB |
| `Mux.lean` | 69 s | 2.5 GB |
| `XorComparator.lean` | 75 s | 3.4 GB |
| `PistonAnd.lean` | 18 s | 1.5 GB |
| `SimultaneousAnd.lean` | 26 s | 1.6 GB |
| `Majority3.lean` | 32 s | 1.7 GB |
| `XnorInverter.lean` | 42 s | 2.5 GB |
| `SimultaneousXor.lean` | 54 s | 3.5 GB |
| `Majority3Others.lean` | 48 s | 1.7 GB |
| `PistonXor.lean` | 59 s | 1.9 GB |

The times of the three gates with three inputs are those of the build of the whole repository
(files side by side), where the other files take what they take alone; with one round they
were 14, 19 and 23 s.

The comparator gate was first written with its two outputs joined by eleven pieces of dust
around the square, on the floor: 4.8 GB and several times the time. The bridge of five pieces
over the top is what the file has now.

## Not yet proved

* **Switches of several levers in the same game tick for the other gates**, and switches that
  arrive before the gate has settled. `SimultaneousAnd.lean` and `SimultaneousXor.lean` have
  the two-lever switches of those two gates from a level at rest; every other theorem here
  starts from a level at rest and switches one lever.
* **The majority gate in another layout.** `Majority3.lean` and `Majority3Others.lean` prove
  all 24 switches of one lever. The layout is that file's own (three NOR gates into a fourth);
  the two-products-more-than-`Mux.lean` layout that this list used to name was not built.
* **XNOR as XOR with an inverter and nothing else behind it.** `XnorInverter.lean` has a
  repeater between the XOR torch and the inverter block, where the usual build has a piece of
  dust: a torch does not power a block beside it.
* **The multiplexer made of two locked repeaters.** Not built. A locked repeater keeps the
  state it had when the lock came, so two repeaters locked by the select line and its inverse
  hold their inputs rather than switch them off; `Redstone/Props/Theorems/Memory/RepeaterLatch.lean`
  proves that behaviour for one repeater. The gate here is the one made of torches.
* **The piston XOR with wires of dust.** `PistonXor.lean` leads each input to the other
  input's piston through four repeaters. The same gate with five pieces of dust in their place
  was evaluated (it is faster, and its pulse for both levers together is four game ticks), but
  checking it took 5.6 GB, so it is not a file here.
* **A gate as a component.** The theorems are about these complete levels. There is no frame
  rule yet that would let a gate proved here stand inside a larger circuit
  (`Redstone/Props/Proof/README.md`, "What is not here").
-/
