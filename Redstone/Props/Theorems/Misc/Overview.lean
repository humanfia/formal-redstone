module

/-!
# Miscellaneous circuits: what is proved, and what is not

The theorems of this directory are about circuits of the community's catalogues that are not
gates, memories, clocks or pulse shapers: circuits that order signals in time, hold a secret,
or turn items into a delay. Each file has one circuit, loaded raw, with its layout and its
statements in its module docstring, and says whether the layout is a catalogue's design or the
file's own. All statements are about the real rules of the game (`Redstone.rules`), game tick
by game tick, and every theorem about a run states `overflow = false` for the levels it
reads; an output that is off is stated by the block itself (a dark lamp *is*
`.redstoneLamp ⟨false⟩`), so that it cannot hold for a missing block.

| File | Circuit | What is proved |
|---|---|---|
| `ABBA` | the Minecraft Wiki's "Horizontal Wall ABBA", two outputs | on in the order A (game tick 4), B (6); off in the order B (26), A (28); back to its initial blocks and at rest |
| `Sequencer` | repeaters of delay 1 to 4, a stone block after each, a lamp beside each block | the lamps light after game ticks 2, 6, 12, 20 and go dark after 32, 36, 42, 50; the level then has its initial blocks and is at rest (reset) |
| `CombinationLock` | three levers into one comparator in comparison mode (rear 14, sides 15) | the full truth table from rest: the lamp lights (after game tick 4) for `A` on, `B` off, `C` on only, and for each of the seven other settings it is dark after every game tick of the run; the lamp then stays as it is for ever |
| `HopperDelayLine` | a dropper, five hoppers in a line, a chest read by a comparator | seven game ticks per hopper; the lamp lights 41 game ticks after the lever; the item is in exactly one place at a time; the lamp stays lit for ever (`Level.QuiescentBE`) |

Circuits of the same kind that live in the directory of the component they are built on:

* `Wire/TwoWayRepeater.lean`: the Minecraft Wiki's "Comparison Two-Way Repeater"; a signal
  from either end reaches the other and does not come back.
* `PistonBasic/InstantWire.lean`: five chained piston repeaters with blocks of redstone; the
  rising edge takes three game ticks per stage, the falling edge crosses the fifteen blocks in
  one game tick.
* `Observer/PulseMultiplier.lean`: three observers branching off an observer chain into one
  block; three pulses out for every change of the input.
* `Dropper/Randomizer.lean`: the Minecraft Wiki's "Analog 2-RNG", a dropper with a stick and a
  shovel read through a hopper by a comparator; which item each of four pulses picks, for the
  generator of seed 0.

## Not yet proved

* **The other ABBA layouts of the wiki** (ceiling, floor, lock ABBA) and ABBA circuits with
  more than two outputs. The wall layout repeats one block of three cells per output; a longer
  one is a longer level, not a variable of a theorem (there is no frame rule:
  `Redstone/Props/Proof/Translate.lean`).
* **A combination lock that is changed while set.** `CombinationLock` sets the levers from
  rest; that a lock already open closes when one lever is changed, and that the outputs never
  flash during a walk through the settings, is not stated. Locks with four or more levers,
  and locks whose code is entered in sequence (with a memory), are not built.
* **A sequencer that runs by itself** (a clock driving a ring of outputs), and one that stops
  and resets on a second input: `Sequencer` follows a lever.
* **Hopper delay lines that reset themselves** (the item comes back to the dropper) and the
  item elevators: `HopperDelayLine` is one-shot. Hopper clocks are in `ContainerSignal`.
* **The two-way repeater's reset time** (both ends driven at once), the instant two-way
  repeaters with pistons, and the insta-drop and dust-cut instant repeaters of the wiki.
* **Randomizers for an unknown state of the generator.** `Dropper/Randomizer` is an instance
  for one state; what holds for every state (one item moves per rising edge) is in
  `Redstone/Props/Lemmas/Dropper.lean` for one filled slot only.
-/
