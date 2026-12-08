import Redstone.Props.Proof.Circuit

/-!
# Transmission: dust, repeaters and torches carrying a signal: overview

The theorems of this directory are about carrying a signal from one place to another: how far
dust reaches, what it powers, how a block passes power on, and the vertical lines. Each file is
one layout; every theorem is about the real `rules` and depends on the standard axioms only,
and every theorem about a run states `overflow = false` for it. One redstone tick is two game
ticks; all times below are game ticks.

* `DustRange`: lever, sixteen pieces of dust, repeater. Proved: powers 15 down to 1 in the game
  tick of the lever, the sixteenth piece stays at 0; the repeater renews the signal to 15 one
  redstone tick later; for ever.
* `DustRedirect`: a line of dust past a stone block and a target block, five lamps. Proved: dust
  powers the block under it and the block it points into, not a block it runs past; it turns
  to the target, which is then powered.
* `DotCross`: one piece of dust as a cross and as a dot, four lamps around it. Proved: a cross
  powers the four blocks around it, a dot none; each click changes it, for ever; also with the
  lamps directly next to the dust.
* `DiagonalCut`: dust up a step, and the same step with a block on top of the lower piece.
  Proved: the block cuts the connection (the upper dust stays at 0, for ever); destroying or
  setting the block joins or cuts it in that game tick.
* `SlabStaircase`: dust on a staircase of top slabs and of glass. Proved: the signal goes up
  (15, 14, 13, 12) and not down (the lower pieces stay at 0, for ever).
* `LeverOnBlock`, `RepeaterIntoBlock`: strong power. Proved: the block powers the dust next to
  it (power 15), the lamp and the repeater.
* `DustIntoBlock`: weak power. Proved: the block lights the lamp, switches the repeater and the
  piston, and the dust on its far side stays at 0, for ever.
* `RepeaterChain`: four repeaters with the delays 1 to 4 and a lamp. Proved: the delays add up,
  20 game ticks on both edges; the lamp is dark four game ticks after its repeater.
* `TorchTower`: four torches stacked on blocks. Proved: the signal goes up one redstone tick
  per torch, inverted at each; both states at rest for ever.
* `TorchLadder`: three torches on the sides of blocks. Proved: the signal goes down two blocks
  per torch, one redstone tick each; both states at rest for ever.
* `TwoWayRepeater`: the wiki's comparison two-way repeater (two comparators and two
  repeaters between two lines of dust). Proved: a signal from either end reaches the other at
  power 12, the comparator and repeater of the other direction stay off (no feedback), and the
  line is dark again after the input goes off.

The generic lemmas are in `Redstone/Props/Lemmas/Dust.lean` (dust takes the most of its sources less
one, a covered step cuts, dust does not read dust as a source),
`Redstone/Props/Lemmas/Conduction.lean` (strong and weak power),
`Redstone/Props/Lemmas/Repeater.lean` and `Redstone/Props/Lemmas/Torch.lean`.

## Not yet proved

* **A line of dust of any length.** `DustRange` is the line of fifteen; that a line of `n`
  pieces takes the powers `15, 14, …` for every `n`, and that a repeater every fifteen blocks
  carries a signal any distance, need an induction over levels, which the foundation does not
  have (`Redstone/Props/Proof/README.md`, "What is not here"). Switching a long line off is proved
  only for the line of `Redstone/Props/Theorems/Basics/DustDecay.lean`.
* **The two-way repeater**: only the comparison layout is proved (`TwoWayRepeater`), one input
  at a time; its reset time (both ends driven, then one released) and the piston-based
  two-way repeaters are not built (`Redstone/Props/Theorems/Misc/Overview.lean`).
* **Instant wire**: the piston instant wire is proved in
  `Redstone/Props/Theorems/PistonBasic/InstantWire.lean`; the piston layouts that move a block
  within one game tick are in `Redstone/Props/Theorems/PistonStructure/ZeroTick.lean`.
* **Vertical lines with observers** are in `Redstone/Props/Theorems/Observer` (`VerticalChain`).
  Scaffolding, glowstone and slab towers that carry dust upwards on blocks that are not
  conductors are proved for one staircase (`SlabStaircase`); the spiral staircase and the
  "ladder" of transparent blocks are not built.
* **Dust on and under every kind of block**: only stone, smooth stone slabs, glass, lamps and
  the target block are used here. Which blocks cut dust and which conduct is a property of the
  block's shape (`Redstone/Props/Lemmas/Conduction.lean` has it per block); not every block has a
  theorem about a layout.
* **Wires with an entity on them** (a pressure plate, a tripwire) need an entity; entity
  motion is `Float`.
-/
