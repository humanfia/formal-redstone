import Redstone.Props.Proof.Circuit

/-!
# Pistons that move structures, and the order of block events: overview

The theorems of this directory are about what a piston moves (slime and honey structures, the
push limit), about the order in which pistons act within one game tick, and about the flying
machine. Each file is one layout; every theorem is about the real `rules` and depends on the
standard axioms only, and every theorem about a run states `overflow = false` for it. The
single piston that pushes or pulls one block is in `Redstone/Props/Theorems/PistonBasic` and
`Basics/StickyPiston.lean`.

* `SlimeStructure`: a piston pushes a 2×2 wall of slime blocks. Proved: the wall moves as one
  piece with the blocks stuck to it; glazed terracotta and obsidian next to it stay.
* `StickyPull`: the same wall in front of a sticky piston. Proved: the piston pulls the whole
  structure back.
* `HoneyStructure`: a column of honey blocks. Proved: honey takes stuck blocks along like slime;
  a slime block beside it stays (honey and slime do not stick to each other).
* `SlimeHoney`: a slime block and a honey block side by side on two pistons. Proved: each moves
  without the other.
* `PushLimit`: a slime block with a stone block on each free side and a line of stone. Proved:
  the push limit of twelve blocks counts the blocks the slime drags along; one block more and
  the piston does not extend.
* `BlockEventOrder`: two pistons at right angles facing one cell, one lever. Proved: the piston
  whose block event comes first wins, and which one that is depends on the direction (the order
  in which the lever tells its neighbours).
* `DustEventOrder`: the same with one piece of dust. Proved: the winner depends on where the
  circuit stands (the hash order of the dust's updates): locational behaviour.
* `ZeroTick`: a sticky piston powered and unpowered within one game tick. Proved: whether it
  moves its block depends on the order of the two block events.
* `FlyingMachine`, `FlyingMachineWest`: the two-way flying machine of two observers, two slime
  blocks and two sticky pistons. Proved: two cycles, game tick by game tick, east and west; the
  machine one block further after each cycle (`glides`).
* `FlyingMachineStop`: the same machine with obsidian three cells ahead. Proved: two strokes,
  then it stops for good.

The generic lemmas are in `Redstone/Props/Lemmas/Piston.lean` and
`Redstone/Props/Lemmas/PistonMotion.lean`.

## Not yet proved

* **A flying machine that flies for ever**, or a structure moved by any number of strokes. It
  follows from `glides` only if a game tick commutes with the translation of a level by one
  block on these levels (`Rules.blockAt_glide_for_ever`); that commutation is not proved for
  any block, and for pistons it is not a matter of course: the model updates the blocks a
  piston moves in the order of the game's `HashMap`, which depends on where they are
  (`Redstone/Props/Proof/Translate.lean`). The two directions of the machine are two evaluations;
  that the half turn is a symmetry of the rules is not proved either.
* **The stop at an obstacle at any distance**, or in the middle of a stroke
  (`FlyingMachineStop` has the obsidian at one distance).
* **Other flying machines and engines** (one-way machines, the tunnel bores and world eaters
  that also break blocks, which needs drops, an entity) are not built.
* **A block moved and returned within one game tick** (a piston 0-ticked twice), and a 0-tick
  generator that repeats: the model computes them; they are not stated.
* **What a moving structure does to entities** (slime bouncing, honey slowing, carrying a
  player): the model has no entities on moving blocks, and entity motion is `Float`.
* **Every piston push in general**: the push limit and the stickiness rules are proved for the
  layouts here; the generic lemmas of `Redstone/Props/Lemmas/Piston.lean` cover one game tick of a
  piston and name what they leave out.
-/
