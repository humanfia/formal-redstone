import Redstone.Props.Proof.Circuit

/-!
# Doors: openable blocks and piston doors: overview

The theorems of this directory are about entrances: doors, trapdoors and fence gates switched
by redstone, and piston doors that open a doorway in a wall. Each file is one layout; every
theorem is about the real `rules` and depends on the standard axioms only, and every theorem
about a run states `overflow = false` for it. The piston doors are stated with
`Redstone/Defs/Spec/PistonDoor.lean` (`Works`: closed and at rest; opened by the lever, at
rest with nothing left in the doorway; closed again, at rest with the blocks of the start),
which also defines the volume of a door and `minVolume`.

* `LeverDoors`: lever, iron door, iron trapdoor, fence gate. Proved: all three open and close
  in the game tick of the lever.
* `ButtonDoors`: a stone button with the three openables around its block. Proved: all three
  open for the 20 game ticks of the button.
* `DoubleDoor`: two iron doors with opposite hinges on one line of dust. Proved: both wings open
  and close together.
* `Airlock`: two iron doors and a NOT gate. Proved: one door is open exactly when the other is
  closed, and a repeater keeps them from being open together while they switch.
* `Simple2x2`: four sticky pistons beside a 2×2 doorway. Proved: `Works`, the opening and
  closing times, a bound on the volume.
* `Jeb2x2`: the 2×2 flush door of twelve sticky pistons. Proved: `Works`, the times, a bound on
  the volume.
* `Hidden1x2`, `Hidden2x1`: one half and one row of the flush door. Proved: `Works`, the times,
  a bound on the volume.
* `Door3x3`: a 3×3 piston door with double piston extenders. Proved: `Works`, the times,
  `minVolume 3 3 ≤ 462`.
* `Compact3x3`: a smaller 3×3 door of slime, honey and five sticky pistons. Proved: `Works`,
  `minVolume 3 3 ≤ 200`.

`Redstone/Props/Theorems/PistonDoor/Smallest3x3.lean` states the goal the repository started from,
the least volume of a working 3×3 door, and what is known about it.

## Not yet proved

* **The least volume of any door.** Every `minVolume_le` is an upper bound, the volume of one
  door. A lower bound is a statement about every level and every schedule; evaluation does not
  give one, and no other argument is formalized. The doors the community builds for size
  (3×3 doors with block update detectors and zero-tick pulses) are not reproduced.
* **That a door works for ever**: `Works` is one opening and one closing, which ends with the
  blocks of the start in a level at rest; repeating it needs the level after closing to be the
  level before opening, which `Works` states for the blocks, not for the clocks of the level
  (`Redstone/Defs/Spec/PistonDoor.lean`).
* **Doors opened by a pressure plate, a tripwire or a player walking through**: they need an
  entity, and the model has no player; entity motion is `Float`.
* **Other piston doors of the community**: 2×3 and 3×2 doors, 4×4 and larger, vertical and
  trapdoor-style flush doors, and doors in the floor or the ceiling are not built.
* **Wooden doors and trapdoors used by hand in longer runs** are in
  `Redstone/Props/Theorems/Observer/Doorbell.lean` (a door opened and closed by a player) and
  `Redstone/Props/Theorems/RailMisc/Openables.lean`; a door that a mob opens or breaks is excluded
  with mob AI.
-/
