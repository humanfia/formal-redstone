import RedstoneProps.QuiescentLevelStaysForever.Circuit
import RedstoneProps.Door3x3IsPistonDoor

/-!
# The smallest 3×3 piston door

The goal this repository started from: determine the least volume of a working 3×3 piston
door, by exhibiting a door of that volume and proving that no smaller one exists.

What a working door is, and what its volume is, is defined in
`formal/RedstoneProps/RedstoneProps/Simple2x2DoorIsPistonDoor/PistonDoor.lean`
(`Spec.PistonDoor.IsPistonDoor`, `Spec.PistonDoor.volume`, `Spec.minVolume`).

**What is proved** is the first half, for one door:
`formal/RedstoneProps/RedstoneProps/Door3x3IsPistonDoor.lean` has a concrete level that is a working
3 by 3 door, proved game tick by game tick on the full tick semantics, and the cells it ever
occupies fill a box of 462 blocks. So

* `exists_door`: there is a working 3 by 3 door of volume 462, and
* `minVolume_le`: the least volume of a working 3 by 3 door is at most 462.

**What is not proved** is everything else about the minimum:

* 462 is the volume of a door laid out to be cheap for the kernel to check, with repeaters
  for every delay. It makes no attempt to be small, and the doors the community builds for
  size are many times smaller. Proving one of those correct is the same work as here, on a
  different level; none is proved.
* A lower bound, that no working 3 by 3 door has a volume below some number, is a statement
  about every level and every schedule of its mechanism. Evaluation proves facts about one
  level; it gives no such bound, and no other argument is formalized. So the least volume is
  not determined, and `minVolume 3 3 ≤ 462` is all that is known here.

A second, smaller door was proved later, in a file of its own so that this one keeps its
imports: `formal/RedstoneProps/RedstoneProps/Compact3x3DoorIsPistonDoor.lean` has a working
3 by 3 door in a box of 10 by 5 by 4 blocks, and
`Compact3x3.minVolume_le : minVolume 3 3 ≤ 200`. It is a design of this repository as well, and
what is said above about the minimum holds for it unchanged.
-/

namespace Redstone.Theorems.PistonDoor.Smallest3x3

open Spec

/-- There is a working 3 by 3 piston door whose volume is 462. -/
theorem exists_door : ∃ d : PistonDoor, d.IsPistonDoor 3 3 ∧ d.volume = 462 :=
  ⟨_, PistonDoor.Door3x3.isPistonDoor, PistonDoor.Door3x3.volume⟩

assert_standard_axioms exists_door

/-- The least volume of a working 3 by 3 piston door is at most 462. -/
theorem minVolume_le : minVolume 3 3 ≤ 462 := PistonDoor.Door3x3.minVolume_le

assert_standard_axioms minVolume_le

end Redstone.Theorems.PistonDoor.Smallest3x3
