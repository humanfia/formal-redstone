import RedstoneSpecs.PistonDoor.SemiSeamless3x3.Speed

/-!
# The speed record of the regular semi-seamless 3×3 piston door

The record that `RedstoneTheorems/SemiSeamlessPistonDoor3x3FasterThanRecordExists.lean` asks to
beat. The community writes it as opening in "3gt + 6gt" and closing in "0gt + 2gt" (3762 blocks):
the first number is rank 1 (opening) or rank 3 (closing), the sum is the seamless time, rank 2 or
rank 4. Its reset times (ranks 5 and 6) are not known here.
-/

namespace Redstone.Problems.SemiSeamless3x3

open Redstone.Spec.SemiSeamless3x3

/-- The opening time of the fastest regular semi-seamless 3×3 piston door known today, in game
ticks (rank 1: every door block out of the hallway). -/
def recordOpening : Nat := 3

/-- The opening seamless time of the same door (rank 2), "3gt + 6gt". -/
def recordOpeningVisible : Nat := 9

/-- The closing time of the same door (rank 3), "0gt + 2gt". -/
def recordClosing : Nat := 0

/-- The closing seamless time of the same door (rank 4). -/
def recordClosingVisible : Nat := 2

/-- Ranks 1 to 4 of the record. Ranks 5 and 6 are not known; they are set to 0 and are not
compared (`Times.rank4`). -/
def recordTimes : Times :=
  ⟨recordOpening, recordOpeningVisible, recordClosing, recordClosingVisible, 0, 0⟩

end Redstone.Problems.SemiSeamless3x3
