
/-!
# The speed record of the regular semi-seamless 3×3 piston door

The record that `RedstoneTheorems/SemiSeamlessPistonDoor3x3OpeningInLessThan9TicksExists.lean` asks to beat:
9 game ticks to open, 2 to close. Its other four ranks are not known here.
-/

namespace Redstone.Problems.SemiSeamless3x3

/-- The opening time of the fastest regular semi-seamless 3×3 piston door known today, in game
ticks. -/
def recordOpening : Nat := 9

/-- The closing time of the same door, in game ticks (rank 3). The statement does not use it:
rank 1 decides first. -/
def recordClosing : Nat := 2

end Redstone.Problems.SemiSeamless3x3
