module

public import Redstone.Mechanics.Tick

/-!
# Which blocks a piston moves (`PistonStructureResolver`)

**Not modelled yet** (wave 1, unit 5 of `formal/Redstone/DESIGN.md`): every reaction of these
blocks leaves the subset (`Behaviour.unmodelled`). The signatures below are fixed: `Dispatch`
and other components use them.
-/

@[expose] public section

namespace Redstone.PistonMotion

/-- `MAX_PUSH_DEPTH`: the number of blocks a piston can move. -/
def maxPushDepth : Nat := 12

/-- The result of `PistonStructureResolver.resolve`. -/
structure Resolver where
  /-- `toPush`: the positions of the blocks to move, in the order in which they were found. -/
  toPush : List Pos := []
  /-- `toDestroy`: the positions of the blocks to destroy. -/
  toDestroy : List Pos := []
  deriving Repr

/-- `PistonStructureResolver.resolve()` for the piston at `pistonPos` facing `direction`:
whether the blocks can move, and which. `none` when the answer is not in the subset. -/
def resolve (_level : Level) (_pistonPos : Pos) (_direction : Direction) (_extending : Bool) :
    Option (Bool × Resolver) :=
  none

end Redstone.PistonMotion
