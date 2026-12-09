module

public import Redstone.Mechanics.Behaviour

/-!
# Placing a block as a player

What a survival player chooses when placing a block (`BlockPlaceContext`): the block item, the
face of the block clicked, where on it, which way the player looks, and whether they sneak.

Which way the player looks enters through `nearestLookingDirections()`
(`Direction.orderedByNearest(entity)`), the six directions ordered by how closely the player
looks along them. For a player whose view is not exactly on a boundary between two of them
the order is `makeDirectionArray(a, b, c) = [a, b, c, c', b', a']` for one direction `a`, `b`,
`c` on each axis, in any order: these are `lookOrders`, the 48 orders a player can take. The
horizontal direction the player faces (`getHorizontalDirection()`, `Direction.fromYRot`) is the
first horizontal direction of the order: the horizontal axis on which the view is longer comes
first in every case of `orderedByNearest`.
-/

@[expose] public section

namespace Redstone

/-- `Direction.makeDirectionArray(a, b, c)`. -/
def lookOrder (a b c : Direction) : List Direction :=
  [a, b, c, c.opposite, b.opposite, a.opposite]

/-- The orders `nearestLookingDirections()` can take: one direction on each axis, in any of the
six orders of the axes. -/
def lookOrders : List (List Direction) := Id.run do
  let mut out := []
  for x in [Direction.east, .west] do
    for y in [Direction.up, .down] do
      for z in [Direction.south, .north] do
        for (a, b, c) in [(x, y, z), (x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)] do
          out := out ++ [lookOrder a b c]
  return out

/-- A player placing a block. -/
structure PlaceAction where
  /-- The block whose item is placed (`Block.asItem`): `redstone_wire` for the item `redstone`,
  `redstone_torch` for the torch, which may become a wall torch. -/
  item : BlockId
  /-- The block that is clicked. -/
  clicked : Pos
  /-- The face of it that is clicked. -/
  face : Direction
  /-- The click is in the upper half of the block (`clickLocation.y - clickedPos.y > 0.5`). -/
  upperHalf : Bool := false
  /-- `nearestLookingDirections()`, one of `lookOrders`. -/
  look : List Direction
  /-- The player sneaks (`isSecondaryUseActive`), so that a block that reacts to being used
  (a lever, a repeater, ...) is placed against instead of used. -/
  secondaryUse : Bool := false
  deriving DecidableEq, Repr

namespace PlaceAction

/-- A player can take this action: the look order is one a player's view gives. -/
def Valid (a : PlaceAction) : Prop := a.look ∈ lookOrders

instance (a : PlaceAction) : Decidable a.Valid := by unfold Valid; infer_instance

/-- `getNearestLookingDirection()`: the first of `look`. -/
def nearestLookingDirection (a : PlaceAction) : Direction := a.look.headD .north

/-- `getHorizontalDirection()`: the first horizontal direction of `look`. -/
def horizontalFacing (a : PlaceAction) : HorizontalDirection :=
  ((a.look.filterMap HorizontalDirection.ofDirection?).head?).getD .north

end PlaceAction

end Redstone
