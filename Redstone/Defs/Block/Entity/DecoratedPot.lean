module

public import Redstone.Defs.Block.Generated.State
public import Redstone.Defs.Block.Entity.Inventory

/-!
# Block entity `minecraft:decorated_pot`

The data that the model keeps of the block entity `DecoratedPotBlockEntity`: the stack of items
in the pot, and its decorations, the sherds or bricks of its four sides, which are what a
broken pot drops (`Level.getDrops`). The wobble animation and a loot table that has not been
unpacked yet are not kept.
-/

@[expose] public section

namespace Redstone.BlockEntities

/-- The data of a `minecraft:decorated_pot` block entity. -/
structure DecoratedPot where
  /-- `item`: the stack in the pot. -/
  item : ItemStack
  /-- `decorations.back()`: the item on the back of the pot, a sherd or a brick; `none` when
  the side has none, as on every side of a pot that was not made from an item. -/
  back : Option String := none
  /-- `decorations.left()`. -/
  left : Option String := none
  /-- `decorations.right()`. -/
  right : Option String := none
  /-- `decorations.front()`. -/
  front : Option String := none
  deriving DecidableEq, Repr, Inhabited

namespace DecoratedPot

/-- One side of the saved decorations (`PotDecorations.CODEC`, a field of `sherds`): absent, the
name of an item, or an item stack (`ItemStackTemplate.CODEC`). The outer `none` is a stack of
several items or with components, which the model does not represent. -/
def side? (t : Nbt) (side : String) : Option (Option String) :=
  match (t.get? "sherds").bind (·.get? side) with
  | none => some none
  | some (.string id) => some (some id)
  | some tag =>
    match ItemStack.ofNbt? tag with
    | some s => if s.count == 1 && s.components.isEmpty then some (some s.id) else none
    | none => none

/-- Reads the data from the block entity's saved NBT. A pot that still has a loot table is not
represented, and neither is one with a decoration that is more than one plain item. -/
def ofNbt? (t : Nbt) : Option DecoratedPot := do
  if (t.get? "LootTable").isSome then none
  return {
    item := ItemStack.ofNbtD (t.get? "item")
    back := ← side? t "back"
    left := ← side? t "left"
    right := ← side? t "right"
    front := ← side? t "front" }

/-- The stacks of the dynamic drop `sherds` (`DecoratedPotBlock.getDrops`): the decorations
there are, left, back, front, right, one item each. -/
def sherds (d : DecoratedPot) : List String :=
  [d.left, d.back, d.front, d.right].filterMap id

end DecoratedPot

end Redstone.BlockEntities
