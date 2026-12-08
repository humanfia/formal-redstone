module

public import Redstone.Defs.Block.Entity.Inventory
public import Redstone.Defs.Block.Generated.State

/-!
# Block entity `minecraft:banner`

The data that the model keeps of the block entity `BannerBlockEntity`: what the banner's loot
table copies onto the item it drops (`Level.getDrops`). The model keeps it as the game saves
it, without interpreting it.
-/

@[expose] public section

namespace Redstone.BlockEntities

/-- The data of a `minecraft:banner` block entity. -/
structure Banner where
  /-- `patterns`: the layers, as `Nbt.render` writes the saved list. The game saves them only
  when there are some. -/
  patterns : Option String := none
  /-- `name`: the custom name saved as `CustomName`, as `Nbt.render` writes it. -/
  customName : Option String := none
  /-- `BlockEntity.components`: the data components the block entity keeps for the item (those
  of the item it was placed from that are not kept elsewhere), each with its value as
  `Nbt.render` writes it. -/
  components : List (String × String) := []
  deriving DecidableEq, Repr, Inhabited

namespace Banner

/-- Reads the data from the block entity's saved NBT (`BannerBlockEntity.loadAdditional`,
`BlockEntity.loadWithComponents`). -/
def ofNbt? (t : Nbt) : Option Banner :=
  some {
    patterns := (t.get? "patterns").map Nbt.render
    customName := (t.get? "CustomName").map Nbt.render
    components :=
      match t.get? "components" with
      | some (.compound l) => l.map fun (k, v) => (k, v.render)
      | _ => [] }

end Banner

end Redstone.BlockEntities
