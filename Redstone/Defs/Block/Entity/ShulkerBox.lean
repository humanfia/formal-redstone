module

public import Redstone.Defs.Basic.Float32
public import Redstone.Defs.Block.Entity.Components

/-!
# Block entity `minecraft:shulker_box`

The data that the model keeps of the block entity `ShulkerBoxBlockEntity`: the 27 slots, the
custom name, the lock and the other data components it keeps for its item, and the lid
(`openCount`, `animationStatus`, `progress`), which the game does not save.

The game keeps `progress` as a `float` and moves it by `0.1F` a tick. The model keeps the value
of that `float` as a rational number and rounds every sum to a `float` (`F32.roundFloat`), so
the tick in which the lid arrives is the game's, also when the lid turns around half way.

A box placed from an item takes the data components of the item
(`BlockEntity.applyComponentsFromItemStack`, here `ShulkerBox.applyComponents`): its contents
from `minecraft:container`, its name and its lock. The model keeps the components of a stack as
their saved form written by `Nbt.render` (`Redstone.ItemStack`); the contents are read back from
that form (`Nbt.unrender`). The name and the lock are kept as they are written, without
interpreting them.
-/

@[expose] public section

namespace Redstone

namespace BlockEntities

/-- `ShulkerBoxBlockEntity.AnimationStatus`. -/
inductive ShulkerBoxAnimationStatus
  | closed
  | opening
  | opened
  | closing
  deriving DecidableEq, Repr, Inhabited

/-- The data of a `minecraft:shulker_box` block entity. -/
structure ShulkerBox where
  /-- `itemStacks`: the 27 slots. -/
  items : Inventory := Inventory.empty 27
  /-- `name`: the custom name saved as `CustomName`, as `Nbt.render` writes it. -/
  customName : Option String := none
  /-- `lockKey`, saved as `lock` when the box is locked, as `Nbt.render` writes it. -/
  lock : Option String := none
  /-- `BlockEntity.components`: the data components the block entity keeps for the item (those
  of the item it was placed from that it does not read), each with its value as `Nbt.render`
  writes it. -/
  components : List (String × String) := []
  /-- `openCount`: how many players the box believes have it open. Not saved. -/
  openCount : Int := 0
  /-- `animationStatus`: what the lid is doing. Not saved. -/
  animationStatus : ShulkerBoxAnimationStatus := .closed
  /-- `progress`: how far the lid is open, from 0 to 1, as the value of the game's `float`. Not
  saved. -/
  progress : Rat := 0
  /-- `progressOld`: the progress before the last tick of the block entity. Not saved. -/
  progressOld : Rat := 0
  /-- The player of the `use` actions has the menu of this box open, so closing that menu will
  call `stopOpen` on it. Not saved. -/
  viewed : Bool := false
  deriving DecidableEq, Repr

namespace ShulkerBox

/-- The data of a freshly created shulker box. -/
instance : Inhabited ShulkerBox := ⟨{}⟩

/-- `isClosed()`. -/
def isClosed (d : ShulkerBox) : Bool := d.animationStatus = .closed

/-- The `float` `0.1F`. -/
def lidStep : Rat := F32.roundFloat (1 / 10)

/-- `getProgress(1.0F)`, that is `Mth.lerp(1.0F, progressOld, progress)`: the `float`
`progressOld + 1.0F * (progress - progressOld)`. -/
def getProgress (d : ShulkerBox) : Rat :=
  F32.roundFloat (d.progressOld + F32.roundFloat (d.progress - d.progressOld))

/-- The shape of the box (`ShulkerBoxBlock.getShape`, the shape of `getBoundingBox(state)`) is
the full block. The box reaches `0.5F * getProgress(1.0F)` beyond the block on the side of the
lid, and `Shapes.create` takes a box for the full block when its corners are within `1.0E-7` of
those of the block. So a lid that has stopped a few `float` rounding errors short of closed
still has the shape of a closed one. -/
def isFullBlock (d : ShulkerBox) : Bool := d.getProgress / 2 < 1 / 10000000

/-- Reads the data from the block entity's saved NBT (`loadFromTag`, with the name, the lock
and the components that `BaseContainerBlockEntity.loadAdditional` and
`BlockEntity.loadWithComponents` read). A box with a loot table is not modelled. Fields the
model does not keep are ignored. -/
def ofNbt? (t : Nbt) : Option ShulkerBox := do
  if (t.get? "LootTable").isSome then none
  return {
    items := Inventory.ofNbt 27 t
    customName := (t.get? "CustomName").map Nbt.render
    lock := (t.get? "lock").map Nbt.render
    components :=
      match t.get? "components" with
      | some (.compound l) => l.map fun (k, v) => (k, v.render)
      | _ => [] }

/-- `ItemContainerContents.copyInto(itemStacks)` for the value of the component
`minecraft:container` as `Nbt.render` writes it: each stack goes to its slot, and the slots
beyond the 27 of the box are left out. `none` if the value cannot be read. -/
def containerOf? (value : String) : Option Inventory := do
  let entries ← (← Nbt.unrender value).toList?
  entries.foldlM (init := Inventory.empty 27) fun inv e => do
    let slot := e.intD "slot" 0
    let stack ← ItemStack.ofNbt? (← e.get? "item")
    return if 0 ≤ slot && slot < 27 then inv.setItem slot.toNat stack else inv

/-- The data components that a shulker box reads from the item it is placed from
(`applyImplicitComponents` of `BaseContainerBlockEntity` and `RandomizableContainerBlockEntity`),
and the two that `BlockEntity.applyComponents` never keeps. -/
def implicitComponents : List String :=
  ["minecraft:block_entity_data", "minecraft:block_state", "minecraft:custom_name",
    "minecraft:lock", "minecraft:container", "minecraft:container_loot"]

/-- `BlockEntity.applyComponentsFromItemStack(stack)` for a box placed from a stack whose
component patch is `patch`: the contents of the component `container` (none if there is
none), the name and the lock; the components that are not read are kept for the item
(`components`), and removed ones are dropped. `none` for what the model does not have: a box
with a loot table (`container_loot`), or contents it cannot read. -/
def applyComponents (d : ShulkerBox) (patch : List (String × String)) : Option ShulkerBox := do
  if (patch.lookup "minecraft:container_loot").isSome then none
  let items ←
    match patch.lookup "minecraft:container" with
    | some value => containerOf? value
    | none => some (Inventory.empty 27)
  return { d with
    items
    customName := patch.lookup "minecraft:custom_name"
    lock := patch.lookup "minecraft:lock"
    components := patch.filter fun (k, _) =>
      !k.startsWith "!" && !implicitComponents.contains k }

end ShulkerBox

end BlockEntities

end Redstone
