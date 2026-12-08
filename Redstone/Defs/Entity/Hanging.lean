module

public import Redstone.Defs.Entity.Physics
public import Redstone.Defs.Entity.ItemDrop
public import Redstone.Defs.Component.Sculk

/-!
# Item frames

Java classes: `ItemFrame`, `GlowItemFrame`, with `HangingEntity` and `BlockAttachedEntity`.

An item frame hangs in a block on a face of the neighbour behind it. It shows one item, which
can be turned in eight steps; a comparator behind the block the frame hangs on reads the step
(`ItemFrame.getAnalogOutput`, in `Component.Comparator.inputSignal`). The frame does not move.
Every 101st game tick it checks that it can stay (`BlockAttachedEntity.tick`), and if it cannot
it is removed, tells the comparators, and drops itself and its item
(`ItemFrame.dropItem`).

A frame can stay (`ItemFrame.survives`) if no block collides with its box, the block behind it
is solid, or is a repeater or comparator when the frame hangs on a wall, and no other frame in
the same block faces the same way.

## What is left out

* Players: putting an item into a frame, turning it and taking it out (`ItemFrame.interact`,
  `hurtServer`) are what a player does, and the player is not an entity of the model. The item
  and its rotation therefore only change when the frame falls off.
* Most of what damages a frame. An explosion is modelled (`Entity.Tnt.hurtEntities`): a frame
  that is not fixed is killed and drops itself and its item (`ItemFrame.hurtServer`,
  `BlockAttachedEntity.hurtServer`); one that is `Invulnerable` is not hurt, but the push breaks
  it all the same (`BlockAttachedEntity.push`); a fixed frame stays; and every frame ignores the
  explosion of an entity in water (`BlockAttachedEntity.ignoreExplosion`). A frame that a
  piston moves falls off as in the game (`moved`, called from `Entity.PistonPush`), except
  that a slime block which touches a frame without moving it, or moves a fixed one, gives the
  frame a velocity that the model does not keep: that sets `Level.overflow`. Fire, lava,
  projectiles and players do not reach a frame in the model.
* Maps. A frame that shows a map has a larger bounding box (`boundingBox`), which only matters
  to what looks for entities; the box that decides whether the frame can stay is the same
  (`ItemFrame.getPopBox`). The model takes a `minecraft:filled_map` with data components to be
  such a map, without looking for the component `map_id`. The map's record of its frames
  (`removeFramedMap`) is not kept.
* The drop of the item when `ItemDropChance` is strictly between 0 and 1: it depends on the
  frame's own random numbers, which the model does not follow. The frame then sets
  `Level.overflow`.
* Paintings, and frames whose data the model could not read (`Entities.ItemFrame.ofNbt?`): they
  are hanging entities too, and one of them in the box of a frame facing the same way makes the
  frame fall off (`HangingEntity.canCoexist`). The model does not know their boxes, so a frame
  that checks whether it can stay while one exists sets `Level.overflow`.
* The world border, and the void (`Entity.checkBelowWorld`).
* Sounds.
-/

@[expose] public section

namespace Redstone.Entity.Hanging

/-- The position of a frame, the centre of its bounding box
(`HangingEntity.recalculateBoundingBox`): the centre of the face it hangs on, moved a
thirty-second of a block into the block the frame is in. -/
def position (d : Entities.ItemFrame) : Vec3 := ItemDrop.centerRelative d.pos d.facing (-0.46875)

/-- `ItemFrame.createBoundingBox(pos, direction, hasFramedMap)`: a slab a sixteenth of a block
thick against the face the frame hangs on, three quarters of a block wide and high, or a whole
block if the frame shows a map. -/
def createBoundingBox (d : Entities.ItemFrame) (hasFramedMap : Bool) : AABB :=
  let c := position d
  let width : Float := if hasFramedMap then 1.0 else 0.75
  let size (ax : Axis) : Float := if d.facing.axis = ax then 0.0625 else width
  AABB.of (c.x - size .x / 2.0) (c.y - size .y / 2.0) (c.z - size .z / 2.0)
    (c.x + size .x / 2.0) (c.y + size .y / 2.0) (c.z + size .z / 2.0)

/-- `ItemFrame.getPopBox()`, which is `createBoundingBox(pos, direction, false)`. -/
def popBox (d : Entities.ItemFrame) : AABB := createBoundingBox d false

/-- `ItemFrame.hasFramedMap()`, as far as the model can tell: the item is a filled map with
data components (see the module docstring). -/
def hasFramedMap (d : Entities.ItemFrame) : Bool :=
  d.item == "minecraft:filled_map" && d.hasComponents

/-- `Entity.getBoundingBox()` of a frame (`ItemFrame.calculateBoundingBox`). -/
def boundingBox (d : Entities.ItemFrame) : AABB := createBoundingBox d (hasFramedMap d)

/-- `HangingEntity.canCoexist(true)` for the frame with the given index: no other hanging
entity that faces the same way has a box that meets the frame's. The box of a frame lies inside
its block, so another frame is in the way exactly when it is in the same block. A hanging
entity whose box the model does not know (a painting, a frame it could not read) sets
`Level.overflow` and is taken not to be in the way. -/
def canCoexist (index : Nat) (d : Entities.ItemFrame) : M Bool := do
  let others := (← get).entities.filter (·.index != index)
  let unknown := others.any fun e =>
    match e.data with
    | .other type _ =>
      type == "minecraft:painting" || type == "minecraft:item_frame" ||
        type == "minecraft:glow_item_frame"
    | _ => false
  if unknown then Level.setOverflow
  return !others.any fun e =>
    match e.data with
    | .itemFrame _ o => o.pos == d.pos && o.facing == d.facing
    | _ => false

/-- `ItemFrame.survives()`: the frame can stay where it is. A block near the frame whose
collision shape is not modelled sets `Level.overflow`. -/
def survives (index : Nat) (d : Entities.ItemFrame) : M Bool := do
  if d.fixed then return true
  let l ← get
  -- `level.noCollision(this)`: the frame is the entity that asks
  let (shapes, unmodelled) := l.blockCollisions (popBox d) none ⟨0.0, false, (position d).y⟩
  if unmodelled then Level.setOverflow
  if !shapes.isEmpty then return false
  let state := l.blockAt (d.pos.step d.facing.opposite)
  if state.attrs.solid || (d.facing.axis ≠ .y && (state.is .repeater || state.is .comparator)) then
    canCoexist index d
  else return false

/-- `BlockAttachedEntity.discard()`, or `kill(level)` if `killed`, followed by
`ItemFrame.dropItem(level, null)`, for a frame that is not fixed: the frame leaves the world,
which is announced if it was killed (`GameEvent.ENTITY_DIE`), and gives up its item, which the
comparators that could read it are told (`setItem(ItemStack.EMPTY)`); then the frame and the
item it held
appear as item entities in front of where it hung (`HangingEntity.spawnAtLocation`), and the
change is announced (`GameEvent.BLOCK_CHANGE`). The game rule `entity_drops` is on. `actor`
tells what makes the items, as in `Entity.Item.spawnAtLocation`: the frame itself in its own
tick, the entity that explodes when an explosion breaks the frame. -/
def dropItem (e : Entity) (glow : Bool) (d : Entities.ItemFrame) (killed : Bool := false)
    (actor : Nat := e.index + 1) : M Unit := do
  Level.removeEntity e.index
  -- `BlockAttachedEntity.kill`: `this.gameEvent(GameEvent.ENTITY_DIE, this)`, where the frame is
  if killed then Component.Sculk.entityGameEvent "minecraft:entity_die" e.index e.base.pos
  Level.updateNeighbourForOutputSignal d.pos .air
  let n := ItemDrop.stepVec d.facing
  let reach := Phys.f 0x3e19999a
  let pos : Vec3 := ⟨e.base.pos.x + n.x * reach, e.base.pos.y, e.base.pos.z + n.z * reach⟩
  discard <| Entity.Item.spawnAtLocation pos
    (if glow then "minecraft:glow_item_frame" else "minecraft:item_frame") actor
  if !d.isEmpty then
    let chance := Float32.ofBits (UInt32.ofNat d.dropChance)
    if chance ≥ 1.0 then
      discard <| Entity.Item.spawnAtLocation pos d.item actor 1 d.hasComponents
    else if !(chance ≤ 0.0) then Level.setOverflow
  -- `this.gameEvent(GameEvent.BLOCK_CHANGE, causedBy)`, with no one who caused it
  Component.Sculk.onGameEventAt "minecraft:block_change" e.base.pos {}

/-- `ItemFrame.move(moverType, delta)` for a movement that is not zero, which is what a piston
does to a frame in the way of a block it moves (`BlockAttachedEntity.move`): a frame that is not
fixed is killed and drops itself and its item. -/
def moved (e : Entity) (glow : Bool) (d : Entities.ItemFrame) : M Unit := do
  if !d.fixed then dropItem e glow d (killed := true)

/-- `BlockAttachedEntity.tick()`: every 101st tick the frame checks that it can stay, and falls
off if it cannot. A frame that is not where its block and its direction put it, which the game
never has, sets `Level.overflow`: the model looks for frames by their block. -/
def tick (index : Nat) : M Unit := do
  let some e := (← get).entity? index | return
  let .itemFrame glow d := e.data | return
  if !(e.base.pos == position d) then Level.setOverflow
  if d.ticksSinceLastCheck < 100 then
    Level.modifyEntity index fun e =>
      { e with data := .itemFrame glow { d with ticksSinceLastCheck := d.ticksSinceLastCheck + 1 } }
  else
    Level.modifyEntity index fun e =>
      { e with data := .itemFrame glow { d with ticksSinceLastCheck := 0 } }
    if !(← survives index d) then dropItem e glow d

/-- The behaviour of the entity. -/
def behaviour : EntityBehaviour := ⟨tick⟩

end Redstone.Entity.Hanging
