module

public import Redstone.Component.Container
public import Redstone.Entity.PistonPush

/-!
# The lid of a shulker box and the entities in its way

Java: `ShulkerBoxBlockEntity.moveCollidedEntities`, and `Entity.move` with
`MoverType.SHULKER_BOX` as the entities override it (`AbstractMinecart.move`,
`BlockAttachedEntity.move`, `ItemFrame.move`).

In every tick in which the lid of a shulker box opens, after it has moved and after the box has
updated its neighbours, the box pushes the entities in the space that the lid swept in that tick
(`Shulker.getProgressDeltaAabb` between the old and the new progress,
`Component.ShulkerBox.progressDeltaAabb`) out of the way: each is moved, as by its own movement
(`MoverType.SHULKER_BOX` is not `PISTON`: the movement is not limited, a cobweb slows it, and the
blocks a piston moves are in its way), by the size of that space along the facing of the lid and
`0.01` more. A closing lid pushes nothing. Entities that pistons ignore
(`PushReaction.IGNORE_ENTITY`) are left alone.

The block itself, with its menu and the lid, is `Component.Container.shulkerBox` and
`Component.ShulkerBox`; this module only adds the push to the tick of its block entity, and
lives above the modules that move entities, which import `Component.Container`.

## What is modelled

* Dropped items, falling blocks and experience orbs (`Level.moveEntity`), with their collisions
  against the open lid (`Level.shulkerBoxShape`). The movement stays recorded for the effects
  of the blocks in the entity's next tick, as in the game.
* Minecarts (`Entity.Minecart.move`, which applies the effects of the blocks itself).
* Primed TNT (`Entity.PrimedTnt.move`).
* An item frame in the way falls off, unless it is fixed (`Entity.Hanging.moved`).

## What is left out

* Primed TNT does not keep the movements of a tick for the effects of the blocks in its next
  tick (`Entity.PrimedTnt.tick` applies those of its own movement only). A primed TNT that the
  lid pushes through a block other than air and shulker boxes sets `Level.overflow`.
* The other entities the model does not move (mobs, armour stands, boats, projectiles; a
  shulker teleports away) set `Level.overflow` when the lid would push them. An entity of a type
  the model has no size for (a painting, a leash knot) sets `Level.overflow` when it is within
  three blocks of the space the lid sweeps.
-/

@[expose] public section

namespace Redstone.Component.ShulkerBox.Lid

open Entity

/-- The movement of a primed TNT from `old` to `new` crosses a block that is neither air nor a
shulker box, the only blocks known to do nothing to an entity inside them. The effects of such
a block on the way are not applied (see the head of the file). -/
def tntSweepsBlocks (l : Level) (old new : Vec3) : Bool :=
  let a := Tnt.entityBox old
  let b := Tnt.entityBox new
  let box : AABB :=
    AABB.of (Phys.min a.minX b.minX) (Phys.min a.minY b.minY) (Phys.min a.minZ b.minZ)
      (Phys.max a.maxX b.maxX) (Phys.max a.maxY b.maxY) (Phys.max a.maxZ b.maxZ)
  (box.deflate 1.0e-5).blocks.any fun q =>
    let s := l.blockAt q
    !s.isAir && (ShulkerBox.facing? s).isNone

/-- `entity.move(MoverType.SHULKER_BOX, delta)` for the entity with index `i`, which is in the
way of a lid. -/
def moveEntity (i : ℕ) (delta : Vec3) : M Unit := do
  let some e ← Level.getEntity i | return
  let l ← get
  match e.data with
  | .itemFrame glow d =>
    -- `ItemFrame.move`, `BlockAttachedEntity.move`: a frame that is not fixed falls off
    Hanging.moved e glow d
  | .tnt d =>
    let (base, d, made) ← PrimedTnt.move i e.base d delta
    Level.modifyEntity i fun e => { e with base := base, data := .tnt d }
    if made.isSome && tntSweepsBlocks (← get) e.base.pos base.pos then Level.setOverflow
  | .minecart kind d =>
    -- `AbstractMinecart.move`: `Entity.move`, then the effects of the blocks
    let act : Minecart.CartM Unit := do
      Minecart.move delta d.onRails
      Minecart.store
    discard <| act.run ⟨i, kind, e.base.pos, e.base.motion, e.base.onGround, d, true,
      l.nextEntityIndex + 1⟩
    Level.modifyEntity i fun e' =>
      match e'.data with
      | .minecart kind d =>
        if Level.sectionOf e.base.pos != Level.sectionOf e'.base.pos then
          { e' with
            data := .minecart kind { d with sectionEntry := (l.gameTime, l.nextEntityIndex + 1) } }
        else e'
      | _ => e'
  | _ =>
    match PistonPush.kind? e with
    | none => Level.setOverflow
    | some k =>
      Level.moveEntity k i delta
      -- the entity enters another section after the entities that entered it in their ticks
      Level.modifyEntity i fun e' =>
        if Level.sectionOf e.base.pos != Level.sectionOf e'.base.pos then
          e'.modifyPhys fun p => { p with sectionEntry := (l.gameTime, l.nextEntityIndex + 1) }
        else e'

/-- `ShulkerBoxBlockEntity.moveCollidedEntities(level, pos, state)` for the box `self` at `p`
whose lid moved from `progressOld` to `progress`: the entities in the space the lid swept are
pushed out of it along its facing. Nothing is looked at in a level without entities. -/
def moveCollidedEntities (self : Block) (p : Pos) (progressOld progress : ℚ) : M Unit := do
  let some direction := ShulkerBox.facing? self | return
  let l ← get
  if l.entities.isEmpty then return
  let aabb := ShulkerBox.progressDeltaAabb direction (Phys.ofRat progressOld)
    (Phys.ofRat progress) p
  let step := direction.stepVec
  let delta : Vec3 :=
    ⟨(aabb.size .x + PistonPush.pushOffset) * step.x,
      (aabb.size .y + PistonPush.pushOffset) * step.y,
      (aabb.size .z + PistonPush.pushOffset) * step.z⟩
  -- an entity of a type the model has no size for may be in the way: within three blocks
  let near := aabb.inflate 3.0 3.0 3.0
  if l.entities.any fun e =>
      (PistonPush.boundingBox? e).isNone && !PistonPush.ignoresPistons e &&
        near.contains e.base.pos then
    Level.setOverflow
  for e in PistonPush.getEntities l aabb do
    if !PistonPush.ignoresPistons e then moveEntity e.index delta

/-- `ShulkerBoxBlockEntity.tick`: the lid moves a step (`Component.ShulkerBox.tick`), and while
it opens it pushes the entities in its way. -/
def tick (self : Block) (p : Pos) : M Unit := do
  let some d ← ShulkerBox.getData p | return
  ShulkerBox.tick self p
  if d.animationStatus = .opening then
    let (_, progress, _) := ShulkerBox.stepLid d.animationStatus d.progress
    moveCollidedEntities self p d.progress progress

/-- The behaviour of a shulker box: `Component.Container.shulkerBox`, whose block entity also
pushes the entities in the way of its lid. -/
def behaviour (self : Block) : Behaviour :=
  { Container.shulkerBox self with blockEntityTick := tick self }

end Redstone.Component.ShulkerBox.Lid
