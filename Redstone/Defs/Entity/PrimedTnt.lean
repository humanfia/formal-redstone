module

public import Redstone.Defs.Entity.Tnt.Explosion
public import Redstone.Defs.Component.Sculk

/-!
# Primed TNT

Java class: `PrimedTnt`, with the parts of `Entity` it uses (`move`, `collide`,
`checkSupportingBlock`, `checkFallDamage`, `restituteMovementAfterCollisions`,
`getBlockSpeedFactor`).

Every game tick a primed TNT is pulled down by gravity, moves and collides with blocks, loses
speed, and counts its fuse down. When the fuse runs out it disappears and explodes at one
sixteenth of its height above its position (`Redstone.Entity.Tnt.explode`).

At the end of a tick in which it did not explode, a primed TNT updates its fluid interaction
(`Redstone.Entity.Fluid`): in water its fall distance is reset and stays at zero while it is
there, and water and lava push it along their flow. It never makes a splash, because the tick of
a primed TNT does not run `Entity.baseTick`, which is what ends the first tick of an entity; and
it is immune to fire, so lava does not hurt it. (An explosion in a fluid breaks no blocks
because of the resistance of the fluid: see `Redstone.Entity.Tnt.Explosion`.)

## What is left out

* The portals (`handlePortal`): when the entity comes near a portal block the model sets
  `Level.overflow`. (A cobweb and powder snow slow a primed TNT down through
  `Entities.Tnt.stuckSpeedMultiplier`, a bubble column pushes it, and fire, cactus, sweet
  berries, magma and campfires do nothing to it.)
* The ray that `Entity.move` casts for an entity that falls fast, where it would meet water.
* The world border. The entities that stand in the way of
  others (boats, shulkers) are obstacles as far as `Redstone.Entity.Push` knows their boxes.
* Collision shapes that do not depend on the block state alone; see
  `Redstone.Entity.Tnt.Physics`: powder snow, scaffolding and shulker boxes are modelled.
  The shape of a block that a piston is moving is modelled, and
  pistons move primed TNT (`moveByPiston`, called from `Redstone.Entity.PistonPush`).
* Of `Block.fallOn` only the draw from the level's random number generator that farmland makes;
  the other overrides do nothing to an entity that takes no fall damage.
* `Entity.addMovementThisTick` merges the two oldest movements once a hundred are kept; a
  primed TNT keeps at most the pushes of the shulker box lids around it in one game tick.

A movement that something else makes the entity take (the lid of a shulker box,
`Component.ShulkerBox.Lid`) is kept (`Entities.Tnt.movementThisTick`), and the entity's next
tick applies the effects of the blocks on its way together with those of its own movement
(`Entity.applyEffectsFromBlocks()`), as for the other entities.
-/

@[expose] public section

namespace Redstone.Entity.PrimedTnt

open Redstone.Entity.Tnt

/-- `Entity.getOnPos(offset)`: the position of the block the entity counts as standing on,
`offset` below its feet; fences, walls and fence gates count although they are higher. -/
def getOnPos (l : Level) (pos : Vec3) (support : Option Pos) (offset : Float) : Pos :=
  match support with
  | some sp =>
    let below := (l.blockAt sp).id
    if (!(offset ≤ 0.5) || !isFence below) && !isWall below && !isFenceGate below then
      { sp with y := floorInt (pos.y - offset) }
    else sp
  | none => ⟨floorInt pos.x, floorInt (pos.y - offset), floorInt pos.z⟩

/-- `Entity.getOnPosLegacy()`. -/
def getOnPosLegacy (l : Level) (pos : Vec3) (support : Option Pos) : Pos :=
  getOnPos l pos support (wide 0x3e4ccccd)

/-- `Entity.getBlockPosBelowThatAffectsMyMovement()`. -/
def getBlockPosBelowThatAffectsMyMovement (l : Level) (pos : Vec3) (support : Option Pos) : Pos :=
  getOnPos l pos support (wide 0x3f000011)

/-- `Entity.getBlockSpeedFactor()`: the speed factor of the block the entity is in or, if that
is 1, of the block below (soul sand and honey slow entities down). -/
def getBlockSpeedFactor (l : Level) (pos : Vec3) (support : Option Pos) : Float :=
  let here := (l.blockAt (blockPos pos)).id
  let factor := (speedFactor here).toFloat
  if here != .water && here != .bubble_column && factor == 1.0 then
    (speedFactor (l.blockAt (getBlockPosBelowThatAffectsMyMovement l pos support)).id).toFloat
  else factor

/-- `Entity.collide(movement)` for the primed TNT with the given index, without stepping up:
the part of `movement` the entity can make. The entities in its way come first
(`Level.getEntityCollisions`: boats and shulkers, see `Entity.Push.entityColliders`), then the
blocks. The flag tells that a block or an entity whose shape the model does not have was met.
`noClip` is the direction of the piston that moves the entity, if one does
(`Level.movingPistonShape`). -/
def collide (l : Level) (index : Nat) (pos movement : Vec3) (fall : Float)
    (noClip : Option Direction := none) : Vec3 × Bool :=
  if lengthSqr movement == 0.0 then (movement, false)
  else
    let box := entityBox pos
    let area := box.expandTowards movement
    let (entities, unknown) := Entity.Push.entityColliders l index false area
    let (shapes, unmodelled) := blockCollisions l ⟨fall, false, pos.y⟩ area noClip
    let boxes : List Tnt.Shape := entities.map fun b => ⟨VoxelGrid.ofBox b, ⟨0, 0, 0⟩⟩
    (collideWithShapes movement box (boxes ++ shapes), unknown || unmodelled)

/-- The ray cast of `Entity.move` that resets the fall distance of a fast entity
(`ClipContext.Block.FALLDAMAGE_RESETTING`, `ClipContext.Fluid.WATER`): whether a block of the
tag `fall_damage_resetting` lies between `a` and `b`, and whether water does, whose shape the
model does not have. -/
def clipFallDamageResetting (l : Level) (a b : Vec3) : Bool × Bool :=
  let block : VoxelGrid := collisionGrid 1
  let hit := traverseBlocks
    (fun p => fallDamageResetting (l.blockAt p).id && clipHits block p a b) a b
  let water := traverseBlocks (fun p => (l.blockAt p).attrs.fluid.startsWith "minecraft:water") a b
  (hit, water)

/-- `Entity.checkSupportingBlock(onGround, movement)` for an entity at `pos`: the new values of
`mainSupportingBlockPos` and `onGroundNoBlocks`, and whether a block shape the model does not
have was met. -/
def checkSupportingBlock (l : Level) (pos movement : Vec3) (d : Entities.Tnt) (onGround : Bool)
    (noClip : Option Direction := none) : Option Pos × Bool × Bool :=
  if onGround then
    let box := entityBox pos
    let testArea : AABB := ⟨box.minX, box.minY - 1.0e-6, box.minZ, box.maxX, box.minY, box.maxZ⟩
    let ctx : CollisionContext := ⟨d.fallDistance, false, pos.y⟩
    let (support, bad) := findSupportingBlock l ctx pos testArea noClip
    if support.isSome || d.onGroundNoBlocks then (support, support.isNone, bad)
    else
      let (support, bad') := findSupportingBlock l ctx pos
        (testArea.move ⟨-movement.x, 0.0, -movement.z⟩) noClip
      (support, support.isNone, bad || bad')
  else (none, false, false)

/-- `Entity.restituteMovementAfterCollisions`: the velocity after a collision. The components
along which the entity was stopped become zero, unless it landed fast enough on a block that
bounces (slime, beds), in which case it is thrown back up. Returns the velocity and whether the
entity bounced. -/
def restituteMovementAfterCollisions (effectState : Block) (xCollision zCollision
    verticalCollision verticalCollisionBelow : Bool) (movement current : Vec3) : Vec3 × Bool :=
  let restitution : Float := 0.0
  let after := if xCollision then vset current .x (-current.x * restitution) else current
  let after := if zCollision then vset after .z (-current.z * restitution) else after
  if verticalCollision then
    let restitution :=
      if verticalCollisionBelow then
        if !(-current.y ≤ 0.04) && !suppressesBounce effectState.id then
          jmax restitution
            ((bounceRestitution effectState.id) * Float32.ofBits 0x3f4ccccd).toFloat
        else 0.0
      else restitution
    if restitution > 0.0 then
      let portionWithMovement := movement.y / current.y
      let gravityCompensation := portionWithMovement * 0.04
      let effectiveDrag := lerp portionWithMovement 1.0 (wide 0x3f7ae148)
      (vset after .y ((gravityCompensation - current.y) * effectiveDrag * restitution), true)
    else (vset after .y ((0.0 - current.y) * 1.0 * restitution), false)
  else (after, false)

/-- `Entity.move(moverType, delta)` for the primed TNT with the given index, whose position,
velocity and data are as given, on the server: collides the movement with the entities and the
blocks, moves, finds out whether the entity is on the ground and on which block, counts the
fall, and changes the velocity for the collision and for the block below. `delta` is the
velocity for `MoverType.SELF`; for `MoverType.PISTON` it is what the piston moves the entity by,
and `noClip` the direction of that piston. Returns the new common state and data, and the
movement made if the entity moved (`addMovementThisTick`). -/
def move (index : Nat) (base : Entities.Base) (d : Entities.Tnt) (delta : Vec3)
    (noClip : Option Direction := none) :
    M (Entities.Base × Entities.Tnt × Option Entities.Movement) := do
  let l ← get
  -- `stuckSpeedMultiplier`: a block that holds the entity scales the movement, unless a piston
  -- makes it, and stops the entity
  let stuck := d.stuckSpeedMultiplier
  let isStuck := lengthSqr stuck > 1.0e-7
  let delta := if isStuck && noClip.isNone then vmul delta stuck.x stuck.y stuck.z else delta
  let base := if isStuck then { base with motion := ⟨0.0, 0.0, 0.0⟩ } else base
  let d := if isStuck then { d with stuckSpeedMultiplier := ⟨0.0, 0.0, 0.0⟩ } else d
  let pos := base.pos
  let (movement, unmodelled) := collide l index pos delta d.fallDistance noClip
  if unmodelled then Level.setOverflow
  let movementLength := lengthSqr movement
  let moved := movementLength > 1.0e-7 || lengthSqr delta - movementLength < 1.0e-7
  let mut fall := d.fallDistance
  if moved && fall != 0.0 && movementLength ≥ 1.0 then
    let checkDistance := jmin (Float.sqrt movementLength) 8.0
    let (hit, water) :=
      clipFallDamageResetting l pos (vadd pos (vscale (normalize movement) checkDistance))
    if water then Level.setOverflow
    if hit then fall := 0.0
  let made : Option Entities.Movement :=
    if moved then some ⟨pos, vadd pos movement, some delta⟩ else none
  let pos := if moved then vadd pos movement else pos
  let xCollision := !((movement.x - delta.x).abs < wide 0x3727c5ac)
  let zCollision := !((movement.z - delta.z).abs < wide 0x3727c5ac)
  let horizontalCollision := xCollision || zCollision
  let movedVertically := delta.y.abs > 0.0
  let verticalCollision := delta.y != movement.y
  let verticalCollisionBelow := verticalCollision && delta.y < 0.0
  let onGround := verticalCollisionBelow
  let (support, noBlocks, unmodelled) :=
    checkSupportingBlock l pos movement { d with fallDistance := fall } onGround noClip
  if unmodelled then Level.setOverflow
  let effectPos := getOnPosLegacy l pos support
  let effectState := l.blockAt effectPos
  -- `checkFallDamage`
  if !d.wasTouchingWater && movement.y < 0.0 then fall := fall - movement.y.toFloat32.toFloat
  if onGround then
    if fall > 0.0 then
      -- `FarmlandBlock.fallOn` draws a number before it looks at the entity
      if effectState.is .farmland then discard <| drawRandom nextFloat
      -- `GameEvent.Context.of(this, mainSupportingBlockPos.map(getBlockState).orElse(onState))`
      Component.Sculk.entityGameEvent "minecraft:hit_ground" index pos
        (some ((support.map (← get).blockAt).getD effectState))
    fall := 0.0
  let mut motion := base.motion
  if (movedVertically && verticalCollision) || horizontalCollision then
    let (after, bounced) := restituteMovementAfterCollisions effectState xCollision zCollision
      verticalCollision verticalCollisionBelow movement motion
    if bounced then Component.Sculk.entityGameEvent "minecraft:bounce" index pos
    motion := after
  let factor := getBlockSpeedFactor (← get) pos support
  motion := vmul motion factor 1.0 factor
  return (⟨pos, motion, onGround⟩,
    { d with fallDistance := fall, supportingBlock := support, onGroundNoBlocks := noBlocks },
    made)

/-- Whether the entity, moving from `old` to `new`, comes near a block that would act on it in
a way the model does not have: a portal. -/
def touchesUnmodelled (l : Level) (old new : Vec3) : Bool :=
  let a := entityBox old
  let b := entityBox new
  (intRange (floorInt (jmin a.minX b.minX)) (floorInt (jmax a.maxX b.maxX) + 1)).any fun x =>
    (intRange (floorInt (jmin a.minY b.minY)) (floorInt (jmax a.maxY b.maxY) + 1)).any fun y =>
      (intRange (floorInt (jmin a.minZ b.minZ)) (floorInt (jmax a.maxZ b.maxZ) + 1)).any fun z =>
        let block := l.blockAt ⟨x, y, z⟩
        [BlockId.nether_portal, .end_portal, .end_gateway].contains block.id

/-- `PistonMovingBlockEntity.moveEntityByPiston` for the primed TNT with the given index:
`Entity.move(MoverType.PISTON, delta)`, where the movement is limited to 0.51 a game tick along
each axis (`Entity.limitPistonMovement`) and the blocks that move in `pistonDirection` are not
in the way, followed by the effects of the blocks between the old position and the new one
(`Entity.applyEffectsFromBlocks(previousPos, position())`). The movement is not kept for the
entity's own tick (`removeLatestMovementRecording`); when the piston moved the entity by nothing,
that takes off the movement recorded before it (`Entities.Tnt.movementThisTick`), as in the
game. -/
def moveByPiston (index : Nat) (delta : Vec3) (pistonDirection : Direction) : M Unit := do
  let some e := (← get).entity? index | return
  let .tnt d := e.data | return
  let (delta, p) := Entity.limitPistonMovement (← get).gameTime
    { pistonDeltas := d.pistonDeltas, pistonDeltasGameTime := d.pistonDeltasGameTime } delta
  let d := { d with pistonDeltas := p.pistonDeltas, pistonDeltasGameTime := p.pistonDeltasGameTime }
  Level.modifyEntity index fun e => { e with data := .tnt d }
  let mut recorded := false
  if !(delta == Vec3.zero) then
    let (base, d, made) ← move index e.base d delta (some pistonDirection)
    recorded := made.isSome
    Level.modifyEntity index fun e => { e with base := base, data := .tnt d }
    if touchesUnmodelled (← get) e.base.pos base.pos then Level.setOverflow
  -- `removeLatestMovementRecording`: the piston's own movement, or the one before it
  if !recorded then
    Level.modifyEntity index fun e =>
      match e.data with
      | .tnt d => { e with data := .tnt { d with movementThisTick := d.movementThisTick.dropLast } }
      | _ => e
  let some moved := (← get).entity? index | return
  let .tnt d := moved.data | return
  let l ← get
  let effectPos :=
    if moved.base.onGround then some (getOnPosLegacy l moved.base.pos d.supportingBlock) else none
  Touch.applyEffectsFromBlocks dims index effectPos [⟨e.base.pos, moved.base.pos, none⟩]
    (fun _ => pure ())

/-- `Entity.updateFluidInteraction()` for the primed TNT with the given index, at the end of its
tick. In water the fall distance is reset; then water and lava push the entity. The entity is
always in its first tick as far as `Entity.firstTick` goes, so it makes no splash. -/
def updateFluidInteraction (index : Nat) : M Unit := do
  let some e := (← get).entity? index | return
  let .tnt d := e.data | return
  let found := Entity.Fluid.update (← get) (entityBox e.base.pos)
  let inWater := found.inWater
  let d := { d with wasTouchingWater := inWater }
  let d := if inWater then { d with fallDistance := 0.0 } else d
  Level.modifyEntity index fun e =>
    { e with base := { e.base with motion := found.push e.base.motion }, data := .tnt d }

/-- `PrimedTnt.tick()`. -/
def tick (index : Nat) : M Unit := do
  let some e := (← get).entity? index | return
  let .tnt d := e.data | return
  -- `applyGravity`
  let m := e.base.motion
  let gravity : Vec3 := ⟨m.x + 0.0, m.y + -0.04, m.z + 0.0⟩
  let (base, d, made) ← move index { e.base with motion := gravity } d gravity
  -- the movements made since the effects of blocks were last applied: those others made (the
  -- lid of a shulker box) since the last tick, then this one
  let movements := d.movementThisTick ++ made.toList
  let d := { d with movementThisTick := [] }
  Level.modifyEntity index fun e => { e with base := base, data := .tnt d }
  if touchesUnmodelled (← get) e.base.pos base.pos then Level.setOverflow
  -- `applyEffectsFromBlocks`: the block below is stepped on, the blocks on the way are told
  let l ← get
  let effectPos :=
    if base.onGround then some (getOnPosLegacy l base.pos d.supportingBlock) else none
  -- a primed TNT is immune to fire: lava and water on the way do nothing to it
  Touch.applyEffectsFromBlocks dims index effectPos
    (Touch.finalMovements movements e.base.pos base.pos) (fun _ => pure ())
  let some e := (← get).entity? index | return
  let .tnt d := e.data | return
  let motion := vscale e.base.motion (wide 0x3f7ae148)
  let motion := if e.base.onGround then vmul motion 0.7 (-0.5) 0.7 else motion
  let fuse := d.fuse - 1
  if fuse ≤ 0 then
    -- `discard()` and `explode()`
    Level.removeEntity index
    let pos := e.base.pos
    explode ⟨pos.x, pos.y + wide 0x3f7ae148 * 0.0625, pos.z⟩ (Float32.ofBits d.explosionPower)
      false .tnt { directSourceInWater := d.wasTouchingWater } (some index) (index + 1)
  else
    Level.modifyEntity index fun e =>
      { e with base := { e.base with motion := motion }, data := .tnt { d with fuse := fuse } }
    updateFluidInteraction index

/-- The behaviour of the entity. -/
def behaviour : EntityBehaviour := ⟨tick⟩

end Redstone.Entity.PrimedTnt
