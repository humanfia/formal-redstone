module

public import Redstone.Defs.Mechanics.Tick
public import Redstone.Defs.Block.Generated.Shapes
public import Redstone.Defs.Entity.Geometry
public import Redstone.Defs.Entity.Fluid

/-!
# How an entity touches blocks

Java classes: `Entity` (`applyEffectsFromBlocks`, `checkInsideBlocks`,
`collidedWithShapeMovingFrom`, `collidedWithFluid`), `InsideBlockEffectApplier`,
`BlockGetter` (`forEachBlockIntersectedBetween`,
`addCollisionsAlongTravel`, `getFurthestCorner`), `BlockPos` (`betweenClosed`,
`betweenCornersInDirection`), `BlockBehaviour.getEntityInsideCollisionShape`.

Once per tick, or more often, an entity tells the blocks that it touches them. The block it
stands on is stepped on (`Block.stepOn`). Then every movement the entity made since the last
time is gone through again: a movement made by `Entity.move` one axis after the other, any
other in a straight line. Along each stretch the game visits the blocks that the box of the
entity sweeps over, in a fixed order, and each of them whose shape the entity meets on the way
is told that the entity is inside it (`BlockBehaviour.entityInside`), once.

This is the one implementation of that for every entity unit of the model. A unit says what
its entity is like (`Dimensions`), which block it stands on and which movements it made; the
rest is here.

The shape a block is touched by (`getEntityInsideCollisionShape`) is the full cube for every
block but a few: tripwire and the end portal are touched by their outline, a filled cauldron by
its hollow shape, powder snow by its collision shape for the entity if it has one
(`insideShape`).

A block that holds a fluid is also told as a fluid, if the entity meets the box of the fluid
(`Entity.collidedWithFluid`, `FluidState.entityInside`). Fluids do not act at once: water asks
for the entity to be put out and lava for it to be set on fire and hurt, and these effects are
collected (`InsideBlockEffectApplier.StepBasedCollector`) and applied when all the movements
have been gone through, in the order of the steps of the walk and, inside a step, fire before
lava before water. Two kinds of block act through the same collector (`Collector.blockInside`):
fire and soul fire set the entity on fire and hurt it, and powder snow puts it out after a
burning entity has melted it. What an effect does depends on the kind of entity, so the unit
passes it in (`applyEffectsFromBlocks`); a unit that passes nothing sets `Level.overflow` when
its entity meets lava or fire.

A bubble column pushes the entities that are precisely inside it up or down
(`bubbleColumnInside`), which is how an item elevator works.

## What is left out

* Freezing (`FREEZE`, `CLEAR_FREEZE`: the ticks an entity has been in powder snow), the
  extinguishing of a filled cauldron, and rain putting out a burning entity. The steps that such
  blocks make in the collector are kept. A burning entity that meets a cauldron of water or
  powder snow, which would put it out and lose a level, sets `Level.overflow`.
* What a bubble column does to boats, which have rules of their own, and to mobs: such an
  entity in a column sets `Level.overflow`.
* The shapes of filled cauldrons, which are taken as full cubes. No reaction of a cauldron is
  modelled, so this changes nothing there.
-/

@[expose] public section

namespace Redstone

namespace Entity.Touch

open Entities (Movement)

/-! ### The order of the blocks -/

/-- `BlockPos.betweenCornersInDirection(x1, y1, z1, x2, y2, z2, direction)`: the block positions
of the box between two corners. The vertical axis changes slowest, then the horizontal axis
along which `direction` is larger, then the other one; along each axis the positions are gone
through in the sense of `direction`. -/
def betweenCornersInDirection (a b : Pos) (direction : Vec3) : List Pos :=
  let lo : Pos := ⟨min a.x b.x, min a.y b.y, min a.z b.z⟩
  let hi : Pos := ⟨max a.x b.x, max a.y b.y, max a.z b.z⟩
  let line (ax : Axis) : List Int :=
    let (l, h) : Int × Int :=
      match ax with
      | .x => (lo.x, hi.x)
      | .y => (lo.y, hi.y)
      | .z => (lo.z, hi.z)
    let count := (h - l + 1).toNat
    if direction.get ax ≥ 0.0 then (List.range count).map fun (i : Nat) => l + i
    else (List.range count).map fun (i : Nat) => h - i
  let pos (ax1 : Axis) (v1 : Int) (ax2 : Axis) (v2 : Int) (ax3 : Axis) (v3 : Int) : Pos :=
    let set (p : Pos) (ax : Axis) (v : Int) : Pos :=
      match ax with
      | .x => { p with x := v }
      | .y => { p with y := v }
      | .z => { p with z := v }
    set (set (set ⟨0, 0, 0⟩ ax1 v1) ax2 v2) ax3 v3
  match Phys.axisStepOrder direction with
  | [first, second, third] =>
    (line first).flatMap fun v1 => (line second).flatMap fun v2 =>
      (line third).map fun v3 => pos first v1 second v2 third v3
  | _ => []

/-- `BlockPos.betweenCornersInDirection(aabb, direction)`. -/
def betweenBoxCornersInDirection (box : AABB) (direction : Vec3) : List Pos :=
  betweenCornersInDirection ⟨Phys.floor box.minX, Phys.floor box.minY, Phys.floor box.minZ⟩
    ⟨Phys.floor box.maxX, Phys.floor box.maxY, Phys.floor box.maxZ⟩ direction

/-- `BlockGetter.getFurthestCorner(direction)`: the corner of the box that
`addCollisionsAlongTravel` follows, as three signs. -/
def furthestCorner (direction : Vec3) : Int × Int × Int :=
  let xDot := direction.x.abs
  let yDot := direction.y.abs
  let zDot := direction.z.abs
  let xSign : Int := if direction.x ≥ 0.0 then 1 else -1
  let ySign : Int := if direction.y ≥ 0.0 then 1 else -1
  let zSign : Int := if direction.z ≥ 0.0 then 1 else -1
  if xDot ≤ yDot && xDot ≤ zDot then (-xSign, -zSign, ySign)
  else if yDot ≤ zDot then (zSign, -ySign, -xSign)
  else (-ySign, xSign, -zSign)

/-- `Mth.frac`. -/
def frac (v : Float) : Float := v - Phys.ofInt (Phys.floor v)

/-- `Mth.sign`. -/
def sign (v : Float) : Int := if v == 0.0 then 0 else if v > 0.0 then 1 else -1

/-- `Mth.clamp` on doubles. -/
def clamp (v lo hi : Float) : Float := if v < lo then lo else Phys.min v hi

/-- The lower bound `block + 1.0E-5F` of `addCollisionsAlongTravel`, which the game computes in
`float`. -/
def lowerEdge (block : Int) : Float :=
  ((Phys.ofInt block).toFloat32 + Float32.ofBits 0x3727c5ac).toFloat

/-- The state of the walk of `addCollisionsAlongTravel`. -/
structure Walk where
  /-- The block the followed corner is in. -/
  corner : Pos
  tX : Float
  tY : Float
  tZ : Float
  /-- The number of blocks the corner has entered. -/
  iterations : Nat := 0
  /-- The blocks found so far, last first, each with the iteration that found it. -/
  found : List (Pos × Nat) := []
  /-- The blocks found by the caller before the walk. -/
  visited : List Pos

/-- `BlockGetter.addCollisionsAlongTravel`: one corner of the box is followed along the
movement `delta` to its place in `box`, the box at the end. Each time the corner enters a block,
the blocks between that block and the one the opposite corner is in at that moment are found, in
the order of `betweenCornersInDirection`. Returns the blocks that are not in `visited`, each
with the number of the step that found it, and the number of steps. -/
def collisionsAlongTravel (visited : List Pos) (delta : Vec3) (box : AABB) :
    List (Pos × Nat) × Nat :=
  let sizeX := box.size .x
  let sizeY := box.size .y
  let sizeZ := box.size .z
  let (cx, cy, cz) := furthestCorner delta
  let centre := box.center
  let toCorner : Vec3 := ⟨centre.x + sizeX * 0.5 * Phys.ofInt cx,
    centre.y + sizeY * 0.5 * Phys.ofInt cy, centre.z + sizeZ * 0.5 * Phys.ofInt cz⟩
  let fromCorner := toCorner.sub delta
  let signX := sign delta.x
  let signY := sign delta.y
  let signZ := sign delta.z
  let maxValue := Phys.d 0x7fefffffffffffff
  let tDeltaX := if signX == 0 then maxValue else Phys.ofInt signX / delta.x
  let tDeltaY := if signY == 0 then maxValue else Phys.ofInt signY / delta.y
  let tDeltaZ := if signZ == 0 then maxValue else Phys.ofInt signZ / delta.z
  let start : Walk :=
    { corner := fromCorner.blockPos
      tX := tDeltaX * (if signX > 0 then 1.0 - frac fromCorner.x else frac fromCorner.x)
      tY := tDeltaY * (if signY > 0 then 1.0 - frac fromCorner.y else frac fromCorner.y)
      tZ := tDeltaZ * (if signZ > 0 then 1.0 - frac fromCorner.z else frac fromCorner.z)
      visited := visited }
  let step (w : Walk) : Walk :=
    let w :=
      if w.tX < w.tY then
        if w.tX < w.tZ then
          { w with corner := { w.corner with x := w.corner.x + signX }, tX := w.tX + tDeltaX }
        else { w with corner := { w.corner with z := w.corner.z + signZ }, tZ := w.tZ + tDeltaZ }
      else if w.tY < w.tZ then
        { w with corner := { w.corner with y := w.corner.y + signY }, tY := w.tY + tDeltaY }
      else { w with corner := { w.corner with z := w.corner.z + signZ }, tZ := w.tZ + tDeltaZ }
    let c := w.corner
    match (AABB.ofBlock c).clip fromCorner toCorner with
    | none => w
    | some hit =>
      let iterations := w.iterations + 1
      let hitX := clamp hit.x (lowerEdge c.x) (Phys.ofInt c.x + 1.0 - Phys.eps5f)
      let hitY := clamp hit.y (lowerEdge c.y) (Phys.ofInt c.y + 1.0 - Phys.eps5f)
      let hitZ := clamp hit.z (lowerEdge c.z) (Phys.ofInt c.z + 1.0 - Phys.eps5f)
      let opposite : Pos := ⟨Phys.floor (hitX - sizeX * Phys.ofInt cx),
        Phys.floor (hitY - sizeY * Phys.ofInt cy), Phys.floor (hitZ - sizeZ * Phys.ofInt cz)⟩
      (betweenCornersInDirection c opposite delta).foldl (init := { w with iterations }) fun w p =>
        if w.visited.contains p then w
        else { w with visited := p :: w.visited, found := (p, iterations) :: w.found }
  -- every step takes the corner one block further, and it ends within the movement
  let fuel := (Phys.floor delta.x.abs + Phys.floor delta.y.abs + Phys.floor delta.z.abs).toNat + 8
  let rec loop : Nat → Walk → Walk
    | 0, w => w
    | n + 1, w => if w.tX ≤ 1.0 || w.tY ≤ 1.0 || w.tZ ≤ 1.0 then loop n (step w) else w
  let w := loop fuel start
  (w.found.reverse, w.iterations)

/-- `BlockGetter.forEachBlockIntersectedBetween(from, to, aabbAtTarget, visitor)`: the blocks
that the box `box`, which is where the entity ends, went over on its way from `start` to
`stop`, in the order in which the game visits them, each with the number of its step. An entity
that hardly moved visits the blocks of its box (`BlockPos.betweenClosed`). Otherwise the blocks
of the box at the start come first, then those on the way, then those of the box at the end. -/
def blocksIntersectedBetween (start stop : Vec3) (box : AABB) : List (Pos × Nat) :=
  let travel := stop.sub start
  let small := Float32.ofBits 0x3727c5ac
  if travel.lengthSqr < (small * small).toFloat then box.blocks.map (·, 0)
  else
    let first := betweenBoxCornersInDirection (box.move (travel.mul (-1.0) (-1.0) (-1.0))) travel
    let (along, iterations) := collisionsAlongTravel first.reverse travel box
    let seen := first ++ along.map (·.1)
    let last := (betweenBoxCornersInDirection box travel).filter fun p => !seen.contains p
    first.map (·, 0) ++ along ++ last.map (·, iterations + 1)

/-! ### The shape a block is touched by -/

/-- `Entity.fallDistance` of an entity of a kind that keeps it. -/
def fallDistance (e : Entity) : Float :=
  match e.data with
  | .item d => d.phys.fallDistance
  | .fallingBlock d => d.phys.fallDistance
  | .experienceOrb d => d.phys.fallDistance
  | .tnt d => d.fallDistance
  | .minecart _ d => d.fallDistance
  | .projectile _ d => d.phys.fallDistance
  | _ => 0.0

/-- `BlockState.getEntityInsideCollisionShape`: the boxes of the shape by which an entity
touches the block, in the coordinates of the block; `none` stands for the full cube
(`Shapes.block()`), which every entity that visits the block touches. Tripwire and the end
portal are touched by their outline. -/
def insideShape (b : Block) (e : Option Entity := none) : Option (List AABB) :=
  if b.is .tripwire || b.is .end_portal then
    some (AABB.listOfBits (Block.shapeBits.getD b.attrs.outline #[]).toList)
  else if b.is .powder_snow then
    -- `PowderSnowBlock.getEntityInsideCollisionShape`: the collision shape for the entity, or
    -- the full cube where that is empty. An entity that has fallen more than two and a half
    -- blocks is carried by nine tenths of the block; otherwise the shape is the full cube for
    -- a falling block and empty for the other entities of the model
    match e with
    | some e =>
      if fallDistance e > 2.5 then some [⟨0.0, 0.0, 0.0, 1.0, Phys.f 0x3f666666, 1.0⟩]
      else none
    | none => none
  else none

/-- `Entity.collidedWithShapeMovingFrom(from, to, aabbs)` for the shape of the block at `p`: the
entity `e` of size `dims`, going from `start` to `stop`, meets the block. -/
def collidedWithBlock (dims : Dimensions) (b : Block) (p : Pos) (start stop : Vec3)
    (e : Option Entity := none) : Bool :=
  match insideShape b e with
  | none => true
  | some parts =>
    (dims.box start).collidedAlongVector (stop.sub start) (parts.map (·.atBlock p))

/-- `Entity.collidedWithFluid(fluidState, blockPos, from, to)`: the entity of size `dims`,
going from `start` to `stop`, meets the fluid `s` of the block at `p`. -/
def collidedWithFluid (l : Level) (dims : Dimensions) (s : FluidState) (p : Pos)
    (start stop : Vec3) : Bool :=
  !s.isEmpty && (dims.box start).collidedAlongVector (stop.sub start) [l.fluidBox p s]

/-! ### The effects of fluids -/

/-- An effect that a fluid asks for (`InsideBlockEffectType` and the calls that
`LavaFluid.entityInside` queues behind one). -/
inductive FluidEffect
  /-- `InsideBlockEffectType.LAVA_IGNITE`: `Entity.lavaIgnite`. -/
  | lavaIgnite
  /-- `Entity.lavaHurt`, which lava runs after `LAVA_IGNITE`, once for every block of lava. -/
  | lavaHurt
  /-- `InsideBlockEffectType.EXTINGUISH`: `Entity.clearFire`. -/
  | extinguish
  /-- `InsideBlockEffectType.FIRE_IGNITE`: `BaseFireBlock.fireIgnite`. -/
  | fireIgnite
  /-- `Entity.hurt(damageSources().inFire(), damage)`, which a block of fire runs after
  `FIRE_IGNITE`, once for every block of fire: 1 point for fire, 2 for soul fire. -/
  | fireHurt (damage : Nat)
  /-- What powder snow runs before `EXTINGUISH`: an entity that burns destroys the powder snow
  at the position. -/
  | meltPowderSnow (p : Pos)
  deriving DecidableEq, Repr

/-- `InsideBlockEffectApplier.StepBasedCollector`, for the effects of fluids. -/
structure Collector where
  /-- `lastStep`. -/
  lastStep : Int := -1
  /-- The blocks of lava met in the current step. -/
  lava : Nat := 0
  /-- Water was met in the current step, or a block that asks for `EXTINGUISH` (powder snow). -/
  water : Bool := false
  /-- The blocks of fire met in the current step: the damage of each, last first. -/
  fire : List Nat := []
  /-- The blocks of powder snow met in the current step, last first. -/
  snow : List Pos := []
  /-- `finalEffects`, last first. -/
  final : List FluidEffect := []

namespace Collector

/-- `flushStep`: the effects of the step are queued in the order of `InsideBlockEffectType`:
`FIRE_IGNITE` with what runs after it, then `LAVA_IGNITE` with what runs after it, then what
runs before `EXTINGUISH` and `EXTINGUISH` itself. -/
def flushStep (c : Collector) : Collector :=
  let fire :=
    if c.fire.isEmpty then [] else .fireIgnite :: c.fire.reverse.map FluidEffect.fireHurt
  let lava := if c.lava > 0 then .lavaIgnite :: List.replicate c.lava FluidEffect.lavaHurt else []
  let water :=
    c.snow.reverse.map FluidEffect.meltPowderSnow ++
      (if c.water then [FluidEffect.extinguish] else [])
  { c with lava := 0, water := false, fire := [], snow := []
           final := (fire ++ lava ++ water).reverse ++ c.final }

/-- `advanceStep(step)`. -/
def advanceStep (c : Collector) (step : Int) : Collector :=
  if c.lastStep != step then { c with lastStep := step }.flushStep else c

/-- `FluidState.entityInside`: water asks for `EXTINGUISH`, lava for `LAVA_IGNITE` followed by
`lavaHurt`. (Lava also asks for `CLEAR_FREEZE`; freezing is not modelled.) -/
def fluidInside (c : Collector) (s : FluidState) : Collector :=
  if s.fluid.isWater then { c with water := true }
  else if s.fluid.isLava then { c with lava := c.lava + 1 }
  else c

/-- What the `entityInside` of the block `b` at `p` asks of the collector: fire and soul fire
ask for `FIRE_IGNITE` and hurt the entity afterwards (`BaseFireBlock.entityInside`); powder snow
asks for `EXTINGUISH`, before which an entity that burns destroys it
(`PowderSnowBlock.entityInside`). (`FREEZE` and `CLEAR_FREEZE` are left out: freezing is not
modelled.) -/
def blockInside (c : Collector) (b : Block) (p : Pos) : Collector :=
  if b.is .fire then { c with fire := 1 :: c.fire }
  else if b.is .soul_fire then { c with fire := 2 :: c.fire }
  else if b.is .powder_snow then { c with water := true, snow := p :: c.snow }
  else c

/-- The effects that `applyAndClear` applies, in order. -/
def effects (c : Collector) : List FluidEffect := c.flushStep.final.reverse

end Collector

/-- The entity burns, as far as the model knows: `Entity.remainingFireTicks` is positive. Lava
and fire set an entity on fire in the model, and only the kinds that keep the ticks. -/
def burning (e : Entity) : Bool :=
  match e.data with
  | .item d => d.phys.remainingFireTicks > 0
  | .fallingBlock d => d.phys.remainingFireTicks > 0
  | .experienceOrb d => d.phys.remainingFireTicks > 0
  | .minecart _ d => d.remainingFireTicks > 0
  | .projectile _ d => d.fire > 0
  | _ => false

/-- What a unit that does not say what fluids and fire do to its entity with index `i` gets:
lava and fire, which would set the entity on fire and hurt it, set `Level.overflow`. Being put
out, and melting powder snow, do nothing to an entity that does not burn; for one that does
(lava or fire lit it in its own tick) they set `Level.overflow` as well. -/
def unmodelledFluidEffects (i : Nat) (effects : List FluidEffect) : M Unit := do
  let harmless : FluidEffect → Bool
    | .extinguish | .meltPowderSnow _ => true
    | _ => false
  if effects.any (!harmless ·) then Level.setOverflow
  else if !effects.isEmpty && (((← get).entity? i).any burning) then Level.setOverflow

/-- The blocks whose `entityInside` does something to a burning entity that the model does not
have: a cauldron of water or of powder snow puts it out and loses a level. -/
def reactsToBurning (b : Block) : Bool :=
  b.is .water_cauldron || b.is .powder_snow_cauldron

/-! ### Bubble columns -/

/-- `BubbleColumnBlock.entityInside` for an entity that is precisely inside the column at `p`
(`isPrecise`), which pulls down if `dragDown` and pushes up otherwise.

With nothing above the column (no collision shape and no fluid) the entity is at the surface
(`Entity.onAboveBubbleColumn`): its vertical speed changes by `-0.03`, down to `-0.9`, or by
`0.1`, up to `1.8`, and the splash takes eight numbers from the level's random number generator
(`sendBubbleColumnParticles`). Otherwise it is inside (`onInsideBubbleColumn`): the speed
changes by `-0.03`, down to `-0.3`, or by `0.06`, up to `0.7`, and its fall distance is reset.

This is what `Entity` does, and so what items, falling blocks, experience orbs, primed TNT and
minecarts do. A projectile (`Projectile.onAboveBubbleColumn`, `onInsideBubbleColumn`) gains the
same speeds without the bounds, `-0.03` or `0.1` at the surface and `-0.03` or `0.06` inside;
an arrow in the ground does not.
Boats do something else, and mobs are not moved by the model: any other entity sets
`Level.overflow`. -/
def bubbleColumnInside (i : Nat) (dragDown : Bool) (p : Pos) : M Unit := do
  let l ← get
  let some e := l.entity? i | return
  let modelled :=
    match e.data with
    | .item _ | .fallingBlock _ | .experienceOrb _ | .tnt _ | .minecart _ _
    | .projectile _ _ => true
    | _ => false
  if !modelled then
    Level.setOverflow
    return
  let above := l.blockAt (p.step .up)
  -- the shape of a block that a piston is moving comes from its block entity
  if above.is .moving_piston then Level.setOverflow
  let nothingAbove := above.attrs.collision == 0 && above.fluidState.isEmpty
  let m := e.base.motion
  if let .projectile type d := e.data then
    -- `AbstractArrow.onInsideBubbleColumn`, `onAboveBubbleColumn`: not for an arrow in the ground
    if d.inGround then return
    let yd :=
      if nothingAbove then (if dragDown then m.y + -0.03 else m.y + 0.1)
      else if dragDown then m.y + -0.03 else m.y + 0.06
    -- `resetFallDistance` inside the column
    let d := if nothingAbove then d else { d with phys := { d.phys with fallDistance := 0 } }
    Level.modifyEntity i fun e =>
      { e with base := { e.base with motion := ⟨m.x + 0.0, yd, m.z + 0.0⟩ }
               data := .projectile type d }
    if nothingAbove then
      for _ in List.range 8 do
        modify fun l => { l with random := l.random.nextDouble53.2 }
    return
  if nothingAbove then
    let yd := if dragDown then Phys.max (-0.9) (m.y - 0.03) else Phys.min 1.8 (m.y + 0.1)
    Level.modifyEntity i fun e => { e with base := { e.base with motion := ⟨m.x, yd, m.z⟩ } }
    -- four particles, each at two random offsets (`nextDouble`)
    for _ in List.range 8 do
      modify fun l => { l with random := l.random.nextDouble53.2 }
  else
    let yd := if dragDown then Phys.max (-0.3) (m.y - 0.03) else Phys.min 0.7 (m.y + 0.06)
    Level.modifyEntity i fun e =>
      { e.resetFallDistance with base := { e.base with motion := ⟨m.x, yd, m.z⟩ } }

/-! ### Telling the blocks -/

/-- `Entity.checkInsideBlocks(from, to, effectCollector, visitedBlocks, maxMovementIterations)`
for the entity with index `i`: the blocks on the way from `start` to `stop` that the entity
meets, and that are not in `visited` yet, are told that the entity is inside them, and the
fluids it meets add their effects to the collector `effects`. The walk ends when the entity is
gone, or at step `maxIterations`. Returns the blocks told so far, the collector and the number
of steps made. -/
def checkInsideBlocksBetween (dims : Dimensions) (i : Nat) (start stop : Vec3) (visited : List Pos)
    (effects : Collector) (maxIterations : Int) : M (List Pos × Collector × Int) := do
  let box := (dims.box stop).deflate Phys.eps5f
  -- `from.distanceToSqr(to) > Mth.square(0.9999900000002526)`
  let travel := stop.sub start
  let far := Phys.d 0x3fefffeb074a8000
  let movedFar := travel.lengthSqr > far * far
  let mut visited := visited
  let mut effects := effects
  let mut iterations : Nat := 0
  for (p, iteration) in blocksIntersectedBetween start stop box do
    if ((← get).entity? i).isNone then break
    if (iteration : Int) ≥ maxIterations then break
    iterations := iteration
    let state ← Level.getBlock p
    if !state.isAir then
      let insideBlock := collidedWithBlock dims state p start stop ((← get).entity? i)
      let fluid := state.fluidState
      let insideFluid := collidedWithFluid (← get) dims fluid p start stop
      if (insideBlock || insideFluid) && !visited.contains p then
        visited := p :: visited
        if insideBlock then
          effects := (effects.advanceStep iteration).blockInside state p
          if reactsToBurning state && (((← get).entity? i).any burning) then Level.setOverflow
          if let .bubbleColumn column := state then
            -- `isPrecise`: the entity came a long way, or its box at the end reaches the block
            if movedFar || box.intersects (AABB.ofBlock p) then
              bubbleColumnInside i column.drag p
          (← Level.behaviour state).entityInside p i
        if insideFluid then
          effects := (effects.advanceStep iteration).fluidInside fluid
  return (visited, effects, (iterations : Int) + 1)

/-- `Entity.checkInsideBlocks(movements, effectCollector)` for the entity with index `i`. A
movement that `Entity.move` made is gone through one axis after the other, in the order in which
the movement that was asked for is resolved; any other movement in a straight line. At most 16
steps are made for one movement; if they are used up, the blocks at its end are visited.
Returns the effects that the fluids on the way asked for, in the order in which they are to be
applied. -/
def checkInsideBlocks (dims : Dimensions) (i : Nat) (movements : List Movement) :
    M (List FluidEffect) := do
  let mut visited : List Pos := []
  let mut effects : Collector := {}
  for movement in movements do
    let delta := movement.stop.sub movement.start
    let mut left : Int := 16
    match movement.original with
    | some original =>
      if delta.lengthSqr > 0.0 then
        let mut pos := movement.start
        for ax in Phys.axisStepOrder original do
          let axisMove := delta.get ax
          if axisMove != 0.0 then
            -- `Vec3.relative(axis.getPositive(), axisMove)`
            let target : Vec3 :=
              match ax with
              | .x => ⟨pos.x + axisMove * 1.0, pos.y + axisMove * 0.0, pos.z + axisMove * 0.0⟩
              | .y => ⟨pos.x + axisMove * 0.0, pos.y + axisMove * 1.0, pos.z + axisMove * 0.0⟩
              | .z => ⟨pos.x + axisMove * 0.0, pos.y + axisMove * 0.0, pos.z + axisMove * 1.0⟩
            let (v, c, used) ← checkInsideBlocksBetween dims i pos target visited effects left
            visited := v
            effects := c
            left := left - used
            pos := target
      else
        let (v, c, used) ←
          checkInsideBlocksBetween dims i movement.start movement.stop visited effects 16
        visited := v
        effects := c
        left := left - used
    | none =>
      let (v, c, used) ←
        checkInsideBlocksBetween dims i movement.start movement.stop visited effects 16
      visited := v
      effects := c
      left := left - used
    if left ≤ 0 then
      let (v, c, _) ←
        checkInsideBlocksBetween dims i movement.stop movement.stop visited effects 1
      visited := v
      effects := c
  return effects.effects

/-- `Entity.applyEffectsFromBlocks(movements)` for the entity with index `i`, which is of size
`dims` and is affected by blocks (it is alive and has physics). `effectPos` is the block the
entity stands on (`getOnPosLegacy`) if it is on the ground: that block is stepped on
(`Block.stepOn`). Then the blocks met during the movements are told that the entity is inside
them, and at the end the effects that the fluids on the way asked for are handed to
`fluidEffects`, which applies them to the entity (`insideEffectCollector.applyAndClear`). -/
def applyEffectsFromBlocks (dims : Dimensions) (i : Nat) (effectPos : Option Pos)
    (movements : List Movement)
    (fluidEffects : List FluidEffect → M Unit := unmodelledFluidEffects i) : M Unit := do
  if ((← get).entity? i).isNone then return
  if let some p := effectPos then
    (← Level.behaviour (← Level.getBlock p)).stepOn p i
  fluidEffects (← checkInsideBlocks dims i movements)

/-- The movements for which `Entity.applyEffectsFromBlocks()` applies the effects of blocks:
those made since the last time, followed by the way from the end of the last one to where the
entity is now if it is not there; with no movement made, the way from `old`, where the entity
was when its tick began (`oldPosition`), to where it is. -/
def finalMovements (made : List Movement) (old pos : Vec3) : List Movement :=
  match made.getLast? with
  | none => [⟨old, pos, none⟩]
  | some last =>
    let d := last.stop.sub pos
    if d.lengthSqr > (Float32.ofBits 0x2edbe6fe).toFloat then made ++ [⟨last.stop, pos, none⟩]
    else made

end Entity.Touch

end Redstone
