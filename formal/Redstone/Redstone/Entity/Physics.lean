module

public import Redstone.Mechanics.Tick
public import Redstone.Block.Generated.Shapes
public import Redstone.Entity.Touch
public import Redstone.Entity.Push
public import Redstone.Component.Sculk

/-!
# Entity physics

How an entity moves through the blocks of the world: `Entity.move` with `Entity.collide`,
`Shapes.collide` and `VoxelShape.collide`, the supporting block, fall distance, the bounce of
`restituteMovementAfterCollisions`, gravity, and the effects of the blocks an entity touches
(through `Redstone.Entity.Touch`), and what fluids do to it: `Entity.updateFluidInteraction`
(through `Redstone.Entity.Fluid`) and the fire that lava sets.

The arithmetic is that of the game: every operation on `double` and `float` values is done in
the same order, so results agree bit for bit. Constants that are not exactly representable are
given by their bits.

## What is left out

* The ray that `Entity.move` casts for an entity that falls fast, which ends the fall when it
  meets water: such an entity with a fluid on its way sets `Level.overflow`.
* Lightning setting an entity on fire, and rain. (Lava and blocks of fire set an entity on
  fire and hurt it: `applyFluidEffects`.)
* The world border. The entities that stand in the way of others (boats, shulkers) are obstacles
  as far as `Redstone.Entity.Push` knows their boxes; see there for what sets `Level.overflow`.
* Stepping up (`Entity.maxUpStep`), which is zero for the entities modelled here.
* The collision shape of a shulker box comes from its block entity, with the lid
  (`Level.shulkerBoxShape`), in `blockCollisions`; the other callers of `collisionUnmodelled`
  still count a shulker box as a shape the model does not have. The shapes that depend on the
  entity (powder snow, scaffolding) are modelled
  for the entity that asks (`Block.collisionShapeFor`, with the `CollisionContext` of the
  entity, or the empty one where the game asks without an entity). The shapes that are shifted
  by the position of the block (bamboo, pointed dripstone, sulfur spikes) are modelled
  (`Block.shapeOffset?`). The shape of a block that a piston is moving is modelled
  (`Level.movingPistonShape`), unless the moved block is one whose shape is not.
* The box of an entity is always taken as a shape with its own coordinates. The game snaps a
  box that lies in the unit cube on multiples of one eighth to that grid, with a tolerance.
* Of the blocks whose `fallOn` does more than pass the fall on to the entity, what they do to
  a living entity (farmland is trampled, turtle eggs break). For the entities of the model
  farmland draws a random number and powder snow does not pass the fall on (`finishMove`).

## Scenarios

`conformance/data/scenarios/entity-leftovers` (written by
`conformance/data/palettes/entity_leftovers_gen.py`) has what blocks do to the entities beyond
stopping them: streams of flowing water, bubble columns, fire, cactus, powder snow, cobwebs,
scaffolding, farmland that turns to dirt under an entity (`Level.pushEntityUp`), and entities that
leave the chunks whose entities are ticked.
-/

@[expose] public section

namespace Redstone


/-! ### Shapes -/

/-- The shape of a block (`VoxelShape`), relative to the block: its boxes, and the coordinates
of its grid along each axis, in increasing order. These coordinates cut space into cells; a
cell is full when it lies in one of the boxes. -/
structure Shape where
  boxes : List AABB
  xs : Array Float
  ys : Array Float
  zs : Array Float

namespace Shape

/-- Inserts a coordinate into an increasing list, unless it is there. -/
def insertCoord (v : Float) : List Float → List Float
  | [] => [v]
  | c :: cs => if v < c then v :: c :: cs else if v == c then c :: cs else c :: insertCoord v cs

/-- The shape with the given boxes, on the grid made by the faces of the boxes. -/
def ofBoxes (boxes : List AABB) : Shape where
  boxes := boxes
  xs := (boxes.foldl (fun cs b => insertCoord b.maxX (insertCoord b.minX cs)) []).toArray
  ys := (boxes.foldl (fun cs b => insertCoord b.maxY (insertCoord b.minY cs)) []).toArray
  zs := (boxes.foldl (fun cs b => insertCoord b.maxZ (insertCoord b.minZ cs)) []).toArray

/-- The shape number `i` of the table generated from the server. A collision shape has the grid
that the game gives it; for any other shape the grid is made by the faces of its boxes. -/
def ofIndex (i : Nat) : Shape :=
  let boxes := AABB.listOfBits (Block.shapeBits.getD i #[]).toList
  match Block.shapeGridBits.getD i #[] with
  | #[xs, ys, zs] => ⟨boxes, xs.map .ofBits, ys.map .ofBits, zs.map .ofBits⟩
  | _ => ofBoxes boxes

/-- `VoxelShape.isEmpty`. -/
def isEmpty (s : Shape) : Bool := s.boxes.isEmpty

/-- `VoxelShape.move(state.getOffset(pos))` of a shape of the shape table: every coordinate of
the grid and of the boxes is shifted the same way. -/
def offset (s : Shape) (o : ShapeOffset) : Shape where
  boxes := s.boxes.map o.box
  xs := s.xs.map (o.apply .x)
  ys := s.ys.map (o.apply .y)
  zs := s.zs.map (o.apply .z)

/-- The shape is `Shapes.block()`, the full cube. -/
def isBlock (s : Shape) : Bool :=
  match s.boxes with
  | [b] => b.minX.toBits == 0 && b.minY.toBits == 0 && b.minZ.toBits == 0 &&
    b.maxX == 1 && b.maxY == 1 && b.maxZ == 1
  | _ => false

/-- `VoxelShape.getCoords(axis)`. -/
def coords (s : Shape) : Axis → Array Float
  | .x => s.xs
  | .y => s.ys
  | .z => s.zs

/-- `DiscreteVoxelShape.getSize(axis)`: the number of cells along an axis. -/
def size (s : Shape) (ax : Axis) : Int := ((s.coords ax).size : Int) - 1

/-- `DiscreteVoxelShape.isFullWide(x, y, z)`: the cell with these indices exists and is full. -/
def isFullWide (s : Shape) (i j k : Int) : Bool :=
  if i < 0 || j < 0 || k < 0 then false else
  match s.xs[i.toNat]?, s.xs[i.toNat + 1]?, s.ys[j.toNat]?, s.ys[j.toNat + 1]?,
    s.zs[k.toNat]?, s.zs[k.toNat + 1]? with
  | some x0, some x1, some y0, some y1, some z0, some z1 =>
    s.boxes.any fun b =>
      b.minX ≤ x0 && x1 ≤ b.maxX && b.minY ≤ y0 && y1 ≤ b.maxY && b.minZ ≤ z0 && z1 ≤ b.maxZ
  | _, _, _, _, _, _ => false

/-- `isFullWide` with the first index along `ax` and the other two along the remaining axes. -/
def isFullAlong (s : Shape) (ax : Axis) (a b c : Int) : Bool :=
  match ax with
  | .x => s.isFullWide a b c
  | .y => s.isFullWide b a c
  | .z => s.isFullWide b c a

/-- `VoxelShape.min(axis)` of a shape that is not empty. -/
def min (s : Shape) (ax : Axis) : Float :=
  match s.boxes with
  | [] => 0
  | b :: bs => bs.foldl (fun m c => if c.min ax < m then c.min ax else m) (b.min ax)

/-- `VoxelShape.max(axis)` of a shape that is not empty. -/
def max (s : Shape) (ax : Axis) : Float :=
  match s.boxes with
  | [] => 0
  | b :: bs => bs.foldl (fun m c => if c.max ax > m then c.max ax else m) (b.max ax)

/-- `BlockState.hasLargeCollisionShape`: the shape reaches outside its block. -/
def isLarge (s : Shape) : Bool :=
  !s.isEmpty && [Axis.x, Axis.y, Axis.z].any fun ax => s.min ax < 0 || s.max ax > 1

/-- `Shapes.block()`, the full cube. -/
def block : Shape := ⟨[⟨0.0, 0.0, 0.0, 1.0, 1.0, 1.0⟩], #[0.0, 1.0], #[0.0, 1.0], #[0.0, 1.0]⟩

/-- `PowderSnowBlock.FALLING_COLLISION_SHAPE`, `Shapes.box(0, 0, 0, 1, 0.9F, 1)`: its top is not
on the grid of eighths, so the shape has one cell between the faces of the box. -/
def powderSnowFalling : Shape :=
  ⟨[⟨0.0, 0.0, 0.0, 1.0, Phys.f 0x3f666666, 1.0⟩], #[0.0, 1.0], #[0.0, Phys.f 0x3f666666],
    #[0.0, 1.0]⟩

/-- `ScaffoldingBlock.SHAPE_UNSTABLE_BOTTOM`, `Block.column(16, 0, 2)`: the lowest eighth of the
block, on a grid of eighths along the vertical axis. -/
def scaffoldingUnstableBottom : Shape :=
  ⟨[⟨0.0, 0.0, 0.0, 1.0, 0.125, 1.0⟩], #[0.0, 1.0],
    #[0.0, 0.125, 0.25, 0.375, 0.5, 0.625, 0.75, 0.875, 1.0], #[0.0, 1.0]⟩

end Shape

/-- What `EntityCollisionContext` knows about the entity that asks for a collision shape, as far
as the blocks need it whose shape depends on the entity (powder snow, scaffolding). None of the
entities the model moves is living, walks on powder snow or descends (`isDescending`). -/
structure CollisionContext where
  /-- `Entity.fallDistance`. -/
  fallDistance : Float
  /-- The entity is a `FallingBlockEntity`. -/
  fallingBlock : Bool
  /-- `entityBottom`: `Entity.getY()` when the context is made. -/
  entityBottom : Float

/-- `CollisionContext.empty()`, the context of a question that no entity asks
(`Level.noCollision(box)`): powder snow has no shape, and every entity counts as above a
block (`isAbove` answers with its default), so scaffolding has its full shape. -/
def CollisionContext.empty : CollisionContext := ⟨0.0, false, Phys.d 0x7ff0000000000000⟩

/-- `CollisionContext.of(entity)`, for the entity as it is now. -/
def Entity.collisionContext (e : Entity) : CollisionContext :=
  let y := e.base.pos.y
  match e.data with
  | .item d => ⟨d.phys.fallDistance, false, y⟩
  | .fallingBlock d => ⟨d.phys.fallDistance, true, y⟩
  | .experienceOrb d => ⟨d.phys.fallDistance, false, y⟩
  | .tnt d => ⟨d.fallDistance, false, y⟩
  | .minecart _ d => ⟨d.fallDistance, false, y⟩
  | .projectile _ d => ⟨d.phys.fallDistance, false, y⟩
  | _ => ⟨0.0, false, y⟩

/-- The two axes other than `ax`. -/
def Axis.others : Axis → Axis × Axis
  | .x => (.y, .z)
  | .y => (.x, .z)
  | .z => (.x, .y)

/-- The coordinate of a block position along an axis, as a `double`. -/
def Pos.coord (p : Pos) : Axis → Float
  | .x => Phys.ofInt p.x
  | .y => Phys.ofInt p.y
  | .z => Phys.ofInt p.z

/-- A shape placed at a block position (`VoxelShape.move(pos)`). Its coordinates are those of
the shape plus the position. -/
structure PlacedShape where
  shape : Shape
  pos : Pos

namespace PlacedShape

/-- `VoxelShape.get(axis, i)` of the moved shape. -/
def get (s : PlacedShape) (ax : Axis) (i : Int) : Float :=
  ((s.shape.coords ax)[i.toNat]?).getD 0 + s.pos.coord ax

/-- `VoxelShape.findIndex(axis, coord)`: the index of the cell that contains `coord`, which is
`-1` below the shape and the number of cells above it. -/
def findIndex (s : PlacedShape) (ax : Axis) (coord : Float) : Int :=
  let off := s.pos.coord ax
  (((s.shape.coords ax).toList.takeWhile fun c => !(coord < c + off)).length : Int) - 1

/-- The integers from `lo` to `hi - 1`. -/
def range (lo hi : Int) : List Int := (List.range (hi - lo).toNat).map fun (i : Nat) => lo + i

/-- `VoxelShape.collide(axis, moving, distance)`: how far the box `moving` can travel along
`ax`, at most `distance`, before it meets the shape. -/
def collide (s : PlacedShape) (ax : Axis) (moving : AABB) (distance : Float) : Float :=
  if s.shape.isEmpty then distance
  else if distance.abs < Phys.eps7 then 0.0
  else
    let (bx, cx) := ax.others
    let maxA := moving.max ax
    let minA := moving.min ax
    let aMin := s.findIndex ax (minA + Phys.eps7)
    let aMax := s.findIndex ax (maxA - Phys.eps7)
    let bMin := Max.max 0 (s.findIndex bx (moving.min bx + Phys.eps7))
    let bMax := Min.min (s.shape.size bx) (s.findIndex bx (moving.max bx - Phys.eps7) + 1)
    let cMin := Max.max 0 (s.findIndex cx (moving.min cx + Phys.eps7))
    let cMax := Min.min (s.shape.size cx) (s.findIndex cx (moving.max cx - Phys.eps7) + 1)
    let full (a : Int) : Bool :=
      (range bMin bMax).any fun b => (range cMin cMax).any fun c => s.shape.isFullAlong ax a b c
    if distance > 0 then
      match (range (aMax + 1) (s.shape.size ax)).find? full with
      | some a =>
        let newDistance := s.get ax a - maxA
        if newDistance ≥ -Phys.eps7 then Phys.min distance newDistance else distance
      | none => distance
    else if distance < 0 then
      match (range 0 aMin).reverse.find? full with
      | some a =>
        let newDistance := s.get ax (a + 1) - minA
        if newDistance ≤ Phys.eps7 then Phys.max distance newDistance else distance
      | none => distance
    else distance

/-- The merged cells of an `IndirectMerger` for two coordinate lists, when neither list matters
on its own (the operation is `BooleanOp.AND`): for each merged cell, the cell of the first list
and the cell of the second list it lies in. The state is the next index in each list, the last
coordinate written, and the points written so far, last first. -/
def indirectLoop (first second : Array Float) :
    Nat → Nat → Nat → Option Float → List (Int × Int) → List (Int × Int)
  | 0, _, _, _, out => out
  | fuel + 1, fi, si, last, out =>
    let ranOutOfFirst := fi ≥ first.size
    let ranOutOfSecond := si ≥ second.size
    if ranOutOfFirst && ranOutOfSecond then out
    else
      let choseFirst := !ranOutOfFirst &&
        (ranOutOfSecond || first[fi]?.getD 0 < second[si]?.getD 0 + Phys.eps7)
      if choseFirst && (si == 0 || ranOutOfSecond) then
        indirectLoop first second fuel (fi + 1) si last out
      else if !choseFirst && (fi == 0 || ranOutOfFirst) then
        indirectLoop first second fuel fi (si + 1) last out
      else
        let fi := if choseFirst then fi + 1 else fi
        let si := if choseFirst then si else si + 1
        let nextValue := if choseFirst then first[fi - 1]?.getD 0 else second[si - 1]?.getD 0
        let entry : Int × Int := ((fi : Int) - 1, (si : Int) - 1)
        if last.any (· ≥ nextValue - Phys.eps7) then
          indirectLoop first second fuel fi si last (entry :: out.tail)
        else indirectLoop first second fuel fi si (some nextValue) (entry :: out)

/-- `IndexMerger.forMergedIndexes` of the merger that `Shapes.createIndexMerger` builds for two
coordinate lists that overlap: the pairs of cells that the merged cells lie in. -/
def mergedCells (first second : Array Float) : List (Int × Int) :=
  if first.size == second.size &&
      (first.toList.zip second.toList).all (fun (a, b) => a.toBits == b.toBits) then
    (List.range (first.size - 1)).map fun (i : Nat) => ((i : Int), (i : Int))
  else
    let points := (indirectLoop first second (first.size + second.size + 1) 0 0 none []).reverse
    points.dropLast

/-- `Shapes.joinIsNotEmpty(shape, Shapes.create(box), BooleanOp.AND)`: the shape and the box
overlap. The box is taken with its own coordinates; the game snaps a box that lies in the unit
cube on multiples of one eighth to that grid. -/
def intersectsBox (s : PlacedShape) (box : AABB) : Bool :=
  let axes := [Axis.x, Axis.y, Axis.z]
  if s.shape.isEmpty then false
  else if axes.any fun ax => box.max ax - box.min ax < Phys.eps7 then false
  else if axes.any fun ax =>
      s.shape.max ax + s.pos.coord ax < box.min ax - Phys.eps7 ||
        box.max ax < s.shape.min ax + s.pos.coord ax - Phys.eps7 then false
  else
    let cells (ax : Axis) : List Int :=
      let moved := (s.shape.coords ax).map (· + s.pos.coord ax)
      (mergedCells moved #[box.min ax, box.max ax]).filterMap fun (i, j) =>
        if j == 0 then some i else none
    (cells .x).any fun i => (cells .y).any fun j => (cells .z).any fun k =>
      s.shape.isFullWide i j k

end PlacedShape

/-! ### The blocks an entity can collide with -/

namespace Block

/-- `BlockState.getCollisionShape` for a block whose collision shape depends neither on its
position nor on the entity. -/
def collisionShape (b : Block) : Shape := Shape.ofIndex b.attrs.collision

/-- `BlockState.getCollisionShape(level, pos)` for a block whose collision shape does not depend
on the entity: the shape of the table, shifted for the blocks that stand off the middle of their
block (`Block.shapeOffset?`). -/
def collisionShapeAt (b : Block) (p : Pos) : Shape :=
  match b.shapeOffset? p with
  | some o => b.collisionShape.offset o
  | none => b.collisionShape

/-- The block is one whose collision shape depends on the entity that asks: powder snow and
scaffolding. -/
def collisionByEntity (b : Block) : Bool := b.is .scaffolding || b.is .powder_snow

/-- `BlockState.getCollisionShape(level, pos, context)` of the block `b` at `p`, for the entity
of the context.

Powder snow (`PowderSnowBlock.getCollisionShape`) carries an entity that has fallen more than
two and a half blocks on nine tenths of its height, is a full cube for a falling block, and has
no shape for the other entities of the model. Scaffolding (`ScaffoldingBlock.getCollisionShape`)
has its shape for an entity whose feet are above it; below that, a scaffolding that hangs over
nothing (`bottom` with a `distance`) still has its lowest eighth for an entity whose feet are
above the bottom of the block. -/
def collisionShapeFor (b : Block) (ctx : CollisionContext) (p : Pos) : Shape :=
  match b with
  | .scaffolding s =>
    -- `context.isAbove(shape, pos, true)`: `entityBottom > pos.getY() + shape.max(Y) - 1.0E-5F`
    if ctx.entityBottom > Phys.ofInt p.y + 1.0 - Phys.eps5f then b.collisionShape
    else if s.distance.val != 0 && s.bottom &&
        ctx.entityBottom > Phys.ofInt p.y + 0.0 - Phys.eps5f then
      Shape.scaffoldingUnstableBottom
    else Shape.ofBoxes []
  | _ =>
    if b.is .powder_snow then
      if ctx.fallDistance > 2.5 then Shape.powderSnowFalling
      else if ctx.fallingBlock then Shape.block
      else Shape.ofBoxes []
    else b.collisionShapeAt p

/-- The blocks whose collision shape `Block.collisionShape` does not give: it depends on the
position (see `collisionShapeAt` for those) or on the entity that asks (see `collisionShapeFor`
for those), or comes from a block entity. -/
def collisionUnmodelled (b : Block) : Bool :=
  b.is .scaffolding || b.is .powder_snow || b.is .bamboo || b.is .pointed_dripstone ||
    b.is .sulfur_spike || b.is .moving_piston || b.id.name.endsWith "shulker_box"

/-- `BlockState.isCollisionShapeFullBlock`. -/
def isCollisionShapeFullBlock (b : Block) : Bool := b.collisionShape.isBlock

/-- The block holds a fluid (`!getFluidState().isEmpty()`). -/
def hasFluid (b : Block) : Bool := b.attrs.fluid != ""

/-- The block is in the tag `minecraft:fences`. -/
def isFence (b : Block) : Bool := b.id.name.endsWith "_fence"

/-- The block is in the tag `minecraft:walls`. -/
def isWall (b : Block) : Bool := b.id.name.endsWith "_wall"

/-- The block is a `FenceGateBlock`. -/
def isFenceGate (b : Block) : Bool := b.id.name.endsWith "_fence_gate"

/-- `Block.getFriction` as the bits of a `float`. -/
def frictionBits (b : Block) : UInt32 :=
  if b.is .ice || b.is .packed_ice || b.is .frosted_ice then 0x3f7ae148
  else if b.is .blue_ice then 0x3f7d2f1b
  else if b.is .slime_block then 0x3f4ccccd
  else 0x3f19999a

/-- `Block.getSpeedFactor`. -/
def speedFactor (b : Block) : Float :=
  if b.is .soul_sand || b.is .honey_block then Phys.f 0x3ecccccd else 1.0

/-- `Block.getBounceRestitution` as the bits of a `float`. -/
def bounceRestitutionBits (b : Block) : UInt32 :=
  if b.is .slime_block then 0x3f800000
  else if b.id.name.endsWith "_bed" || b.is .shelf_mushroom then 0x3f400000
  else 0

/-- `Block.getFallDistanceReduction` as the bits of a `float`. -/
def fallDistanceReductionBits (b : Block) : UInt32 :=
  if b.id.name.endsWith "_bed" || b.is .shelf_mushroom then 0x3f000000 else 0

end Block

/-- A rational number as a `double`. Exact for the progress of a piston, which is 0, 1/2 or 1. -/
def Phys.ofRat (q : Rat) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- `Direction.getStepX()`, `getStepY()` and `getStepZ()`, as `double` values. -/
def Direction.stepVec : Direction → Vec3
  | .down => ⟨0.0, -1.0, 0.0⟩
  | .up => ⟨0.0, 1.0, 0.0⟩
  | .north => ⟨0.0, 0.0, -1.0⟩
  | .south => ⟨0.0, 0.0, 1.0⟩
  | .west => ⟨-1.0, 0.0, 0.0⟩
  | .east => ⟨1.0, 0.0, 0.0⟩

namespace Level

/-- `PistonMovingBlockEntity.getExtendedProgress(progress)`: how far the moving block at its
current progress is from the position of its block entity, along the facing of the piston. -/
def pistonExtendedProgress (e : BlockEntities.Piston) : Float :=
  Phys.ofRat (if e.extending then e.progress - 1 else 1 - e.progress)

/-- `MovingPistonBlock.getCollisionShape`, which is `PistonMovingBlockEntity.getCollisionShape`
of the block entity at `p`: the shape of the moved block, displaced by what is left of its way;
for the base of a retracting piston, the extended base and the head that moves back into it. A
`moving_piston` without its block entity has no shape.

`noClip` is the thread-local `NOCLIP` of the game: while a piston moves an entity in a
direction, the blocks that move in that direction and are still on their way are not in the
way of the entity.

The game joins the two parts with `Shapes.or`, which rebuilds the grid of the shape from its
boxes; here the grid is made by the faces of the boxes, which cuts space in the same places.
Where the two parts make up the full cube (the base of a piston whose head has come back in),
the game has `Shapes.block()`, and so has the model. The flag tells that the moved block has a
collision shape that is not modelled. -/
def movingPistonShape (l : Level) (p : Pos) (noClip : Option Direction := none) : Shape × Bool :=
  match l.blockEntities p with
  | some (.piston e) =>
    let pistonHeadShape : List AABB :=
      match e.movedState with
      | .pistonBase id s =>
        if !e.extending && e.isSourcePiston then
          (Block.pistonBase id { s with extended := true }).collisionShape.boxes
        else []
      | _ => []
    if e.progress < 1 && noClip == some e.movementDirection then
      (Shape.ofBoxes pistonHeadShape, false)
    else
      let blockState : Block :=
        if e.isSourcePiston then
          .pistonHead ⟨e.direction, e.extending != decide (1 - e.progress < 1 / 4), .normal⟩
        else e.movedState
      let extendedProgress := pistonExtendedProgress e
      let step := e.direction.stepVec
      let d : Vec3 := ⟨step.x * extendedProgress, step.y * extendedProgress,
        step.z * extendedProgress⟩
      if !pistonHeadShape.isEmpty && e.progress = 1 && e.collisionFaceShape.isFullBlock then
        (Shape.ofBoxes [⟨0.0, 0.0, 0.0, 1.0, 1.0, 1.0⟩], false)
      else
        (Shape.ofBoxes (pistonHeadShape ++ blockState.collisionShape.boxes.map (·.move d)),
          blockState.collisionUnmodelled)
  | _ => (Shape.ofBoxes [], false)

/-- `ShulkerBoxBlock.getShape`, which is the collision shape of a shulker box at `p` whose lid
opens to `facing`: `Shapes.create(blockEntity.getBoundingBox(state))`, the block grown by
`0.5F * getProgress(1.0F)` on the side of the lid (`Shulker.getProgressAabb`). It is
`Shapes.block()` while the box is within `1.0E-7` of the block (`ShulkerBox.isFullBlock`) and
without a block entity; otherwise the box reaches out of the unit cube, and `Shapes.create`
gives it one cell between its faces. -/
def shulkerBoxShape (l : Level) (p : Pos) (facing : Direction) : Shape :=
  match l.blockEntities p with
  | some (.shulkerBox d) =>
    if d.isFullBlock then Shape.block
    else
      let progress := Phys.ofRat (d.getProgress / 2)
      let step := facing.stepVec
      -- `new AABB(-0.5, 0, -0.5, 0.5, 1, 0.5).expandTowards(step * progress)`, moved by
      -- `(0.5, 0, 0.5)`
      let b : AABB := AABB.expandTowards ⟨-0.5, 0.0, -0.5, 0.5, 1.0, 0.5⟩
        ⟨step.x * progress * 1.0, step.y * progress * 1.0, step.z * progress * 1.0⟩
      Shape.ofBoxes [b.move ⟨0.5, 0.0, 0.5⟩]
  | _ => Shape.block

/-- `BlockState.isCollisionShapeFullBlock(level, pos)` for the block at `p`. A `moving_piston`
is asked for the shape of its block entity (it has no cached shape), and so is a shulker box,
which is a full block unless its lid is up (`shulkerBoxShape`). -/
def isCollisionShapeFullBlock (l : Level) (p : Pos) : Bool :=
  let state := l.blockAt p
  if state.is .moving_piston then
    match l.blockEntities p with
    | some (.piston e) => e.collisionFaceShape.isFullBlock
    | _ => false
  else if state matches .shulkerBox .. then
    match l.blockEntities p with
    | some (.shulkerBox d) => d.isFullBlock
    | _ => true
  else state.isCollisionShapeFullBlock

/-- `BlockCollisions`: the blocks whose collision shape overlaps `box`, in the order in which
the game finds them, each with its shape. The flag tells that a block whose collision shape is
not modelled was among the candidates. A `moving_piston` counts as having a large shape (it has
no cached one), and is also looked at on the edges of the region; `noClip` is as in
`movingPistonShape`. `ctx` is the context of the entity that asks (`CollisionContext.of`),
which decides the shape of powder snow and of scaffolding; without one it is the empty
context. -/
def blockCollisions (l : Level) (box : AABB) (noClip : Option Direction := none)
    (ctx : CollisionContext := .empty) : List PlacedShape × Bool := Id.run do
  let x0 := Phys.floor (box.minX - Phys.eps7) - 1
  let x1 := Phys.floor (box.maxX + Phys.eps7) + 1
  let y0 := Phys.floor (box.minY - Phys.eps7) - 1
  let y1 := Phys.floor (box.maxY + Phys.eps7) + 1
  let z0 := Phys.floor (box.minZ - Phys.eps7) - 1
  let z1 := Phys.floor (box.maxZ + Phys.eps7) + 1
  let width := (x1 - x0 + 1).toNat
  let height := (y1 - y0 + 1).toNat
  let depth := (z1 - z0 + 1).toNat
  let mut out : List PlacedShape := []
  let mut unmodelled := false
  for index in [0:width * height * depth] do
    let x := index % width
    let slice := index / width
    let y := slice % height
    let z := slice / height
    let type := (if x == 0 || x == width - 1 then 1 else 0) +
      (if y == 0 || y == height - 1 then 1 else 0) + (if z == 0 || z == depth - 1 then 1 else 0)
    if type != 3 then
      let p : Pos := ⟨x0 + x, y0 + y, z0 + z⟩
      let state := l.blockAt p
      -- a block with an offset has no cached shape, so it counts as large
      -- (`hasLargeCollisionShape` is `cache == null || cache.largeCollisionShape`)
      let shifted := state.maxHorizontalOffset?.isSome
      if state.is .moving_piston then
        let (shape, bad) := l.movingPistonShape p noClip
        if bad then unmodelled := true
        else if !shape.isEmpty then
          let placed : PlacedShape := ⟨shape, p⟩
          if shape.isBlock then
            if box.intersects (AABB.ofBlock p) then out := placed :: out
          else if placed.intersectsBox box then out := placed :: out
      else if state.collisionByEntity || state matches .shulkerBox .. then
        -- a block with a dynamic shape has no cached shape either; a shulker box has the
        -- shape of its block entity
        let shape :=
          match state with
          | .shulkerBox _ s => l.shulkerBoxShape p s.facing
          | _ => state.collisionShapeFor ctx p
        if type ≤ 1 && !shape.isEmpty then
          let placed : PlacedShape := ⟨shape, p⟩
          if shape.isBlock then
            if box.intersects (AABB.ofBlock p) then out := placed :: out
          else if placed.intersectsBox box then out := placed :: out
      else if state.collisionUnmodelled && !shifted then unmodelled := true
      else if state.attrs.collision != 0 then
        let shape := state.collisionShapeAt p
        if type == 0 || (type == 1 && (shifted || shape.isLarge)) then
          let placed : PlacedShape := ⟨shape, p⟩
          if shape.isBlock then
            if box.intersects (AABB.ofBlock p) then out := placed :: out
          else if placed.intersectsBox box then out := placed :: out
  return (out.reverse, unmodelled)

/-- `Level.noCollision(entity, box)`, for blocks only: no collision shape overlaps `box`. -/
def noBlockCollision (l : Level) (box : AABB) : Bool := (l.blockCollisions box).1.isEmpty

/-- `Level.noCollision(entity, box)` for the entity with index `source`, which is no vehicle:
neither the collision shape of a block nor the box of an entity that can be collided with
(`Entity.Push.entityColliders`) overlaps `box`. The second flag tells that a block or an entity
whose collision shape is not modelled was near. The world border is left out. -/
def noCollision (l : Level) (source : Nat) (box : AABB) : Bool × Bool :=
  let (blocks, unmodelled) :=
    l.blockCollisions box none (((l.entity? source).map Entity.collisionContext).getD .empty)
  let (entities, unknown) := Entity.Push.entityColliders l source false box
  (blocks.isEmpty && entities.isEmpty, unmodelled || unknown)

/-- A block that holds a fluid touches `box`. Entities whose contact with fluids the model does
not follow (projectiles) ask this and set `Level.overflow`. -/
def touchesFluid (l : Level) (box : AABB) : Bool :=
  (PlacedShape.range (Phys.floor box.minX) (Phys.floor box.maxX + 1)).any fun x =>
    (PlacedShape.range (Phys.floor box.minY) (Phys.floor box.maxY + 1)).any fun y =>
      (PlacedShape.range (Phys.floor box.minZ) (Phys.floor box.maxZ + 1)).any fun z =>
        (l.blockAt ⟨x, y, z⟩).hasFluid

/-- `CollisionGetter.findSupportingBlock(entity, box)`: among the blocks that collide with
`box`, the one whose centre is closest to the position `at` of the entity. -/
def findSupportingBlock (l : Level) (pos : Vec3) (box : AABB)
    (noClip : Option Direction := none) (ctx : CollisionContext := .empty) : Option Pos :=
  let step (best : Option (Pos × Float)) (s : PlacedShape) : Option (Pos × Float) :=
    let p := s.pos
    let dx := Phys.ofInt p.x + 0.5 - pos.x
    let dy := Phys.ofInt p.y + 0.5 - pos.y
    let dz := Phys.ofInt p.z + 0.5 - pos.z
    let distance := dx * dx + dy * dy + dz * dz
    match best with
    | none => some (p, distance)
    | some (q, bestDistance) =>
      -- `Vec3i.compareTo` orders by y, then z, then x
      let before := q.y < p.y || (q.y == p.y && (q.z < p.z || (q.z == p.z && q.x < p.x)))
      if distance < bestDistance || (distance == bestDistance && before) then some (p, distance)
      else best
  ((l.blockCollisions box noClip ctx).1.foldl step none).map (·.1)

end Level

/-! ### Collision of a moving box -/

namespace Phys

/-- `Shapes.collide(axis, moving, shapes, distance)`. -/
def collideShapes (ax : Axis) (moving : AABB) (shapes : List PlacedShape) (distance : Float) :
    Float :=
  match shapes with
  | [] => distance
  | s :: rest =>
    if distance.abs < eps7 then 0.0 else collideShapes ax moving rest (s.collide ax moving distance)

/-- `Entity.collideWithShapes(movement, box, shapes)`: the part of `movement` the box can
make. -/
def collideWithShapes (movement : Vec3) (box : AABB) (shapes : List PlacedShape) : Vec3 :=
  if shapes.isEmpty then movement
  else
    (axisStepOrder movement).foldl (init := Vec3.zero) fun resolved ax =>
      let axisMovement := movement.get ax
      if axisMovement != 0 then
        resolved.set ax (collideShapes ax (box.move resolved) shapes axisMovement)
      else resolved

/-- The shape of the box of an entity that is in the way (`Shapes.create(box)`), for a box that
the game does not snap to the grid of a block: one cell between the faces of the box. -/
def entityShape (box : AABB) : PlacedShape := ⟨Shape.ofBoxes [box], ⟨0, 0, 0⟩⟩

/-- `Entity.collide(movement)` for the entity with index `source`, whose box is `box` and which
cannot step up and is no vehicle: the entities in its way come first
(`Level.getEntityCollisions`, see `Entity.Push.entityColliders`), then the blocks. The flag tells
that a block or an entity whose collision shape is not modelled was near. -/
def collide (l : Level) (source : Nat) (box : AABB) (movement : Vec3)
    (noClip : Option Direction := none) (ctx : CollisionContext := .empty) : Vec3 × Bool :=
  if movement.lengthSqr == 0 then (movement, false)
  else
    let area := box.expandTowards movement
    let (entities, unknown) := Entity.Push.entityColliders l source false area
    let (shapes, unmodelled) := l.blockCollisions area noClip ctx
    (collideWithShapes movement box (entities.map entityShape ++ shapes), unknown || unmodelled)

end Phys

/-! ### Entities -/

namespace Entity

/-- `Entity.getId()`. The harness resets the counter of entity ids, and the first id goes to the
player of the `use` actions, so the entity with index `i` has id `i + 2`, as long as every
entity that is created is in the world at the end of the tick. -/
def id (e : Entity) : Nat := e.index + 2

/-- The seed of `Entity.random`: the harness seeds the generator of the entity with id `n` with
`n * 0x9E3779B97F4A7C15` (see `conformance/data/FORMAT.md`), under the same assumption as `id`. -/
def randomOfId (n : Nat) : JavaRandom := .ofSeed ((n * 0x9E3779B97F4A7C15) % 2 ^ 64)

/-- The generator after the constructor of `Entity`, which draws the UUID of the entity
(`Mth.createInsecureUUID`: two `nextLong`). -/
def randomAfterUuid (n : Nat) : JavaRandom :=
  let r := randomOfId n
  let r := (r.next 32).2
  let r := (r.next 32).2
  let r := (r.next 32).2
  (r.next 32).2

/-- The state `Entity.move` works with, for the kinds of entity whose motion is modelled. -/
def phys (e : Entity) : Entities.Physics :=
  match e.data with
  | .item dt => dt.phys
  | .fallingBlock dt => dt.phys
  | .experienceOrb dt => dt.phys
  | .projectile _ dt => dt.phys
  | _ => {}

/-- Replaces the state `Entity.move` works with. -/
def withPhys (e : Entity) (p : Entities.Physics) : Entity :=
  match e.data with
  | .item dt => { e with data := .item { dt with phys := p } }
  | .fallingBlock dt => { e with data := .fallingBlock { dt with phys := p } }
  | .experienceOrb dt => { e with data := .experienceOrb { dt with phys := p } }
  | .projectile type dt => { e with data := .projectile type { dt with phys := p } }
  | _ => e

/-- Changes the state `Entity.move` works with. -/
def modifyPhys (e : Entity) (g : Entities.Physics → Entities.Physics) : Entity :=
  e.withPhys (g e.phys)

/-- What `Entity.move` needs to know about the kind of an entity. -/
structure Kind where
  /-- `EntityType.getDimensions`. -/
  dims : Dimensions
  /-- `getDefaultGravity`. -/
  gravity : Float
  /-- `getAirDrag`. -/
  airDrag : Float := Phys.f 0x3f7ae148
  /-- The offset of `getBlockPosBelowThatAffectsMyMovement`. -/
  movementOffset : Float := Phys.f 0x3f000011
  /-- `causeFallDamage(fallDistance, ...)` for the entity with the given index. -/
  causeFallDamage : Nat → Float → M Unit := fun _ _ => pure ()
  /-- `fireImmune()`. -/
  fireImmune : Entity → Bool := fun _ => false
  /-- `lavaHurt()` for the entity with the given index, which is not immune to fire. -/
  lavaHurt : Nat → M Unit := fun _ => pure ()
  /-- `hurt(damageSources().inFire(), damage)` for the entity with the given index, which is not
  immune to fire: what a block of fire does to it. `none` for a kind that does not say: fire
  then sets `Level.overflow`. -/
  fireHurt : Option (Nat → Nat → M Unit) := none
  /-- `Entity.random` of the entity with the given id, as its constructor left it. -/
  initialRandom : Nat → JavaRandom := randomAfterUuid

/-- `Entity.random`: the entity's own generator. -/
def random (k : Kind) (e : Entity) : JavaRandom := e.phys.random.getD (k.initialRandom e.id)

/-- `Entity.isOnFire()` on the server. -/
def isOnFire (k : Kind) (e : Entity) : Bool := !k.fireImmune e && e.phys.remainingFireTicks > 0

/-- `Entity.getOnPos(offset)` for an entity at `pos` whose supporting block
(`mainSupportingBlockPos`) is `support`: the block below the entity that is `offset` under its
feet, or its supporting block. -/
def onPos (l : Level) (pos : Vec3) (support : Option Pos) (offset : Float) : Pos :=
  match support with
  | some p =>
    if !(offset > Phys.eps5f) then p
    else
      let below := l.blockAt p
      if (!(offset ≤ 0.5) || !below.isFence) && !below.isWall && !below.isFenceGate then
        { p with y := Phys.floor (pos.y - offset) }
      else p
  | none => ⟨Phys.floor pos.x, Phys.floor (pos.y - offset), Phys.floor pos.z⟩

/-- `Entity.getOnPos(offset)`. -/
def getOnPos (l : Level) (e : Entity) (offset : Float) : Pos :=
  onPos l e.base.pos e.phys.mainSupportingBlockPos offset

/-- `Entity.getOnPosLegacy`. -/
def getOnPosLegacy (l : Level) (e : Entity) : Pos := getOnPos l e (Phys.f 0x3e4ccccd)

/-- `Entity.checkSupportingBlock(onGround, movement)`. -/
def checkSupportingBlock (l : Level) (dims : Dimensions) (e : Entity) (onGround : Bool)
    (movement : Option Vec3) (noClip : Option Direction := none) : Entity :=
  if onGround then
    let box := dims.box e.base.pos
    let testArea := AABB.of box.minX (box.minY - Phys.eps6) box.minZ box.maxX box.minY box.maxZ
    let ctx := e.collisionContext
    let found := l.findSupportingBlock e.base.pos testArea noClip ctx
    if found.isSome || e.phys.onGroundNoBlocks then
      e.modifyPhys fun p =>
        { p with mainSupportingBlockPos := found, onGroundNoBlocks := found.isNone }
    else
      match movement with
      | some m =>
        let found :=
          l.findSupportingBlock e.base.pos (testArea.move ⟨-m.x, 0.0, -m.z⟩) noClip ctx
        e.modifyPhys fun p =>
          { p with mainSupportingBlockPos := found, onGroundNoBlocks := found.isNone }
      | none => e.modifyPhys fun p => { p with onGroundNoBlocks := true }
  else
    e.modifyPhys fun p => { p with onGroundNoBlocks := false, mainSupportingBlockPos := none }

/-- `Entity.getBlockSpeedFactor`. -/
def getBlockSpeedFactor (l : Level) (k : Kind) (e : Entity) : Float :=
  let state := l.blockAt e.base.pos.blockPos
  let here := state.speedFactor
  if !state.is .water && !state.is .bubble_column then
    if here == 1.0 then (l.blockAt (getOnPos l e k.movementOffset)).speedFactor else here
  else here

/-- The blocks in the tag `minecraft:fall_damage_resetting`. -/
def isFallDamageResetting (b : Block) : Bool :=
  b.is .ladder || b.is .vine || b.is .scaffolding || b.is .weeping_vines ||
    b.is .weeping_vines_plant || b.is .twisting_vines || b.is .twisting_vines_plant ||
    b.is .cave_vines || b.is .cave_vines_plant || b.is .sweet_berry_bush || b.is .cobweb

/-- Whether the ray that `Entity.move` casts for a fast fall (`ClipContext.Block
.FALLDAMAGE_RESETTING` with water) could hit something: a block of the tag or a fluid lies in
the box spanned by the two ends of the movement. The ray itself is not modelled. -/
def fallResetPossible (l : Level) (pos movement : Vec3) : Bool :=
  let target := pos.add movement
  let box := AABB.of pos.x pos.y pos.z target.x target.y target.z
  (PlacedShape.range (Phys.floor box.minX) (Phys.floor box.maxX + 1)).any fun x =>
    (PlacedShape.range (Phys.floor box.minY) (Phys.floor box.maxY + 1)).any fun y =>
      (PlacedShape.range (Phys.floor box.minZ) (Phys.floor box.maxZ + 1)).any fun z =>
        let b := l.blockAt ⟨x, y, z⟩
        b.hasFluid || isFallDamageResetting b


/-- The tip of a stalagmite (`PointedDripstoneBlock.fallOn`: the tip points up and the thickness
is `TIP`). -/
def isStalagmiteTip : Block → Bool
  | .pointedDripstone s => s.vertical_direction == .up && s.thickness == .tip
  | _ => false

/-- The fall distance that `Block.fallOn` passes to `Entity.causeFallDamage`. Slime, hay and
honey blocks pass it unchanged, and the tip of a stalagmite adds two and a half blocks (and
doubles the damage, which is not modelled); the others reduce it by
`getFallDistanceReduction`. -/
def fallOnDistance (b : Block) (fallDistance : Float) : Float :=
  if b.is .slime_block || b.is .hay_block || b.is .honey_block then fallDistance
  else if isStalagmiteTip b then fallDistance + 2.5
  else
    let one : Float32 := 1
    fallDistance * (one - Float32.ofBits b.fallDistanceReductionBits).toFloat

/-- `Entity.getBlockBounciness` for an entity that is not a `LivingEntity`. -/
def blockBounciness (b : Block) : Float :=
  (Float32.ofBits b.bounceRestitutionBits * Float32.ofBits 0x3f4ccccd).toFloat

/-- `Entity.restituteMovementAfterCollisions` for an entity without bounciness of its own: the
velocity after a collision. The flag tells that the entity bounced. -/
def restitute (k : Kind) (effectState : Block) (e : Entity) (xCollision zCollision : Bool)
    (movement : Vec3) : Vec3 × Bool :=
  let restitution : Float := 0.0
  let current := e.base.motion
  let after := if xCollision then current.set .x ((-current.x) * restitution) else current
  let after := if zCollision then after.set .z ((-current.z) * restitution) else after
  let bounced := restitution > 0 && (xCollision || zCollision)
  if e.phys.verticalCollision then
    let restitution :=
      if e.phys.verticalCollisionBelow then
        if !(-current.y ≤ k.gravity) && !effectState.is .honey_block then
          Phys.max restitution (blockBounciness effectState)
        else 0.0
      else restitution
    let (gravityCompensation, effectiveDrag, bounced) :=
      if restitution > 0 then
        let portionWithMovement := movement.y / current.y
        (portionWithMovement * k.gravity, 1.0 + portionWithMovement * (k.airDrag - 1.0), true)
      else (0.0, 1.0, bounced)
    (after.set .y ((gravityCompensation - current.y) * effectiveDrag * restitution), bounced)
  else (after, bounced)

/-- `Entity.limitPistonMovement(vec)` at game time `gameTime`: pistons move an entity by at most
0.51 along each axis in one game tick (`pistonDeltas`), and one push moves it along one axis.
Returns the movement that is left, and the state with the movement counted. -/
def limitPistonMovement (gameTime : Nat) (p : Entities.Physics) (vec : Vec3) :
    Vec3 × Entities.Physics :=
  if vec.lengthSqr ≤ Phys.eps7 then (vec, p)
  else
    let p :=
      if gameTime != p.pistonDeltasGameTime then
        { p with pistonDeltas := .zero, pistonDeltasGameTime := gameTime }
      else p
    -- `applyPistonMovementRestriction(axis, amount)`
    let restricted (ax : Axis) : Vec3 × Entities.Physics :=
      let before := p.pistonDeltas.get ax
      let sum := vec.get ax + before
      let clamped := if sum < -0.51 then -0.51 else Phys.min sum 0.51
      let amount := clamped - before
      let p := { p with pistonDeltas := p.pistonDeltas.set ax clamped }
      if amount.abs ≤ Phys.eps5f then (.zero, p) else (Vec3.zero.set ax amount, p)
    if vec.x != 0 then restricted .x
    else if vec.y != 0 then restricted .y
    else if vec.z != 0 then restricted .z
    else (.zero, p)

end Entity

namespace Level

/-- The entity with the given index, if it is alive. -/
def getEntity (i : Nat) : M (Option Entity) := return (← get).entity? i

/-- Replaces the entity that has the index of `e`. -/
def setEntity (e : Entity) : M Unit := modifyEntity e.index fun _ => e

/-- The entity section a point lies in (`SectionPos.of(BlockPos.containing(p))`). -/
def sectionOf (p : Vec3) : Int × Int × Int :=
  (Phys.floor p.x / 16, Phys.floor p.y / 16, Phys.floor p.z / 16)

/-- `Entity.setPos(pos)`: the entity moves to `pos`. When that takes it to another entity
section it is added at the end of that section (`EntitySection.add`); `actor` tells what moves
the entity, as in `Entities.Physics.sectionEntry`. -/
def setPos (e : Entity) (pos : Vec3) (gameTime actor : Nat) : Entity :=
  let moved : Entity := { e with base := { e.base with pos := pos } }
  if sectionOf e.base.pos == sectionOf pos then moved
  else moved.modifyPhys fun p => { p with sectionEntry := (gameTime, actor) }

/-- `Entity.checkFallDamage(ya, onGround, onState, pos)` followed by the bounce and the block
speed factor: the end of `Entity.move`, from the point where the entity has its new position
and its collision flags. -/
def finishMove (k : Entity.Kind) (i : Nat) (delta movement : Vec3) (xCollision zCollision : Bool) :
    M Unit := do
  let some e ← getEntity i | return
  let l ← get
  let effectPos := Entity.getOnPosLegacy l e
  let effectState := l.blockAt effectPos
  -- `checkFallDamage`
  let fall := e.phys.fallDistance
  let fall :=
    if !e.phys.wasTouchingWater && movement.y < 0 then fall - Phys.toFloat32 movement.y else fall
  setEntity (e.modifyPhys fun p => { p with fallDistance := fall })
  if e.base.onGround then
    if fall > 0 then
      -- `Block.fallOn`. Farmland draws a number before it finds that the entity is not living
      -- (`FarmlandBlock.fallOn`); a turtle egg is only broken by a living entity; powder snow
      -- does not pass the fall on (`PowderSnowBlock.fallOn`)
      if effectState.is .farmland then modify fun l => { l with random := l.random.nextFloat24.2 }
      if !effectState.is .powder_snow then
        k.causeFallDamage i (Entity.fallOnDistance effectState fall)
      -- `GameEvent.Context.of(this, mainSupportingBlockPos.map(getBlockState).orElse(onState))`
      let l ← get
      Component.Sculk.entityGameEvent "minecraft:hit_ground" i e.base.pos
        (some ((e.phys.mainSupportingBlockPos.map l.blockAt).getD effectState))
    modifyEntity i fun e => e.modifyPhys fun p => { p with fallDistance := 0 }
  let some e ← getEntity i | return
  let movedVertically := delta.y.abs > 0
  if (movedVertically && e.phys.verticalCollision) || e.phys.horizontalCollision then
    let (motion, bounced) := Entity.restitute k effectState e xCollision zCollision movement
    if bounced then Component.Sculk.entityGameEvent "minecraft:bounce" i e.base.pos
    modifyEntity i fun e => { e with base := { e.base with motion := motion } }
  let some e ← getEntity i | return
  let factor := Entity.getBlockSpeedFactor (← get) k e
  setEntity { e with base := { e.base with motion := e.base.motion.mul factor 1.0 factor } }

/-- `Entity.move(moverType, delta)` for the entity with index `i`: `MoverType.SELF` without
`piston`, and `MoverType.PISTON` with it. `piston` is then the direction in which the piston
moves (the `NOCLIP` of `PistonMovingBlockEntity.moveEntityByPiston`, see
`movingPistonShape`), and the movement is limited by `Entity.limitPistonMovement`.

When the movement takes the entity to another entity section, it enters that section after
every entity that entered it during the ticks of the entities (pistons move entities while the
block entities are ticked); two entities that pistons take to the same section in one game
tick are kept in the order of their creation. -/
def moveEntity (k : Entity.Kind) (i : Nat) (delta : Vec3) (piston : Option Direction := none) :
    M Unit := do
  let some e ← getEntity i | return
  let l ← get
  let actor := if piston.isSome then l.nextEntityIndex + 1 else i + 1
  if e.phys.noPhysics then
    let e := setPos e (e.base.pos.add delta) l.gameTime actor
    setEntity (e.modifyPhys fun p => { p with
      horizontalCollision := false, verticalCollision := false, verticalCollisionBelow := false })
  else
    let (delta, e) :=
      if piston.isSome then
        let (delta, p) := Entity.limitPistonMovement l.gameTime e.phys delta
        (delta, e.withPhys p)
      else (delta, e)
    if piston.isSome && delta == Vec3.zero then
      setEntity e
      return
    let stuck := e.phys.stuckSpeedMultiplier
    let (delta, e) :=
      if stuck.lengthSqr > Phys.eps7 then
        (if piston.isSome then delta else delta.mul stuck.x stuck.y stuck.z,
          { e.modifyPhys fun p => { p with stuckSpeedMultiplier := .zero } with
            base := { e.base with motion := .zero } })
      else (delta, e)
    let (movement, unmodelled) :=
      Phys.collide l i (k.dims.box e.base.pos) delta piston e.collisionContext
    if unmodelled then setOverflow
    let movementLength := movement.lengthSqr
    let moves := movementLength > Phys.eps7 || delta.lengthSqr - movementLength < Phys.eps7
    if moves && e.phys.fallDistance != 0 && movementLength ≥ 1.0 &&
        Entity.fallResetPossible l e.base.pos movement then
      setOverflow
    -- `addMovementThisTick(new Movement(pos, newPosition, delta))`
    let e :=
      if moves then
        let target := e.base.pos.add movement
        (setPos e target l.gameTime actor).modifyPhys fun p =>
          { p with movementThisTick := p.movementThisTick ++ [⟨e.base.pos, target, some delta⟩] }
      else e
    let xCollision := !Phys.equal delta.x movement.x
    let zCollision := !Phys.equal delta.z movement.z
    let horizontalCollision := xCollision || zCollision
    let verticalCollision := delta.y != movement.y
    let verticalCollisionBelow := verticalCollision && delta.y < 0
    let e := e.modifyPhys fun p => { p with
      horizontalCollision := horizontalCollision
      verticalCollision := verticalCollision
      verticalCollisionBelow := verticalCollisionBelow }
    -- `setOnGroundWithMovement(verticalCollisionBelow, horizontalCollision, movement)`
    let e := { e with base := { e.base with onGround := verticalCollisionBelow } }
    setEntity
      (Entity.checkSupportingBlock l k.dims e verticalCollisionBelow (some movement) piston)
    finishMove k i delta movement xCollision zCollision

/-- `Entity.applyGravity` for the entity with index `i`. -/
def applyGravity (k : Entity.Kind) (i : Nat) : M Unit :=
  modifyEntity i fun e =>
    if e.phys.noGravity || k.gravity == 0 then e
    else { e with base := { e.base with motion := e.base.motion.add ⟨0.0, -k.gravity, 0.0⟩ } }

/-- `Entity.makeStuckInBlock(state, speedMultiplier)` for the entity with index `i`: the fall
distance is reset, and the next `Entity.move` scales its movement by `multiplier` and then
stops the entity (`moveEntity`). Cobwebs, powder snow and sweet berry bushes do this to the
entities inside them.

The entities that move through `moveEntity` keep the multiplier in `Entities.Physics`; primed
TNT and minecarts, which move by code of their own, keep it in their data, and their `move`
uses it in the same way. A projectile keeps it for the one `Entity.move` it makes, when a piston
moves it. The entities the model does not move at all (mobs and the other kinds) are left as
they are. -/
def makeStuckInBlock (i : Nat) (multiplier : Vec3) : M Unit := do
  let some e ← getEntity i | return
  match e.data with
  | .item _ | .fallingBlock _ | .experienceOrb _ =>
    setEntity (e.resetFallDistance.modifyPhys fun p =>
      { p with stuckSpeedMultiplier := multiplier })
  | .projectile _ _ =>
    setEntity (e.modifyPhys fun p =>
      { p with fallDistance := 0, stuckSpeedMultiplier := multiplier })
  | .tnt d =>
    setEntity { e with
      data := .tnt { d with fallDistance := 0, stuckSpeedMultiplier := multiplier } }
  | .minecart kind d =>
    setEntity { e with
      data := .minecart kind { d with fallDistance := 0, stuckSpeedMultiplier := multiplier } }
  | _ => pure ()

/-- `Entity.teleportRelative(0, dy, 0)` for the entity with index `i`, one of the kinds the model
moves: it is put `dy` higher (`snapTo`), and keeps its velocity. -/
def teleportUp (i : Nat) (dy : Float) : M Unit := do
  let some e ← getEntity i | return
  let pos : Vec3 := ⟨e.base.pos.x, e.base.pos.y + dy, e.base.pos.z⟩
  let now := (← get).gameTime
  match e.data with
  | .item _ | .fallingBlock _ | .experienceOrb _ | .projectile _ _ =>
    setEntity (setPos e pos now 0)
  | .minecart kind d =>
    let d :=
      if sectionOf e.base.pos == sectionOf pos then d else { d with sectionEntry := (now, 0) }
    setEntity { e with base := { e.base with pos := pos }, data := .minecart kind d }
  | _ => setEntity { e with base := { e.base with pos := pos } }

/-- One step of `Block.pushEntitiesUp(state, newState, level, pos)`: the entity with index `i`,
whose box is `box`, is lifted out of `added`, the part of the block at `p` that the new state
adds to the collision shape of the old one, in the coordinates of the block. The entity is moved
up by a block and then as far down again as the added part lets it
(`Shapes.collide(Axis.Y, box.move(0, 1, 0), offsetShape, -1)`). -/
def pushEntityUp (i : Nat) (box : AABB) (p : Pos) (added : List AABB) : M Unit := do
  let shape : PlacedShape := ⟨Shape.ofBoxes added, p⟩
  let offset := Phys.collideShapes .y (box.move ⟨0.0, 1.0, 0.0⟩) [shape] (-1.0)
  teleportUp i (1.0 + offset)

/-- `insideEffectCollector.applyAndClear(entity)` for the entity with index `i`: the effects
that the fluids on its way asked for are applied, as long as the entity is there. Lava sets an
entity that is not immune to fire on fire for 15 seconds (`lavaIgnite`) and hurts it
(`lavaHurt`); water puts it out (`clearFire`). -/
def applyFluidEffects (k : Entity.Kind) (i : Nat) (effects : List Entity.Touch.FluidEffect) :
    M Unit := do
  for effect in effects do
    let some e ← getEntity i | return
    match effect with
    | .lavaIgnite =>
      if !k.fireImmune e && e.phys.remainingFireTicks < 300 then
        setEntity (e.modifyPhys fun p => { p with remainingFireTicks := 300 })
    | .lavaHurt => if !k.fireImmune e then k.lavaHurt i
    | .fireIgnite =>
      -- `BaseFireBlock.fireIgnite`: an entity that has just been put out waits a tick; any
      -- other burns for 8 seconds (`igniteForSeconds`)
      if !k.fireImmune e then
        let ticks := e.phys.remainingFireTicks
        let ticks := if ticks < 0 then ticks + 1 else ticks
        let ticks := if ticks ≥ 0 && ticks < 160 then 160 else ticks
        setEntity (e.modifyPhys fun p => { p with remainingFireTicks := ticks })
    | .fireHurt damage =>
      -- a source of fire does not hurt an entity that is immune to fire (`isInvulnerableToBase`)
      if !k.fireImmune e then
        match k.fireHurt with
        | some hurt => hurt i damage
        | none => setOverflow
    | .meltPowderSnow p =>
      -- a burning entity destroys the powder snow it is in (the game rule `mob_griefing` is on)
      if e.isOnFire k then discard <| destroyBlock p false
    | .extinguish =>
      setEntity (e.modifyPhys fun p => { p with remainingFireTicks := min 0 p.remainingFireTicks })

/-- `Entity.applyEffectsFromBlocksForLastMovements` for the entity with index `i`: the block the
entity stands on is told (`stepOn`), and so are the blocks it met (`entityInside`) during the
movements for which the effects of blocks were last applied (`Entity.Touch`). Then the fluids
it met act on it. An entity that was burning and was put out makes a sound, whose pitch takes
two numbers from the entity's generator; an entity that does not burn and was not set on fire
gets `remainingFireTicks` of 0 (`-getFireImmuneTicks()`, which is 0 for every entity that is
no player). -/
def applyEffectsFromBlocksForLastMovements (k : Entity.Kind) (i : Nat) : M Unit := do
  let some e ← getEntity i | return
  if e.phys.noPhysics then return
  let l ← get
  let effectPos := if e.base.onGround then some (Entity.getOnPosLegacy l e) else none
  let wasOnFire := e.isOnFire k
  let previous := e.phys.remainingFireTicks
  Entity.Touch.applyEffectsFromBlocks k.dims i effectPos e.phys.finalMovementsThisTick
    (applyFluidEffects k i)
  let some e ← getEntity i | return
  let e :=
    if wasOnFire && !e.isOnFire k then
      -- `playEntityOnFireExtinguishedSound`
      let r := ((e.random k).next 24).2
      e.modifyPhys fun p => { p with random := some (r.next 24).2 }
    else e
  let wasIgnitedThisTick := e.phys.remainingFireTicks > previous
  setEntity <|
    if !e.isOnFire k && !wasIgnitedThisTick then
      e.modifyPhys fun p => { p with remainingFireTicks := 0 }
    else e

/-- `Entity.applyEffectsFromBlocks()` for the entity with index `i`: the effects of blocks are
applied for the movements the entity made since the last time. `old` is where the entity was
when its tick began (`Entity.oldPosition`). -/
def applyEffectsFromBlocks (k : Entity.Kind) (i : Nat) (old : Vec3) : M Unit := do
  let some e ← getEntity i | return
  let final := Entity.Touch.finalMovements e.phys.movementThisTick old e.base.pos
  setEntity (e.modifyPhys fun p =>
    { p with movementThisTick := [], finalMovementsThisTick := final })
  applyEffectsFromBlocksForLastMovements k i

/-- `Entity.updateFluidInteraction()` for the entity with index `i`, which fluids push
(`isPushedByFluid`) and whose width is the `float` with the bits `width`. The entity finds the
fluids its box reaches (`Entity.Fluid.update`). In water its fall ends, and if it was not in
water before it makes a splash, unless this is its first tick (`firstTick`): the splash draws
from the entity's generator and is a game event. Then water and lava push it. Returns what the
entity found, which the game keeps until the next update (`getFluidHeight`, `isInLava`). -/
def updateFluidInteraction (k : Entity.Kind) (width : UInt32) (i : Nat) (firstTick : Bool) :
    M Entity.Fluid.Interaction := do
  let some e ← getEntity i | return {}
  let found := Entity.Fluid.update (← get) (k.dims.box e.base.pos)
  let inWater := found.inWater
  let splashes := inWater && !e.phys.wasTouchingWater && !firstTick
  let e := if inWater then e.modifyPhys fun p => { p with fallDistance := 0 } else e
  let e :=
    if splashes then
      e.modifyPhys fun p => { p with random := some (Entity.Fluid.splashRandom (e.random k) width) }
    else e
  let e := e.modifyPhys fun p => { p with wasTouchingWater := inWater }
  setEntity { e with base := { e.base with motion := found.push e.base.motion } }
  if splashes then Component.Sculk.entityGameEvent "minecraft:splash" i e.base.pos
  return found

end Level

end Redstone
