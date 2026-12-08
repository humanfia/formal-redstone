module

public import Redstone.Mechanics.Tick
public import Redstone.Entity.Minecart.Tables
public import Redstone.Block.Generated.Items
public import Redstone.Entity.Still
public import Redstone.Entity.Minecart.Container
public import Redstone.Entity.Tnt.Explosion
public import Redstone.Component.Sculk

/-!
# Minecarts

Java classes: `AbstractMinecart`, `MinecartBehavior`, `OldMinecartBehavior`, `Minecart`,
`MinecartChest`, `MinecartHopper`, `MinecartTNT`, `MinecartFurnace`, `MinecartCommandBlock`,
`MinecartSpawner`, with the parts of `Entity` they use (`move`, `collide`, the supporting block,
the effects of blocks).

The server runs without the `minecart_improvements` feature flag, so every minecart has an
`OldMinecartBehavior`; `NewMinecartBehavior` is not formalized.

A minecart is moved once per game tick. On a rail it is snapped to the rail and moved along it
(`moveAlongTrack`): slopes accelerate it downhill, a powered rail that is on accelerates it, one
that is off brakes it, and an activator rail acts on its load. Off the rails it falls and slides
like any entity (`comeOffTrack`). All arithmetic is that of the game: `double` is `Float`,
`float` is `Float32`, and every expression is evaluated in the game's order, so positions and
velocities agree with the server bit for bit.

What is left out, and how. The model sets `Level.overflow`, which says that the level is no
longer a faithful image of the game, when it meets one of these:

* an entity other than a minecart that can act on the minecart, or the minecart on it, and
  whose box meets the box in which the minecart looks for entities or the way the minecart goes
  (a minecart picks up mobs and boats, living entities and boats push minecarts and stand in
  their way); see `contact`. Entities that cannot do any of this (items, falling blocks, primed
  TNT) are ignored; the items that a hopper minecart collects are modelled
  (`Redstone.Entity.Minecart.Container`).
  An armour stand only counts when it would push the minecart (`standPushes`); it is no
  obstacle. An entity of unknown size within four blocks sets the flag as well. A projectile
  neither pushes nor stops a minecart; what one does to the minecart it hits is part of the
  projectile's tick (`Redstone.Entity.Projectile.hitEntity`);
* passengers: nothing rides a minecart in the model, and the entity that would be picked up
  sets the flag as above;
* a block that a piston is moving next to the minecart's path whose own shape is not modelled
  (the shapes that depend on the entity, powder snow and scaffolding, are:
  `Block.collisionShapeFor`);
* a TNT minecart that lands on a turtle egg or on pointed dripstone (what `fallOn` of these
  blocks passes on is not modelled);
* a movement of a block or more per tick while falling (the game then traces a ray to reset
  the fall distance).

Left out silently: the hurt animation that an activator rail starts in a plain minecart, the
world border, portals, freezing, and the collision shape of an open shulker box. A cobweb and
powder snow slow a minecart down (`Entities.Minecart.stuckSpeedMultiplier`, used by `move`), a
bubble column pushes it (`Redstone.Entity.Touch`), and fire and cactus hurt it until it breaks
(`hurtByBlock`); magma, campfires and sweet berries only hurt living entities.
Hooks of other blocks that act on an entity (`Block.stepOn` of slime and of redstone ore,
`entityInside` of honey) are theirs to model: here they are only called, through
`Redstone.Entity.Touch`.

Minecarts among themselves are modelled: they stop at each other's boxes and push each other
at the end of their ticks (`Redstone.Entity.Push`). So are the collision shapes that are shifted
by the position of the block (bamboo, pointed dripstone, sulfur spikes; `Block.shapeOffset?`).

The load of a minecart with a chest, a hopper or a command block, and what hoppers and droppers
do with it, is in `Redstone.Entity.Minecart.Container`, with what is left out there (loot
tables, the commands the oracle does not know).

A minecart that fire, a cactus or lava breaks, or that explodes, while it moves in its own tick
is removed from the level, but the game goes on with its tick, and at the end of the movement it
still pushes the minecarts next to it from where it was (`behaviorTick`, with the minecart as a ghost
in `Push.pushAndPickupEntities`); so does the model
(`conformance/data/scenarios/entity-leftovers-fuzz/fuzzents-entity-leftovers-fire-s11-021` and
`-028`, `conformance/data/scenarios/minecart/fire-breaks-*`).

Scenarios that wait in `conformance/data/pending/scenarios/minecart`: for `container-*` see
`Redstone.Entity.Minecart.Container`. In `conformance/data/scenarios/entity-fluid/fuzz-cart-05` a
TNT minecart explodes among water and the water runs out of the box of the scenario; it agrees with
the server since the test runner keeps the model's blocks outside the box (`fuzz-cart-05-basin`
is the same scenario inside a basin).

Fluids are modelled: water slows a minecart and pushes it, lava pushes it, hurts it and breaks
it (`updateFluidInteraction`, `lavaHurt`). So are pistons: a block that a piston moves pushes
the minecart (`moveByPiston`, called from `Redstone.Entity.PistonPush`), and a block on its way
is an obstacle with the shape of its block entity.

A TNT minecart explodes (`explode`, through `Redstone.Entity.Tnt.explode`) when its fuse runs
out, when it runs into something at speed and when it lands after a fall of three blocks. The
power depends on its speed and on a draw from its own generator (`Entities.Minecart.random`),
which is seeded by the entity's id (`Entity.randomAfterUuid`). The game does not stop the tick
of a minecart that has exploded, so neither does the model: `Entity.move` returns early for an
entity that was removed, the blocks no longer feel it, but the checks of `MinecartTNT.tick`
still run, and a minecart may explode twice in a tick.

The helpers of the first sections (Java arithmetic, collision with block shapes, the
supporting block) are not particular to minecarts. They are private copies, to be shared with
the other entities once the common entity physics exists.
-/

@[expose] public section

namespace Redstone.Entity.Minecart

/-! ### Java arithmetic -/

/-- `Math.min` on `double`: `-0.0` is smaller than `0.0`, and a `NaN` argument gives `NaN`. -/
def jmin (a b : Float) : Float :=
  if a.isNaN then a
  else if a == 0 && b == 0 && b.toBits == 0x8000000000000000 then b
  else if a ≤ b then a else b

/-- `Math.max` on `double`. -/
def jmax (a b : Float) : Float :=
  if a.isNaN then a
  else if a == 0 && b == 0 && a.toBits == 0x8000000000000000 then b
  else if a ≥ b then a else b

/-- `Mth.clamp(value, min, max)` on `double`. -/
def clamp (v lo hi : Float) : Float := if v < lo then lo else jmin v hi

/-- `Mth.floor(double)`. -/
def floor (v : Float) : Int := v.floor.toInt64.toInt

/-- `Mth.equal(a, b)`: the two values differ by less than `1.0E-5F`. -/
def mthEqual (a b : Float) : Bool := (b - a).abs < (1.0E-5 : Float32).toFloat

/-- An integer as a `double`. -/
def ofInt (n : Int) : Float := Float.ofInt n

/-- `Math.PI`. -/
def pi : Float := Float.ofBits 0x400921FB54442D18

/-- `Math.PI / 2`. -/
def halfPi : Float := Float.ofBits 0x3FF921FB54442D18

/-- `Mth.fastInvSqrt(double)`. The argument is never negative here, so the arithmetic shift of
the game is a logical one. -/
def fastInvSqrt (x : Float) : Float :=
  let xhalf := 0.5 * x
  let i : UInt64 := (6910469410427058090 : UInt64) - (x.toBits >>> 1)
  let x := Float.ofBits i
  x * (1.5 - xhalf * x * x)

/-- `Mth.atan2(y, x)`: the game's table-based arc tangent. -/
def atan2 (y x : Float) : Float :=
  let d2 := x * x + y * y
  if d2.isNaN then d2
  else
    let negY := y < 0
    let y := if negY then -y else y
    let negX := x < 0
    let x := if negX then -x else x
    let steep := y > x
    let (x, y) := if steep then (y, x) else (x, y)
    let rinv := fastInvSqrt d2
    let x := x * rinv
    let y := y * rinv
    let fracBias := Float.ofBits 4805340802404319232
    let yp := fracBias + y
    let index := (yp.toBits.toNat % 2 ^ 32)
    let phi := Float.ofBits (Tables.asinBits.getD index 0)
    let cPhi := Float.ofBits (Tables.cosBits.getD index 0)
    let sPhi := yp - fracBias
    let sd := y * cPhi - x * sPhi
    let d := (6.0 + sd * sd) * sd * 0.16666666666666666
    let theta := phi + d
    let theta := if steep then halfPi - theta else theta
    let theta := if negX then pi - theta else theta
    if negY then -theta else theta

/-- `x % 360.0F` on `float`: the remainder has the sign of `x` and is exact. -/
def fmod360 (x : Float32) : Float32 :=
  let v := x.toFloat
  if v.isNaN || v.isInf then Float32.ofBits 0x7fc00000
  else
    let bits := v.toBits.toNat
    let e := (bits / 2 ^ 52) % 2048
    let m := bits % 2 ^ 52
    let mant := if e == 0 then m else m + 2 ^ 52
    let exp : Int := if e == 0 then -1074 else Int.ofNat e - 1075
    let r :=
      if exp ≥ 0 then (Float.ofNat ((mant * 2 ^ exp.toNat) % 360))
      else (Float.ofNat (mant % (360 * 2 ^ (-exp).toNat))).scaleB exp
    (if bits ≥ 2 ^ 63 then -r else r).toFloat32

/-- `Mth.wrapDegrees(float)`: the angle brought into `[-180, 180)`. -/
def wrapDegrees (angle : Float32) : Float32 :=
  let n := fmod360 angle
  let n := if n ≥ 180 then n - 360 else n
  if n < -180 then n + 360 else n

/-! ### Vectors -/

/-- `Vec3.add(x, y, z)`. -/
def vadd (v : Vec3) (x y z : Float) : Vec3 := ⟨v.x + x, v.y + y, v.z + z⟩

/-- `Vec3.multiply(x, y, z)`. -/
def vmul (v : Vec3) (x y z : Float) : Vec3 := ⟨v.x * x, v.y * y, v.z * z⟩

/-- `Vec3.scale(s)`. -/
def vscale (v : Vec3) (s : Float) : Vec3 := vmul v s s s

/-- `Vec3.horizontalDistanceSqr()`. -/
def hdistSqr (v : Vec3) : Float := v.x * v.x + v.z * v.z

/-- `Vec3.horizontalDistance()`. -/
def hdist (v : Vec3) : Float := (hdistSqr v).sqrt

/-- `Vec3.lengthSqr()`. -/
def lengthSqr (v : Vec3) : Float := v.x * v.x + v.y * v.y + v.z * v.z

/-- `Vec3.length()`. -/
def length (v : Vec3) : Float := (lengthSqr v).sqrt

/-- `Vec3.normalize()`. -/
def normalize (v : Vec3) : Vec3 :=
  let dist := length v
  if dist < (1.0E-5 : Float32).toFloat then ⟨0, 0, 0⟩ else ⟨v.x / dist, v.y / dist, v.z / dist⟩

/-- `BlockPos.containing(x, y, z)`. -/
def blockPosOf (v : Vec3) : Pos := ⟨floor v.x, floor v.y, floor v.z⟩

/-! ### Boxes and shapes -/

/-- The server's shape table: the boxes of each shape. -/
def shapeTable : Array (List AABB) :=
  Tables.shapeBits.map fun boxes => boxes.filterMap fun
    | [a, b, c, d, e, f] =>
      some ⟨.ofBits a, .ofBits b, .ofBits c, .ofBits d, .ofBits e, .ofBits f⟩
    | _ => none

/-- The boxes of the shape with the given index, moved to the block at `p` (`VoxelShape.move`). -/
def shapeAt (index : Nat) (p : Pos) : List AABB :=
  (shapeTable.getD index []).map (·.atBlock p)

/-- The collision shape of the block at `p`, as boxes in world coordinates. This is the shape
of the block state in an empty world, shifted for the blocks that stand off the middle of their
block (`Block.shapeOffset?`: bamboo, pointed dripstone, sulfur spikes); shapes that depend on
the entity or on a block entity are not modelled. -/
def collisionBoxes (l : Level) (p : Pos) : List AABB :=
  let b := l.blockAt p
  match b.shapeOffset? p with
  | some o => (shapeTable.getD b.attrs.collision []).map fun box => (o.box box).atBlock p
  | none => shapeAt b.attrs.collision p

/-- `BlockState.hasLargeCollisionShape`: the collision shape reaches outside the block. A block
whose shape is shifted by its position has no cached shape and always counts as large. -/
def hasLargeCollisionShape (b : Block) : Bool :=
  b.maxHorizontalOffset?.isSome ||
    (shapeTable.getD b.attrs.collision []).any fun s =>
      s.minX < 0 || s.minY < 0 || s.minZ < 0 || s.maxX > 1 || s.maxY > 1 || s.maxZ > 1

/-- The integers from `lo` to `hi`. -/
def intRange (lo hi : Int) : List Int := (List.range (hi - lo + 1).toNat).map fun (i : Nat) => lo + i

/-- `BlockCollisions`: the blocks whose collision shape meets `box`, with their shapes, in the
order of the game's cursor (x fastest, then y, then z). Positions one block outside the box are
visited as well, for the shapes that reach outside their block; the world border and the
blocks that a piston is moving have the shape of their block entity
(`Level.movingPistonShape`, with its `noClip`). A full cube meets the box when their interiors do
(`AABB.intersects`); any other shape is joined with the box on a common grid, on which planes
less than `1.0E-7` apart are one (`Shapes.joinIsNotEmpty`), so a box that reaches into a shape
by less than that does not meet it. The shape is the one at the position
(`Block.collisionShapeAt`), shifted for the blocks that stand off the middle of their block;
for powder snow and scaffolding it is the one for the entity of the context `ctx`
(`Block.collisionShapeFor`). -/
def blockCollisions (l : Level) (ctx : CollisionContext) (box : AABB)
    (noClip : Option Direction := none) : List (Pos × List AABB) :=
  let x0 := floor (box.minX - 1.0E-7) - 1
  let x1 := floor (box.maxX + 1.0E-7) + 1
  let y0 := floor (box.minY - 1.0E-7) - 1
  let y1 := floor (box.maxY + 1.0E-7) + 1
  let z0 := floor (box.minZ - 1.0E-7) - 1
  let z1 := floor (box.maxZ + 1.0E-7) + 1
  (intRange z0 z1).flatMap fun z => (intRange y0 y1).flatMap fun y =>
    (intRange x0 x1).filterMap fun x =>
      let type := (if x == x0 || x == x1 then 1 else 0) + (if y == y0 || y == y1 then 1 else 0)
        + (if z == z0 || z == z1 then 1 else 0)
      let p : Pos := ⟨x, y, z⟩
      let b := l.blockAt p
      if b.id == .moving_piston then
        -- a block that a piston is moving has no cached shape: it counts as large, and is
        -- looked at on the edges of the region as well
        let shape := (l.movingPistonShape p noClip).1
        let meets :=
          if shape.isBlock then box.intersects (AABB.ofBlock p)
          else (PlacedShape.mk shape p).intersectsBox box
        if type == 3 || shape.isEmpty || !meets then none
        else some (p, shape.boxes.map (·.atBlock p))
      else if b.collisionByEntity then
        -- powder snow and scaffolding: the shape depends on the entity (`ctx`), and a block
        -- with such a shape has no cached one, so it counts as large
        let shape := b.collisionShapeFor ctx p
        let meets :=
          if shape.isBlock then box.intersects (AABB.ofBlock p)
          else (PlacedShape.mk shape p).intersectsBox box
        if type ≥ 2 || shape.isEmpty || !meets then none
        else some (p, shape.boxes.map (·.atBlock p))
      else if type ≥ 2 || (type == 1 && !hasLargeCollisionShape b) then none
      else
        let shape := b.collisionShapeAt p
        let meets :=
          if shape.isBlock then box.intersects (AABB.ofBlock p)
          else (PlacedShape.mk shape p).intersectsBox box
        if meets then some (p, collisionBoxes l p) else none

/-- A collision shape in the world, as the game keeps it (`VoxelShape`): a grid, given by the
coordinates of its planes along each axis, some of whose cells are full. The full cells are the
ones inside one of `boxes`. The grid can be finer than the boxes show: the shape of a hopper has a
plane every eighth of a block. -/
structure Solid where
  /-- The planes of the grid along x (`VoxelShape.getCoords`), in world coordinates. -/
  xs : Array Float
  /-- The planes along y. -/
  ys : Array Float
  /-- The planes along z. -/
  zs : Array Float
  /-- The boxes that make up the shape, in world coordinates. -/
  boxes : List AABB

namespace Solid

/-- The planes of the grid along `axis`. -/
def coords (s : Solid) : Axis → Array Float
  | .x => s.xs
  | .y => s.ys
  | .z => s.zs

/-- `DiscreteVoxelShape.isFullWide(x, y, z)`: the cell with the given indices is full; a cell
outside the grid is not. -/
def isFull (s : Solid) (i j k : Nat) : Bool :=
  match s.xs[i]?, s.xs[i + 1]?, s.ys[j]?, s.ys[j + 1]?, s.zs[k]?, s.zs[k + 1]? with
  | some x0, some x1, some y0, some y1, some z0, some z1 =>
    s.boxes.any fun b =>
      b.minX ≤ x0 && x1 ≤ b.maxX && b.minY ≤ y0 && y1 ≤ b.maxY && b.minZ ≤ z0 && z1 ≤ b.maxZ
  | _, _, _, _, _, _ => false

/-- `VoxelShape.findIndex(axis, coord)`: the index of the last plane that is not beyond `coord`,
or `-1`. -/
def findIndex (planes : Array Float) (coord : Float) : Int :=
  Int.ofNat (planes.toList.takeWhile (· ≤ coord)).length - 1

end Solid

/-- The planes of a shape of the table along one axis: those of the game, or the faces of the
boxes for a shape that is no block's collision shape. -/
def gridPlanes (bits : List UInt64) (boxes : List AABB) (axis : Axis) : Array Float :=
  if !bits.isEmpty then (bits.map Float.ofBits).toArray
  else
    let faces := (boxes.flatMap fun b => [b.min axis, b.max axis]).mergeSort (· ≤ ·)
    (faces.foldr (fun v acc => if acc.head? == some v then acc else v :: acc) []).toArray

/-- The grid of each shape of the server's shape table, in the block's own coordinates. -/
def gridTable : Array (Array Float × Array Float × Array Float) :=
  (Array.range shapeTable.size).map fun index =>
    let boxes := shapeTable.getD index []
    let (xs, ys, zs) := Tables.gridBits.getD index ([], [], [])
    (gridPlanes xs boxes .x, gridPlanes ys boxes .y, gridPlanes zs boxes .z)

/-- The collision shape of the block at `p` (`VoxelShape.move`), shifted first for a block that
stands off the middle of its block (`Block.shapeOffset?`). -/
def solidAt (l : Level) (ctx : CollisionContext) (p : Pos) (noClip : Option Direction := none) :
    Solid :=
  let b := l.blockAt p
  if b.id == .moving_piston || b.collisionByEntity then
    let shape :=
      if b.id == .moving_piston then (l.movingPistonShape p noClip).1
      else b.collisionShapeFor ctx p
    { xs := shape.xs.map (· + ofInt p.x), ys := shape.ys.map (· + ofInt p.y)
      zs := shape.zs.map (· + ofInt p.z), boxes := shape.boxes.map (·.atBlock p) }
  else
  let index := b.attrs.collision
  let (xs, ys, zs) := gridTable.getD index (#[], #[], #[])
  let (xs, ys, zs) :=
    match b.shapeOffset? p with
    | some o => (xs.map (o.apply .x), ys.map (o.apply .y), zs.map (o.apply .z))
    | none => (xs, ys, zs)
  { xs := xs.map (· + ofInt p.x), ys := ys.map (· + ofInt p.y), zs := zs.map (· + ofInt p.z)
    boxes := collisionBoxes l p }

/-- The shape of the box of an entity that is in the way (`Shapes.create(box)`): one cell
between the faces of the box. -/
def solidOfBox (box : AABB) : Solid :=
  { xs := #[box.minX, box.maxX], ys := #[box.minY, box.maxY], zs := #[box.minZ, box.maxZ]
    boxes := [box] }

/-- One of the blocks that `BlockCollisions` looks at for `box` has a shape that is not
modelled: a block that a piston is moving whose own shape is not. -/
def dynamicShapeNear (l : Level) (box : AABB) : Bool :=
  (intRange (floor (box.minX - 1.0E-7) - 1) (floor (box.maxX + 1.0E-7) + 1)).any fun x =>
    (intRange (floor (box.minY - 1.0E-7) - 1) (floor (box.maxY + 1.0E-7) + 1)).any fun y =>
      (intRange (floor (box.minZ - 1.0E-7) - 1) (floor (box.maxZ + 1.0E-7) + 1)).any fun z =>
        let b := l.blockAt ⟨x, y, z⟩
        b.id == .moving_piston && (l.movingPistonShape ⟨x, y, z⟩).2

/-- `VoxelShape.collide(axis, moving, distance)`: how far `moving` can travel along `axis` before
it meets the shape, at most `distance`. The game looks at the cells of the shape's grid beyond
the cell that the leading face of `moving` is in, so a box that already reaches into the shape
is stopped by the next plane of the grid with a full cell behind it, and passes freely only when
there is none. -/
def collideShape (axis : Axis) (moving : AABB) (s : Solid) (distance : Float) : Float :=
  if s.boxes.isEmpty then distance
  else if distance.abs < 1.0E-7 then 0.0
  else
    let (b, c) : Axis × Axis :=
      match axis with
      | .x => (.y, .z)
      | .y => (.z, .x)
      | .z => (.x, .y)
    let full (ia ib ic : Int) : Bool :=
      match axis with
      | .x => s.isFull ia.toNat ib.toNat ic.toNat
      | .y => s.isFull ic.toNat ia.toNat ib.toNat
      | .z => s.isFull ib.toNat ic.toNat ia.toNat
    let planes := s.coords axis
    let size (axis : Axis) : Int := Int.ofNat (s.coords axis).size - 1
    let maxA := moving.max axis
    let minA := moving.min axis
    let aMin := Solid.findIndex planes (minA + 1.0E-7)
    let aMax := Solid.findIndex planes (maxA - 1.0E-7)
    let bMin := max 0 (Solid.findIndex (s.coords b) (moving.min b + 1.0E-7))
    let bMax := min (size b) (Solid.findIndex (s.coords b) (moving.max b - 1.0E-7) + 1)
    let cMin := max 0 (Solid.findIndex (s.coords c) (moving.min c + 1.0E-7))
    let cMax := min (size c) (Solid.findIndex (s.coords c) (moving.max c - 1.0E-7) + 1)
    let hit (ia : Int) : Bool :=
      (intRange bMin (bMax - 1)).any fun ib =>
        (intRange cMin (cMax - 1)).any fun ic => full ia ib ic
    if distance > 0 then
      match (intRange (aMax + 1) (size axis - 1)).find? hit with
      | some ia =>
        let newDistance := planes.getD ia.toNat 0.0 - maxA
        if newDistance ≥ -1.0E-7 then jmin distance newDistance else distance
      | none => distance
    else if distance < 0 then
      match (intRange 0 (aMin - 1)).reverse.find? hit with
      | some ia =>
        let newDistance := planes.getD (ia.toNat + 1) 0.0 - minA
        if newDistance ≤ 1.0E-7 then jmax distance newDistance else distance
      | none => distance
    else distance

/-- `Shapes.collide(axis, moving, shapes, distance)`. -/
def collideShapes (axis : Axis) (moving : AABB) (shapes : List Solid) (distance : Float) :
    Float :=
  match shapes with
  | [] => distance
  | s :: rest =>
    if distance.abs < 1.0E-7 then 0.0
    else collideShapes axis moving rest (collideShape axis moving s distance)

/-- `Entity.collideBoundingBox`: the part of `movement` that the box `aabb` can make among the
boxes `entities` of the entities in its way, which come first, and the blocks. The vertical axis
is resolved first, then the horizontal axis with the larger movement
(`Direction.axisStepOrder`). -/
def collideBoundingBox (l : Level) (ctx : CollisionContext) (entities : List AABB) (aabb : AABB)
    (movement : Vec3) (noClip : Option Direction := none) : Vec3 :=
  let shapes :=
    entities.map solidOfBox ++ (blockCollisions l ctx (aabb.expandTowards movement) noClip).map
      fun (p, _) => solidAt l ctx p noClip
  if shapes.isEmpty then movement
  else
    let order : List Axis :=
      if movement.x.abs < movement.z.abs then [.y, .z, .x] else [.y, .x, .z]
    order.foldl (init := (⟨0, 0, 0⟩ : Vec3)) fun resolved axis =>
      let axisMovement :=
        match axis with
        | .x => movement.x
        | .y => movement.y
        | .z => movement.z
      if axisMovement != 0 then
        let collision := collideShapes axis (aabb.move resolved) shapes
          axisMovement
        match axis with
        | .x => { resolved with x := collision }
        | .y => { resolved with y := collision }
        | .z => { resolved with z := collision }
      else resolved

/-- `CollisionGetter.findSupportingBlock(entity, box)`: among the blocks whose collision shape
meets `box`, the one whose centre is nearest to `pos`; of two equally near, the greater in the
order of `Vec3i.compareTo` (y, then z, then x). -/
def findSupportingBlock (l : Level) (ctx : CollisionContext) (pos : Vec3) (box : AABB)
    (noClip : Option Direction := none) : Option Pos :=
  let dist (p : Pos) : Float :=
    let dx := ofInt p.x + 0.5 - pos.x
    let dy := ofInt p.y + 0.5 - pos.y
    let dz := ofInt p.z + 0.5 - pos.z
    dx * dx + dy * dy + dz * dz
  let less (a b : Pos) : Bool :=
    a.y < b.y || (a.y == b.y && (a.z < b.z || (a.z == b.z && a.x < b.x)))
  ((blockCollisions l ctx box noClip).foldl (init := (none : Option (Pos × Float)))
      fun best (p, _) =>
    let d := dist p
    match best with
    | none => if d < Float.ofBits 0x7FEFFFFFFFFFFFFF then some (p, d) else none
    | some (q, e) => if d < e || (d == e && less q p) then some (p, d) else some (q, e)).map (·.1)

/-! ### Rails -/

/-- The shape of a rail (`RailShape`). -/
abbrev Shape := RailShape

/-- Widens the shape of a rail that cannot curve. -/
def Shape.ofStraight :
    RailShapeNorthSouthEastWestAscendingEastAscendingWestAscendingNorthAscendingSouth → Shape
  | .north_south => .north_south
  | .east_west => .east_west
  | .ascending_east => .ascending_east
  | .ascending_west => .ascending_west
  | .ascending_north => .ascending_north
  | .ascending_south => .ascending_south

/-- The shape of a rail block (`state.getValue(getShapeProperty())`), if the block is a rail
(`BaseRailBlock.isRail`). -/
def railShape? : Block → Option Shape
  | .rail s => some s.shape
  | .poweredRail _ s => some (.ofStraight s.shape)
  | .detectorRail s => some (.ofStraight s.shape)
  | _ => none

/-- `AbstractMinecart.exits(shape)`: the two ends of a rail, as offsets from its block. The end
of a slope that lies one block lower has `y = -1`. -/
def exits : Shape → (Int × Int × Int) × (Int × Int × Int)
  | .north_south => ((0, 0, -1), (0, 0, 1))
  | .east_west => ((-1, 0, 0), (1, 0, 0))
  | .ascending_east => ((-1, -1, 0), (1, 0, 0))
  | .ascending_west => ((-1, 0, 0), (1, -1, 0))
  | .ascending_north => ((0, 0, -1), (0, -1, 1))
  | .ascending_south => ((0, -1, -1), (0, 0, 1))
  | .south_east => ((0, 0, 1), (1, 0, 0))
  | .south_west => ((0, 0, 1), (-1, 0, 0))
  | .north_west => ((0, 0, -1), (-1, 0, 0))
  | .north_east => ((0, 0, -1), (1, 0, 0))

/-- `OldMinecartBehavior.getPos(x, y, z)`: the point of the rail under `(x, y, z)` that the
position projects to, or `none` when there is no rail there. Only its height is used. -/
def getPos (l : Level) (x y z : Float) : Option Vec3 :=
  let xt := floor x
  let yt := floor y
  let zt := floor z
  let yt := if (l.blockAt ⟨xt, yt - 1, zt⟩).isRail then yt - 1 else yt
  match railShape? (l.blockAt ⟨xt, yt, zt⟩) with
  | none => none
  | some shape =>
    let ((e0x, e0y, e0z), (e1x, e1y, e1z)) := exits shape
    let x0 := ofInt xt + 0.5 + ofInt e0x * 0.5
    let y0 := ofInt yt + 0.0625 + ofInt e0y * 0.5
    let z0 := ofInt zt + 0.5 + ofInt e0z * 0.5
    let x1 := ofInt xt + 0.5 + ofInt e1x * 0.5
    let y1 := ofInt yt + 0.0625 + ofInt e1y * 0.5
    let z1 := ofInt zt + 0.5 + ofInt e1z * 0.5
    let xD := x1 - x0
    let yD := (y1 - y0) * 2.0
    let zD := z1 - z0
    let progress :=
      if xD == 0.0 then z - ofInt zt
      else if zD == 0.0 then x - ofInt xt
      else
        let xx := x - x0
        let zz := z - z0
        (xx * xD + zz * zD) * 2.0
    let x := x0 + xD * progress
    let y := y0 + yD * progress
    let z := z0 + zD * progress
    let y := if yD < 0.0 then y + 1.0 else if yD > 0.0 then y + 0.5 else y
    some ⟨x, y, z⟩

/-! ### The minecart being ticked -/

/-- The state of the minecart while it is ticked. -/
structure Cart where
  /-- The index of the entity. -/
  index : Nat
  /-- The kind of minecart. -/
  kind : MinecartKind
  /-- `Entity.position()`. -/
  pos : Vec3
  /-- `Entity.getDeltaMovement()`. -/
  motion : Vec3
  /-- `Entity.onGround()`. -/
  onGround : Bool
  /-- The rest of the state. -/
  d : Entities.Minecart
  /-- The entity is still in the level. -/
  alive : Bool
  /-- What moves the minecart, as in `Entities.Physics.sectionEntry`: `index + 1` in its own
  tick, and the number that follows every entity when a piston pushes it. It is the actor of the
  items that the minecart drops when it breaks. -/
  actor : Nat

/-- The monad of a minecart's tick: the minecart over the level. -/
abbrev CartM := StateT Cart M

/-- The level, as the minecart sees it. -/
def level : CartM Level := getThe Level

/-- `EntityType.getDimensions` of a minecart, which is `0.98F` wide and `0.7F` high. -/
def dims : Dimensions := MinecartContainer.dims

/-- `Entity.getBoundingBox()`, which always is `EntityDimensions.makeBoundingBox(position)`: a
minecart is `0.98F` wide and `0.7F` high. -/
def boundingBox (pos : Vec3) : AABB :=
  dims.box pos

/-- `CollisionContext.of(minecart)`: what the blocks whose collision shape depends on the entity
ask of a minecart. -/
def Cart.collisionContext (c : Cart) : CollisionContext := ⟨c.d.fallDistance, false, c.pos.y⟩

/-- Writes the minecart back into the level. A minecart that has moved to another entity
section since it was last written is put at the end of that section (`EntitySection.add`). -/
def store : CartM Unit := do
  let c ← getThe Cart
  if c.alive then
    let l ← level
    if let some e := l.entity? c.index then
      if Level.sectionOf e.base.pos != Level.sectionOf c.pos then
        modifyThe Cart fun c =>
          { c with d := { c.d with sectionEntry := (l.gameTime, c.index + 1) } }
    let c ← getThe Cart
    Level.modifyEntity c.index fun e =>
      { e with base := ⟨c.pos, c.motion, c.onGround⟩, data := .minecart c.kind c.d }

/-- Reads the minecart from the level; it may have been changed or removed meanwhile. -/
def reload : CartM Unit := do
  let c ← getThe Cart
  match (← level).entity? c.index with
  | some ⟨_, base, .minecart kind d⟩ =>
    set { c with kind, pos := base.pos, motion := base.motion, onGround := base.onGround, d }
  | _ => set { c with alive := false }

/-- Runs a reaction of the level, such as a block's `entityInside`, with the minecart in its
place in the level. -/
def withLevel (act : M Unit) : CartM Unit := do
  if (← getThe Cart).alive then
    store
    StateT.lift act
    reload

/-- Marks the level as no longer faithful: the minecart met something that is not modelled. -/
def unmodelled : CartM Unit := StateT.lift Level.setOverflow

/-- `Entity.setDeltaMovement`. -/
def setMotion (v : Vec3) : CartM Unit := modifyThe Cart fun c => { c with motion := v }

/-- `Entity.setPos`. A minecart that comes into another entity section is put at the end of
that section (`EntitySection.add`), which `Entities.Minecart.sectionEntry` records. -/
def setPos (v : Vec3) : CartM Unit := do
  let now := (← level).gameTime
  modifyThe Cart fun c =>
    if Push.sectionOf c.pos == Push.sectionOf v then { c with pos := v }
    else { c with pos := v, d := { c.d with sectionEntry := (now, c.index + 1) } }

/-- Changes the kind-specific data. -/
def modifyData (f : Entities.Minecart → Entities.Minecart) : CartM Unit :=
  modifyThe Cart fun c => { c with d := f c.d }

/-! ### The supporting block -/

/-- A fence, by its name (`BlockTags.FENCES`). -/
def isFence (b : Block) : Bool := b.id.name.endsWith "_fence"

/-- A wall, by its name (`BlockTags.WALLS`). -/
def isWall (b : Block) : Bool := b.id.name.endsWith "_wall"

/-- A fence gate, by its name (`FenceGateBlock`). -/
def isFenceGate (b : Block) : Bool := b.id.name.endsWith "_fence_gate"

/-- `Entity.getOnPos(offset)`: the block the entity stands on, or the one `offset` below its
feet. -/
def getOnPos (l : Level) (c : Cart) (offset : Float32) : Pos :=
  match c.d.supportingPos with
  | some p =>
    if !(offset > 1.0E-5) then p
    else
      let below := l.blockAt p
      if (!(offset.toFloat ≤ 0.5) || !isFence below) && !isWall below && !isFenceGate below then
        ⟨p.x, floor (c.pos.y - offset.toFloat), p.z⟩
      else p
  | none => ⟨floor c.pos.x, floor (c.pos.y - offset.toFloat), floor c.pos.z⟩

/-- `Entity.getOnPosLegacy()`. -/
def getOnPosLegacy (l : Level) (c : Cart) : Pos := getOnPos l c 0.2

/-- `Entity.checkSupportingBlock(onGround, movement)`. -/
def checkSupportingBlock (onGround : Bool) (movement : Option Vec3)
    (noClip : Option Direction := none) : CartM Unit := do
  let c ← getThe Cart
  let l ← level
  if onGround then
    let bb := boundingBox c.pos
    let testArea : AABB := ⟨bb.minX, bb.minY - 1.0E-6, bb.minZ, bb.maxX, bb.minY, bb.maxZ⟩
    let found := findSupportingBlock l c.collisionContext c.pos testArea noClip
    if found.isSome || c.d.onGroundNoBlocks then
      modifyData fun d => { d with supportingPos := found, onGroundNoBlocks := found.isNone }
    else
      match movement with
      | some m =>
        let found := findSupportingBlock l c.collisionContext c.pos
          (testArea.move ⟨-m.x, 0.0, -m.z⟩) noClip
        modifyData fun d => { d with supportingPos := found, onGroundNoBlocks := found.isNone }
      | none => modifyData fun d => { d with onGroundNoBlocks := found.isNone }
  else
    modifyData fun d => { d with onGroundNoBlocks := false, supportingPos := none }

/-! ### The effects of blocks -/

/-- `Block.getSpeedFactor()`. -/
def speedFactor (b : Block) : Float32 :=
  if b.id == .soul_sand || b.id == .honey_block then 0.4 else 1.0

/-- `Block.getBounceRestitution()` is not zero. -/
def isBouncy (b : Block) : Bool :=
  b.id == .slime_block || b.id == .shelf_mushroom || b.id.name.endsWith "_bed"

/-- `Entity.isStateClimbable`, for the blocks an entity can stand on. -/
def isClimbable (b : Block) : Bool :=
  b.id == .ladder || b.id == .scaffolding || b.id == .powder_snow

/-- `AbstractMinecart.getBlockSpeedFactor()`: rails never slow a minecart; otherwise the block
the minecart is in decides, or the block below it. -/
def blockSpeedFactor (l : Level) (c : Cart) : Float32 :=
  let here := l.blockAt (blockPosOf c.pos)
  if here.isRail then 1.0
  else
    let f := speedFactor here
    if f.toFloat == 1.0 then speedFactor (l.blockAt (getOnPos l c 0.500001)) else f

/-- `Entity.lavaHurt()` for the minecart with the given index, which is not immune to fire:
lava does it 4 points of damage (`VehicleEntity.hurtServer`, which is
`Redstone.Entity.Tnt.hurtMinecart`, as for the damage of an explosion: a minecart whose damage
exceeds 40 breaks and drops itself and its load, and a TNT minecart is primed instead, lava
being a source that ignites TNT). The sound of the burn then takes a number from the minecart's
own generator. `actor` tells what makes the items that a broken minecart drops, as in
`Entity.Item.spawnAtLocation`.

The game goes on with the tick of a minecart that broke. When it broke while it moved
(`applyEffectsFromBlocks`), it still pushes the minecarts next to it at the end of the movement
(`OldMinecartBehavior.pushAndPickupEntities`), and so does the model (`behaviorTick`); lava that
breaks it in `updateFluidInteraction` comes after that push. -/
def lavaHurt (index actor : Nat) : M Unit := do
  let some e := (← get).entity? index | return
  let .minecart kind d := e.data | return
  Tnt.hurtMinecart e kind d 4.0 actor
  Level.modifyEntity index fun e =>
    match e.data with
    | .minecart kind d =>
      let r := d.random.getD (Entity.randomAfterUuid e.id)
      { e with data := .minecart kind { d with random := some r.nextFloat24.2 } }
    | _ => e

/-- `VehicleEntity.hurtServer(level, source, damage)` for the minecart with the given index and a
source that is a block: fire (`fire`, a source that ignites TNT) or a cactus. The damage adds up
and is announced; a minecart whose damage exceeds 40 breaks and drops itself and its load
(`Tnt.hurtMinecart`). A TNT minecart is primed by fire at once (`shouldSourceDestroy`); a cactus
breaks it like any other minecart, unless it is faster than a tenth of a block per tick, in
which case it is primed (`MinecartTNT.destroy`). `actor` is as in `lavaHurt`, and so is what
happens when the minecart breaks next to another one. -/
def hurtByBlock (index actor : Nat) (damage : Float32) (fire : Bool) : M Unit := do
  let some e := (← get).entity? index | return
  let .minecart kind d := e.data | return
  if kind == .tnt && !fire then
    let d := { d with damage := d.damage + damage * 10.0 }
    -- `this.gameEvent(GameEvent.ENTITY_DAMAGE, source.getEntity())`, where the minecart is
    Component.Sculk.onGameEventAt "minecraft:entity_damage" e.base.pos {}
    if d.damage > 40.0 then
      if !(hdistSqr e.base.motion ≥ (0.01 : Float32).toFloat) then
        Level.removeEntity index
        Component.Sculk.entityGameEvent "minecraft:entity_die" index e.base.pos
        discard <| Item.spawnAtLocation e.base.pos (Tnt.minecartDropItem kind) actor
      else if d.fuse < 0 then
        let r := d.random.getD (Entity.randomAfterUuid e.id)
        let (a, r) := r.nextInt 20
        let (b, r) := r.nextInt 20
        Level.modifyEntity index fun e =>
          { e with data := .minecart kind { d with fuse := (a : Int) + (b : Int), random := some r } }
      else Level.modifyEntity index fun e => { e with data := .minecart kind d }
    else Level.modifyEntity index fun e => { e with data := .minecart kind d }
  else Tnt.hurtMinecart e kind d damage actor

/-- `Entity.getRemainingFireTicks()` of the minecart with the given index, or 0 when it is no
longer there. -/
def remainingFireTicks (index : Nat) : M Int := do
  match (← get).entity? index with
  | some ⟨_, _, .minecart _ d⟩ => return d.remainingFireTicks
  | _ => return 0

/-- `Entity.lavaIgnite()` for the minecart with the given index, which is not immune to fire:
it burns for 15 seconds (`igniteForTicks(300)`), unless it already burns for longer. -/
def lavaIgnite (index : Nat) : M Unit :=
  Level.modifyEntity index fun e =>
    match e.data with
    | .minecart kind d =>
      if d.remainingFireTicks < 300 then
        { e with data := .minecart kind { d with remainingFireTicks := 300 } }
      else e
    | _ => e

/-- `insideEffectCollector.applyAndClear(entity)` for the minecart with the given index, with
what `Entity.applyEffectsFromBlocks` does around it: what the fluids the minecart met do to it.
Lava sets it on fire (`lavaIgnite`) and hurts it once for every block of lava it met
(`lavaHurt`, with its `actor`); water puts it out (`clearFire`). The fire of a minecart does it
no harm and does not go out by itself, because its tick does not run `Entity.baseTick`; but a
minecart that burned and was put out makes a sound (`playEntityOnFireExtinguishedSound`),
whose pitch takes two numbers from the minecart's own generator, the one a TNT minecart later
draws the power of its explosion from. A minecart that does not burn and was not set on fire
here gets `remainingFireTicks` of 0 (`getFireImmuneTicks`). -/
def fluidEffects (index actor : Nat) (effects : List Touch.FluidEffect) : M Unit := do
  let previous ← remainingFireTicks index
  for effect in effects do
    match effect with
    | .lavaIgnite => lavaIgnite index
    | .lavaHurt => lavaHurt index actor
    | .fireIgnite =>
      -- `BaseFireBlock.fireIgnite`: a minecart that does not burn yet burns for 8 seconds
      Level.modifyEntity index fun e =>
        match e.data with
        | .minecart kind d =>
          let ticks := if d.remainingFireTicks < 0 then d.remainingFireTicks + 1
            else d.remainingFireTicks
          let ticks := if ticks ≥ 0 && ticks < 160 then 160 else ticks
          { e with data := .minecart kind { d with remainingFireTicks := ticks } }
        | _ => e
    | .fireHurt damage => hurtByBlock index actor (Float32.ofNat damage) true
    | .meltPowderSnow p =>
      -- a burning minecart destroys the powder snow it is in
      if (← remainingFireTicks index) > 0 && ((← get).entity? index).isSome then
        discard <| Level.destroyBlock p false
    | .extinguish =>
      Level.modifyEntity index fun e =>
        match e.data with
        | .minecart kind d =>
          let d := { d with remainingFireTicks := min 0 d.remainingFireTicks }
          { e with data := .minecart kind d }
        | _ => e
  Level.modifyEntity index fun e =>
    match e.data with
    | .minecart kind d =>
      let onFire := d.remainingFireTicks > 0
      let d :=
        if previous > 0 && !onFire then
          let r := d.random.getD (Entity.randomAfterUuid e.id)
          { d with random := some r.nextFloat24.2.nextFloat24.2 }
        else d
      let d :=
        if !onFire && !(d.remainingFireTicks > previous) then { d with remainingFireTicks := 0 }
        else d
      { e with data := .minecart kind d }
    | _ => e

/-- `AbstractMinecart.applyEffectsFromBlocks()` with the old behaviour, which is
`Entity.applyEffectsFromBlocks(position, position)`: the block under a minecart on the ground
is stepped on (`Block.stepOn`), and every block the minecart's box reaches is told that the
minecart is inside it (`BlockBehaviour.entityInside`), as for any entity that does not move
(`Redstone.Entity.Touch`). -/
def applyEffectsFromBlocks : CartM Unit := do
  let c ← getThe Cart
  let l ← level
  let effectPos := if c.onGround then some (getOnPosLegacy l c) else none
  withLevel (Touch.applyEffectsFromBlocks dims c.index effectPos [⟨c.pos, c.pos, none⟩]
    (fluidEffects c.index c.actor))

/-! ### Other entities -/

/-- How another entity can act on a minecart, or the minecart on it. -/
inductive Contact
  /-- Not at all, or in a way that is modelled. The entity is not pushable, cannot be collided
  with and is not picked up (falling blocks, primed TNT, end crystals, experience orbs,
  displays, ...); or it is an item, which only a hopper minecart takes in
  (`MinecartHopper.suckInItems`, see `MinecartContainer.tryConsumeItems`); or it is a minecart,
  which pushes and stops this one as `Redstone.Entity.Push` says; or it is an armour stand,
  which is no obstacle and whose push `standPushes` looks for. -/
  | never
  /-- By touching, in a way that is not modelled. A living entity and a boat push a minecart
  whose box meets theirs (`LivingEntity.pushEntities`, `AbstractBoat.tick`), a moving empty
  minecart picks up a mob or a boat (`OldMinecartBehavior.pushAndPickupEntities`), and all of
  them stop a minecart that runs into them (`AbstractMinecart.canCollideWith`, which is
  `AbstractBoat.canVehicleCollide`). -/
  | touching
  /-- In a way that does not depend on the boxes alone, or that the model does not know: an
  entity of a type the model has no size for. -/
  | unknown
  deriving DecidableEq

/-- The contact of an entity kind that says for itself whether a minecart and it act on each
other (`Entities.Lightning.touchesMinecart` and the like): `unknown` while it does not say. -/
def Contact.ofKnown : Option Bool → Contact
  | some true => .touching
  | some false => .never
  | none => .unknown

/-- How the entity `e` and the minecart `c` can act on each other. The kinds that are not
modelled yet answer in their own modules, so that the unit that models one edits only its own
file. -/
def contact (_c : Cart) (e : Entity) : Contact :=
  match e.data with
  | .minecart _ _ => .never
  | .item _ | .fallingBlock _ | .tnt _ => .never
  | .projectile _ d => .ofKnown d.touchesMinecart
  | .lightning d => .ofKnown d.touchesMinecart
  | .itemFrame _ d => .ofKnown d.touchesMinecart
  | .experienceOrb d => .ofKnown d.touchesMinecart
  | .other type _ =>
    match Still.info? e with
    | none => .unknown
    | some info =>
      if type == "minecraft:armor_stand" then .never
      else if info.living || type.endsWith "_boat" || type.endsWith "_raft" then .touching
      else if type == "minecraft:cushion" then .unknown
      else .never

/-- The box in which a minecart looks for entities to push or to pick up
(`getBoundingBox().inflate(0.2F, 0.0, 0.2F)`). The larger box in which a hopper minecart looks
for items to take in is in `MinecartContainer.tryConsumeItems`. -/
def hitbox (c : Cart) : AABB :=
  let reach := (0.2 : Float32).toFloat
  (boundingBox c.pos).inflate reach 0.0 reach

/-- Another entity is where it and the minecart act on each other: its box meets `area`, or it
is of a kind whose effect the model cannot tell and it is within four blocks. Entities that
cannot act on a minecart never count. -/
def entityInReach (l : Level) (c : Cart) (area : AABB) : Bool :=
  l.entities.any fun e =>
    e.index != c.index &&
      match contact c e with
      | .never => false
      | .touching =>
        match Still.boundingBox? e with
        | some box => box.intersects area
        | none => true
      | .unknown =>
        (e.base.pos.x - c.pos.x).abs < 4.0 && (e.base.pos.y - c.pos.y).abs < 4.0 &&
          (e.base.pos.z - c.pos.z).abs < 4.0

/-- An armour stand pushes the minecart (`ArmorStand.pushEntities`): the minecart can be ridden,
its box meets the box of the armour stand, and the two are no further apart than the square
root of `0.2`. The push moves the armour stand as well, whose motion is not modelled. A marker
and an armour stand without gravity have no physics (`ArmorStand.hasPhysics`), and
`AbstractMinecart.push` does nothing with such an entity. An armour stand is not pushable and
cannot be collided with, so it does nothing else to a minecart. -/
def standPushes (l : Level) (c : Cart) : Bool :=
  c.kind == .minecart && l.entities.any fun e =>
    match e.data with
    | .other "minecraft:armor_stand" d =>
      !d.marker && !d.noGravity &&
        match Still.boundingBox? e with
        | some box =>
          let xd := e.base.pos.x - c.pos.x
          let yd := e.base.pos.y - c.pos.y
          let zd := e.base.pos.z - c.pos.z
          box.intersects (boundingBox c.pos) && xd * xd + yd * yd + zd * zd ≤ 0.2
        | none => true
    | _ => false

/-! ### Moving -/

/-- `MinecartTNT.explode(damageSource, speedSqr)`, with the game rule `tnt_explodes` on: an
explosion at the minecart's position whose power is its base power (4) plus up to 1.5 times the
speed times its speed factor (1), by a draw from the minecart's own generator; the speed counts
up to 5. While the minecart is primed
the explosion spares rails and the blocks under them (`Tnt.minecartTntCalculator`). The
minecart is discarded afterwards; the game does not look whether it was already. -/
def explode (speedSqr : Float) : CartM Unit := do
  let c ← getThe Cart
  let speed := min speedSqr.sqrt 5.0
  let (n, r) := (c.d.random.getD (Entity.randomAfterUuid (c.index + 2))).nextDouble53
  let draw := Float.ofNat n / 9007199254740992.0
  let power :=
    (c.d.explosionPower.toFloat + c.d.explosionSpeedFactor.toFloat * draw * 1.5 * speed).toFloat32
  modifyData fun d => { d with random := some r }
  StateT.lift <| Tnt.explode c.pos power false .tnt
    { Tnt.minecartTntCalculator (c.d.fuse > -1) with directSourceInWater := c.d.wasTouchingWater }
    (some c.index) c.actor
  StateT.lift (Level.removeEntity c.index)
  modifyThe Cart fun c => { c with alive := false }

/-- The fall distance that `Block.fallOn` of the block `onState` passes to
`Entity.causeFallDamage` for a fall of `fallDistance`: half of it for a bed and for shelf
mushrooms (`getFallDistanceReduction`), all of it for the other blocks, and no call at all for
powder snow (`some none`). `none` for the blocks whose `fallOn` does something that is not
modelled: a turtle egg may break, and pointed dripstone adds to the distance when it points
up. -/
def fallOnDistance (onState : Block) (fallDistance : Float) : Option (Option Float) :=
  if onState.id == .turtle_egg || onState.id == .pointed_dripstone then none
  else if onState.id == .powder_snow then some none
  else if onState.id == .shelf_mushroom || onState.id.name.endsWith "_bed" then
    some (some (fallDistance * ((1.0 : Float32) - (0.5 : Float32)).toFloat))
  else some (some fallDistance)

/-- `Entity.checkFallDamage(ya, onGround, onState, pos)`: the fall distance grows while the
minecart falls and is reset when it lands. Landing announces `hit_ground`; a TNT minecart that
fell three blocks or more explodes (`MinecartTNT.causeFallDamage`); farmland draws from the
level's random generator before it finds that a minecart does not trample it. -/
def checkFallDamage (ya : Float) (onState : Block) : CartM Unit := do
  if !(← getThe Cart).d.wasTouchingWater && ya < 0.0 then
    modifyData fun d => { d with fallDistance := d.fallDistance - ya.toFloat32.toFloat }
  let c ← getThe Cart
  if c.onGround then
    if c.d.fallDistance > 0.0 then
      if onState.id == .farmland then
        StateT.lift <| modify fun l => { l with random := l.random.nextFloat24.2 }
      if c.kind == .tnt then
        -- `MinecartTNT.causeFallDamage`
        match fallOnDistance onState c.d.fallDistance with
        | none => unmodelled
        | some none => pure ()
        | some (some fallDistance) =>
          if fallDistance ≥ 3.0 then
            let power := fallDistance / 10.0
            explode (power * power)
      -- the landing is announced even when the minecart has just exploded, where the minecart
      -- is and about the block that supports it
      -- (`Context.of(this, mainSupportingBlockPos.map(getBlockState).orElse(onState))`)
      let hitGround : M Unit := do
        let l ← get
        Component.Sculk.entityGameEvent "minecraft:hit_ground" c.index c.pos
          (some ((c.d.supportingPos.map l.blockAt).getD onState))
      if (← getThe Cart).alive then withLevel hitGround else StateT.lift hitGround
    modifyData fun d => { d with fallDistance := 0.0 }

/-- `Entity.getGravity()`: none with `NoGravity`, else `AbstractMinecart.getDefaultGravity()`,
which is `0.005` in water and `0.04` out of it. -/
def gravity (d : Entities.Minecart) : Float :=
  if d.noGravity then 0.0 else if d.wasTouchingWater then 0.005 else 0.04

/-- `Block.getBounceRestitution()`. -/
def bounceRestitution (b : Block) : Float32 :=
  if b.id == .slime_block then 1.0 else if isBouncy b then 0.75 else 0.0

/-- `Entity.restituteMovementAfterCollisions`: the velocity is cancelled along the axes on which
the minecart hit something. A minecart has no bounciness of its own, so it only bounces when it
lands, faster than gravity alone makes it, on a block that bounces (slime, beds, shelf
mushrooms): it is thrown back up with eight tenths of the restitution of the block
(`getBlockBounciness`), and `bounce` is announced. -/
def restituteMovementAfterCollisions (effectState : Block) (xCollision zCollision
    verticalCollision verticalCollisionBelow : Bool) (movement : Vec3) : CartM Unit := do
  let c ← getThe Cart
  let restitution : Float := 0.0
  let current := c.motion
  let after := if xCollision then { current with x := -current.x * restitution } else current
  let after := if zCollision then { after with z := -current.z * restitution } else after
  if verticalCollision then
    let gravity : Float := gravity c.d
    let restitution :=
      if verticalCollisionBelow then
        if !(-current.y ≤ gravity) && effectState.id != .honey_block then
          jmax restitution (bounceRestitution effectState * (0.8 : Float32)).toFloat
        else 0.0
      else restitution
    if restitution > 0.0 then
      let portionWithMovement := movement.y / current.y
      let gravityCompensation := portionWithMovement * gravity
      let effectiveDrag := 1.0 + portionWithMovement * ((0.95 : Float32).toFloat - 1.0)
      setMotion { after with y := (gravityCompensation - current.y) * effectiveDrag * restitution }
      withLevel (Component.Sculk.entityGameEvent "minecraft:bounce" c.index c.pos)
    else setMotion { after with y := (0.0 - current.y) * 1.0 * restitution }
  else setMotion after

/-- `AbstractMinecart.getCurrentBlockPosOrRailBelow()`. -/
def currentBlockPosOrRailBelow (l : Level) (pos : Vec3) : Pos :=
  let p := blockPosOf pos
  if (l.blockAt ⟨p.x, p.y - 1, p.z⟩).isRail then ⟨p.x, p.y - 1, p.z⟩ else p

/-- `Entity.applyMovementEmissionAndPlaySound` for an entity that emits events only: the
distance covered is added up, and each time it passes the next whole number while the minecart
is on the ground or on rails, a `step` event is announced. -/
def applyMovementEmission (movement : Vec3) (effectPos : Pos) (effectState : Block)
    (onRails : Bool) : CartM Unit := do
  let c ← getThe Cart
  let l ← level
  let movedDistance := (length movement * (0.6 : Float32).toFloat).toFloat32
  let horizontalMovedDistance := (hdist movement * (0.6 : Float32).toFloat).toFloat32
  let supportingPos := getOnPos l c 1.0E-5
  let supportingState := l.blockAt supportingPos
  let moveDist := c.d.moveDist +
    (if isClimbable supportingState then movedDistance else horizontalMovedDistance)
  modifyData fun d => { d with moveDist }
  if moveDist > c.d.nextStep && !supportingState.isAir then
    -- Entity.vibrationAndSoundEffectsFromBlock
    let mayStep (b : Block) : Bool := !b.isAir && (c.onGround || isClimbable b || onRails)
    let onlyEffect := supportingPos == effectPos
    let mut produced := false
    if mayStep effectState then
      produced := true
      if onlyEffect then
        withLevel (Component.Sculk.entityGameEvent "minecraft:step" c.index c.pos effectState)
    if !onlyEffect && mayStep supportingState then
      produced := true
      withLevel (Component.Sculk.entityGameEvent "minecraft:step" c.index c.pos supportingState)
    if produced then
      modifyData fun d =>
        { d with nextStep := (Float.ofInt (d.moveDist.toFloat.toInt64.toInt + 1)).toFloat32 }
    else if c.d.wasTouchingWater then
      -- a minecart in water that made no step swims
      modifyData fun d =>
        { d with nextStep := (Float.ofInt (d.moveDist.toFloat.toInt64.toInt + 1)).toFloat32 }
      withLevel (Component.Sculk.entityGameEvent "minecraft:swim" c.index c.pos)

/-- `AbstractMinecart.move(moverType, delta)` with the old behaviour: `Entity.move` followed by
the effects of the blocks. `onRails` is `AbstractMinecart.isOnRails()`. With `piston` the mover
is `MoverType.PISTON`: `piston` is the direction in which the piston moves, the blocks that move
that way are not in the way of the minecart (`Level.movingPistonShape`), and the movement is
limited to 0.51 a game tick along each axis (`Entity.limitPistonMovement`). -/
def move (delta : Vec3) (onRails : Bool) (piston : Option Direction := none) : CartM Unit := do
  let delta ←
    if piston.isSome then do
      let c ← getThe Cart
      let (delta, p) := Entity.limitPistonMovement (← level).gameTime
        { pistonDeltas := c.d.pistonDeltas, pistonDeltasGameTime := c.d.pistonDeltasGameTime } delta
      modifyData fun d =>
        { d with pistonDeltas := p.pistonDeltas, pistonDeltasGameTime := p.pistonDeltasGameTime }
      pure delta
    else pure delta
  if piston.isSome && delta == Vec3.zero then
    -- `Entity.move` returns; `AbstractMinecart.move` still applies the effects of the blocks
    applyEffectsFromBlocks
    return
  -- `stuckSpeedMultiplier`: a block that holds the minecart (a cobweb, powder snow) scales the
  -- movement, unless a piston makes it, and stops the minecart
  let stuck := (← getThe Cart).d.stuckSpeedMultiplier
  let delta ←
    if lengthSqr stuck > 1.0E-7 then do
      modifyThe Cart fun c =>
        { c with
          motion := ⟨0.0, 0.0, 0.0⟩
          d := { c.d with stuckSpeedMultiplier := ⟨0.0, 0.0, 0.0⟩ } }
      pure (if piston.isSome then delta else vmul delta stuck.x stuck.y stuck.z)
    else pure delta
  let c ← getThe Cart
  let l ← level
  -- Entity.collide
  if dynamicShapeNear l ((boundingBox c.pos).expandTowards delta) then unmodelled
  -- `getEntityCollisions`: the entities the minecart can run into on its way. The minecarts
  -- among them are obstacles; the others are not modelled
  if entityInReach l c (((boundingBox c.pos).expandTowards delta).inflate 1.0E-7 1.0E-7 1.0E-7) then
    unmodelled
  let (entities, unknown) :=
    Push.entityColliders l c.index true ((boundingBox c.pos).expandTowards delta)
  if unknown then unmodelled
  let movement :=
    if lengthSqr delta == 0.0 then delta
    else collideBoundingBox l c.collisionContext entities (boundingBox c.pos) delta piston
  let movementLength := lengthSqr movement
  if movementLength > 1.0E-7 || lengthSqr delta - movementLength < 1.0E-7 then
    if c.d.fallDistance != 0.0 && movementLength ≥ 1.0 then unmodelled
    setPos (vadd c.pos movement.x movement.y movement.z)
  let xCollision := !mthEqual delta.x movement.x
  let zCollision := !mthEqual delta.z movement.z
  let horizontalCollision := xCollision || zCollision
  let movedVertically := delta.y.abs > 0.0
  let verticalCollision := delta.y != movement.y
  let verticalCollisionBelow := verticalCollision && delta.y < 0.0
  -- Entity.setOnGroundWithMovement
  modifyThe Cart fun c =>
    { c with onGround := verticalCollisionBelow, d := { c.d with horizontalCollision } }
  checkSupportingBlock verticalCollisionBelow (some movement) piston
  let c ← getThe Cart
  let effectPos := getOnPosLegacy l c
  let effectState := l.blockAt effectPos
  checkFallDamage movement.y effectState
  -- `if (this.isRemoved())`: a TNT minecart that exploded on landing goes no further
  if !(← getThe Cart).alive then return
  if (movedVertically && verticalCollision) || horizontalCollision then
    restituteMovementAfterCollisions effectState xCollision zCollision verticalCollision
      verticalCollisionBelow movement
  applyMovementEmission movement effectPos effectState onRails
  let c ← getThe Cart
  let f := (blockSpeedFactor (← level) c).toFloat
  setMotion (vmul c.motion f 1.0 f)
  applyEffectsFromBlocks

/-- `AbstractMinecart.getMaxSpeed`: `0.4` blocks per tick, `0.2` in water
(`OldMinecartBehavior.getMaxSpeed`); a furnace minecart has half of that, in water three
quarters. -/
def maxSpeed (kind : MinecartKind) (inWater : Bool) : Float :=
  let max : Float := if inWater then 0.2 else 0.4
  if kind == .furnace then (if inWater then max * 0.75 else max * 0.5) else max

/-- `AbstractMinecart.comeOffTrack`: the movement of a minecart that is not on a rail. -/
def comeOffTrack : CartM Unit := do
  let c ← getThe Cart
  let max := maxSpeed c.kind c.d.wasTouchingWater
  let m := c.motion
  setMotion ⟨clamp m.x (-max) max, m.y, clamp m.z (-max) max⟩
  if c.onGround then setMotion (vscale (← getThe Cart).motion 0.5)
  move (← getThe Cart).motion false
  let c ← getThe Cart
  if !c.onGround then setMotion (vscale c.motion (0.95 : Float32).toFloat)

/-! ### The load -/

/-- `applyNaturalSlowdown(movement)`: the friction of the rail. A plain minecart keeps `0.96`
of its speed; a minecart with a container keeps more the emptier it is
(`AbstractMinecartContainer`); a furnace minecart is driven by its push (`MinecartFurnace`).
In water each of them keeps less. The vertical velocity is cleared. -/
def applyNaturalSlowdown (movement : Vec3) : CartM Vec3 := do
  let c ← getThe Cart
  match MinecartContainer.signal c.kind c.d with
  | some signal =>
    let keep : Float32 := 0.98
    let keep :=
      if c.d.hasLootTable then keep
      else
        let emptiness : Int := 15 - signal
        keep + (Float.ofInt emptiness).toFloat32 * 0.001
    let keep := if c.d.wasTouchingWater then keep * 0.95 else keep
    return vmul movement keep.toFloat 0.0 keep.toFloat
  | none =>
    let movement ←
      if c.kind == .furnace then do
        let push : Vec3 := ⟨c.d.pushX, c.d.pushY, c.d.pushZ⟩
        if lengthSqr push > 1.0E-7 then
          -- MinecartFurnace.calculateNewPushAlong
          let push :=
            if hdistSqr push > 1.0E-4 && hdistSqr movement > 0.001 then
              let projected :=
                if lengthSqr movement == 0.0 then movement
                else
                  let dot := push.x * movement.x + push.y * movement.y + push.z * movement.z
                  vscale (vscale movement dot) (1.0 / lengthSqr movement)
              vscale (normalize projected) (length push)
            else push
          modifyData fun d => { d with pushX := push.x, pushY := push.y, pushZ := push.z }
          let pushed := vadd (vmul movement 0.8 0.0 0.8) push.x push.y push.z
          pure (if c.d.wasTouchingWater then vscale pushed 0.1 else pushed)
        else pure (vmul movement 0.98 0.0 0.98)
      else pure movement
    let slowed := vmul movement 0.96 0.0 0.96
    return if c.d.wasTouchingWater then vscale slowed (0.95 : Float32).toFloat else slowed

/-- `activateMinecart(level, x, y, z, state)`: what an activator rail does to the minecart
standing on it. An active rail primes a TNT minecart and disables a hopper minecart, an inactive
one enables it again. In a plain minecart an active rail starts the hurt animation, which is not
kept; in a command block minecart it runs the command
(`MinecartContainer.activateCommandBlock`). -/
def activateMinecart (powered : Bool) : CartM Unit := do
  let c ← getThe Cart
  match c.kind with
  | .tnt => if powered && c.d.fuse < 0 then modifyData fun d => { d with fuse := 80 }
  | .hopper => modifyData fun d => { d with enabled := !powered }
  | .commandBlock => if powered then withLevel (MinecartContainer.activateCommandBlock c.index)
  | _ => pure ()

/-! ### Moving along rails -/

/-- `OldMinecartBehavior.moveAlongTrack`: the movement of a minecart on the rail at `pos`,
whose shape is `shape`. -/
def moveAlongTrack (pos : Pos) (state : Block) (shape : Shape) : CartM Unit := do
  let l ← level
  modifyData fun d => { d with fallDistance := 0.0 }
  let c ← getThe Cart
  let x := c.pos.x
  let z := c.pos.z
  let oldPos := getPos l x c.pos.y z
  let y := ofInt pos.y
  let powerTrack :=
    match state with
    | .poweredRail .powered_rail s => s.powered
    | _ => false
  let haltTrack :=
    match state with
    | .poweredRail .powered_rail s => !s.powered
    | _ => false
  let slideSpeed : Float := if c.d.wasTouchingWater then 0.0078125 * 0.2 else 0.0078125
  let movement := c.motion
  let (movement, y) :=
    match shape with
    | .ascending_east => (vadd movement (-slideSpeed) 0.0 0.0, y + 1.0)
    | .ascending_west => (vadd movement slideSpeed 0.0 0.0, y + 1.0)
    | .ascending_north => (vadd movement 0.0 0.0 slideSpeed, y + 1.0)
    | .ascending_south => (vadd movement 0.0 0.0 (-slideSpeed), y + 1.0)
    | _ => (movement, y)
  let ((e0x, e0y, e0z), (e1x, e1y, e1z)) := exits shape
  let xD := ofInt (e1x - e0x)
  let zD := ofInt (e1z - e0z)
  let length := (xD * xD + zD * zD).sqrt
  let flip := movement.x * xD + movement.z * zD
  let (xD, zD) := if flip < 0.0 then (-xD, -zD) else (xD, zD)
  let pow := jmin 2.0 (hdist movement)
  let movement : Vec3 := ⟨pow * xD / length, movement.y, pow * zD / length⟩
  let movement :=
    if haltTrack then
      if hdist movement < 0.03 then ⟨0.0, 0.0, 0.0⟩ else vmul movement 0.5 0.0 0.5
    else movement
  setMotion movement
  let x0 := ofInt pos.x + 0.5 + ofInt e0x * 0.5
  let z0 := ofInt pos.z + 0.5 + ofInt e0z * 0.5
  let x1 := ofInt pos.x + 0.5 + ofInt e1x * 0.5
  let z1 := ofInt pos.z + 0.5 + ofInt e1z * 0.5
  let xD := x1 - x0
  let zD := z1 - z0
  let progress :=
    if xD == 0.0 then z - ofInt pos.z
    else if zD == 0.0 then x - ofInt pos.x
    else
      let xx := x - x0
      let zz := z - z0
      (xx * xD + zz * zD) * 2.0
  let x := x0 + xD * progress
  let z := z0 + zD * progress
  setPos ⟨x, y, z⟩
  let max := maxSpeed c.kind c.d.wasTouchingWater
  move ⟨clamp (1.0 * movement.x) (-max) max, 0.0, clamp (1.0 * movement.z) (-max) max⟩ true
  let c ← getThe Cart
  let fx := floor c.pos.x - pos.x
  let fz := floor c.pos.z - pos.z
  if e0y != 0 && fx == e0x && fz == e0z then
    setPos ⟨c.pos.x, c.pos.y + ofInt e0y, c.pos.z⟩
  else if e1y != 0 && fx == e1x && fz == e1z then
    setPos ⟨c.pos.x, c.pos.y + ofInt e1y, c.pos.z⟩
  setMotion (← applyNaturalSlowdown (← getThe Cart).motion)
  let c ← getThe Cart
  match getPos (← level) c.pos.x c.pos.y c.pos.z, oldPos with
  | some newPos, some oldPos =>
    let speed := (oldPos.y - newPos.y) * 0.05
    let otherPow := hdist c.motion
    if otherPow > 0.0 then
      setMotion (vmul c.motion ((otherPow + speed) / otherPow) 1.0 ((otherPow + speed) / otherPow))
    setPos ⟨c.pos.x, newPos.y, c.pos.z⟩
  | _, _ => pure ()
  let c ← getThe Cart
  let xn := floor c.pos.x
  let zn := floor c.pos.z
  if xn != pos.x || zn != pos.z then
    let otherPow := hdist c.motion
    setMotion ⟨otherPow * ofInt (xn - pos.x), c.motion.y, otherPow * ofInt (zn - pos.z)⟩
  if powerTrack then
    let c ← getThe Cart
    let v := c.motion
    let speedLength := hdist v
    if speedLength > 0.01 then
      setMotion (vadd v (v.x / speedLength * 0.06) 0.0 (v.z / speedLength * 0.06))
    else
      let l ← level
      let conductor (d : Direction) : Bool := (l.blockAt (pos.step d)).isConductor
      match shape with
      | .east_west =>
        let dx := if conductor .west then 0.02 else if conductor .east then -0.02 else v.x
        setMotion ⟨dx, v.y, v.z⟩
      | .north_south =>
        let dz := if conductor .north then 0.02 else if conductor .south then -0.02 else v.z
        setMotion ⟨v.x, v.y, dz⟩
      | _ => pure ()

/-! ### The tick -/

/-- The entity guard of `checkSurroundings`: an entity that the minecart and it act on each
other with in a way that is not modelled is in the minecart's reach (`entityInReach` with
`hitbox`: mobs, boats, entities the model knows too little
about), or an armour stand pushes the minecart (`standPushes`). Other minecarts are not among
them: what minecarts do to each other is modelled (`Redstone.Entity.Push`). -/
def entityGuard (l : Level) (c : Cart) : Bool := entityInReach l c (hitbox c) || standPushes l c

/-- `Entity.updateFluidInteraction()` for a minecart, which `AbstractMinecart.tick` calls after
the minecart moved (`Redstone.Entity.Fluid`). In water the fall distance is reset, and a
minecart that was not in water before makes a splash, a game event, unless this is its first
tick; then water and lava push it along their flow. A minecart that is in lava
(`Entity.isInLava`, never in its first tick) is hurt once more (`AbstractMinecart.tick`:
`lavaIgnite`, `lavaHurt`) and its fall distance is halved. A minecart in water (`isInWater`)
is slower, falls slower and slows down faster: see `gravity`, `maxSpeed`,
`applyNaturalSlowdown` and `moveAlongTrack`. The numbers that the splash draws
(`Entity.Fluid.splashRandom`) come from the minecart's own generator, the one a TNT minecart
later draws the power of its explosion from. -/
def updateFluidInteraction : CartM Unit := do
  let c ← getThe Cart
  let found := Entity.Fluid.update (← level) (boundingBox c.pos)
  let inWater := found.inWater
  if inWater then modifyData fun d => { d with fallDistance := 0.0 }
  modifyData fun d => { d with wasTouchingWater := inWater, firstTick := false }
  setMotion (found.push c.motion)
  if inWater && !c.d.wasTouchingWater && !c.d.firstTick then
    -- `doWaterSplashEffect`: the sound and the particles take numbers from `Entity.random`
    modifyData fun d =>
      let r := d.random.getD (Entity.randomAfterUuid (c.index + 2))
      { d with random := some (Entity.Fluid.splashRandom r 0x3f7ae148) }
    withLevel (Component.Sculk.entityGameEvent "minecraft:splash" c.index c.pos)
  if found.inLava && !c.d.firstTick then
    withLevel (do lavaIgnite c.index; lavaHurt c.index c.actor)
    modifyData fun d => { d with fallDistance := d.fallDistance * 0.5 }

/-- The container guard of `checkSurroundings`: the minecart is on a detector rail behind which
a comparator would read something the model cannot tell (`MinecartContainer.detectorUnknown`).
What hoppers, droppers and crafters do with a minecart that has a container is modelled
(`HopperBlockEntity.getContainerAt` finds the minecart, see
`Redstone.Component.Container.getEntityContainer`), and what remains left out of that sets
`Level.overflow` where it happens (`Redstone.Entity.Minecart.Slots`). -/
def containerGuard (l : Level) (c : Cart) : Bool :=
  MinecartContainer.detectorUnknown l c.kind c.d c.pos

/-- The model's check for what it leaves out around the minecart: another entity in its reach
(`entityGuard`), or a load that a detector rail cannot be read from (`containerGuard`). It is
made before and after the minecart moves, so that it also covers what the other entities do to
the minecart in their own ticks. Fluids need no guard: water and lava are modelled
(`updateFluidInteraction`, `lavaHurt`). -/
def checkSurroundings : CartM Unit := do
  let c ← getThe Cart
  let l ← level
  if entityGuard l c then unmodelled
  if containerGuard l c then unmodelled

/-- `OldMinecartBehavior.tick` on the server. `old` and `yRotO` are the position and the yaw
before the tick (`Entity.xo`, `zo`, `yRotO`). -/
def behaviorTick (old : Vec3) (yRotO : Float32) : CartM Unit := do
  -- Entity.applyGravity: `getGravity()` is zero for an entity with `NoGravity`
  unless (← getThe Cart).d.noGravity do
    setMotion (vadd (← getThe Cart).motion 0.0 (-(gravity (← getThe Cart).d)) 0.0)
  let c ← getThe Cart
  let l ← level
  let pos := currentBlockPosOrRailBelow l c.pos
  let state := l.blockAt pos
  modifyData fun d => { d with onRails := (railShape? state).isSome }
  match railShape? state with
  | some shape =>
    moveAlongTrack pos state shape
    match state with
    | .poweredRail .activator_rail s => activateMinecart s.powered
    | _ => pure ()
  | none => comeOffTrack
  applyEffectsFromBlocks
  modifyData fun d => { d with xRot := 0.0 }
  let c ← getThe Cart
  let xDiff := old.x - c.pos.x
  let zDiff := old.z - c.pos.z
  if xDiff * xDiff + zDiff * zDiff > 0.001 then
    let yRot := (atan2 zDiff xDiff * 180.0 / pi).toFloat32
    modifyData fun d => { d with yRot := if d.flipped then yRot + 180.0 else yRot }
  let c ← getThe Cart
  let rotDiff := (wrapDegrees (c.d.yRot - yRotO)).toFloat
  if rotDiff < -170.0 || rotDiff ≥ 170.0 then
    modifyData fun d => { d with yRot := d.yRot + 180.0, flipped := !d.flipped }
  modifyData fun d => { d with xRot := fmod360 d.xRot, yRot := fmod360 d.yRot }
  let c ← getThe Cart
  if c.alive then withLevel (Push.pushAndPickupEntities c.index)
  else
    -- a minecart that broke or exploded in this tick is no longer in the level, but its tick
    -- goes on, and it still pushes the minecarts next to it (`Push.pushAndPickupEntities`)
    StateT.lift <| Push.pushAndPickupEntities c.index
      (ghost := some ⟨c.index, ⟨c.pos, c.motion, c.onGround⟩, .minecart c.kind c.d⟩)

/-- What the subclasses add to `tick()` after `AbstractMinecart.tick()`: the fuse of a TNT
minecart burns down and the minecart explodes when it runs out or when the minecart runs into
something (`MinecartTNT`); a furnace minecart burns its fuel and loses its push when the fuel
is gone (`MinecartFurnace`); a hopper minecart that is enabled takes in an item
(`MinecartHopper.tryConsumeItems`). -/
def kindTick : CartM Unit := do
  let c ← getThe Cart
  match c.kind with
  | .tnt =>
    if c.d.fuse > 0 then modifyData fun d => { d with fuse := d.fuse - 1 }
    else if c.d.fuse == 0 then explode (hdistSqr c.motion)
    if c.d.horizontalCollision && hdistSqr c.motion ≥ (0.01 : Float32).toFloat then
      explode (hdistSqr c.motion)
  | .furnace =>
    if c.d.fuel > 0 then modifyData fun d => { d with fuel := d.fuel - 1 }
    if (← getThe Cart).d.fuel ≤ 0 then
      modifyData fun d => { d with pushX := 0.0, pushY := 0.0, pushZ := 0.0 }
  | .hopper => withLevel (MinecartContainer.tryConsumeItems c.index)
  | _ => pure ()

/-- `tick()` of a minecart: `Entity.commonTick`, `AbstractMinecart.tick` and the additions of
the subclasses. A minecart that fell 64 blocks below the world is removed
(`Entity.checkBelowWorld`). -/
def cartTick : CartM Unit := do
  let c ← getThe Cart
  let old := c.pos
  let yRotO := c.d.yRot
  if c.pos.y < -128.0 then
    StateT.lift (Level.removeEntity c.index)
    modifyThe Cart fun c => { c with alive := false }
    return
  -- `Entity.commonTick`: `tickCount++`
  modifyData fun d => { d with tickCount := d.tickCount + 1 }
  -- `AbstractMinecart.tick`: the damage wears off
  modifyData fun d => if d.damage > 0.0 then { d with damage := d.damage - 1.0 } else d
  checkSurroundings
  behaviorTick old yRotO
  updateFluidInteraction
  checkSurroundings
  kindTick
  store

/-- `PistonMovingBlockEntity.moveEntityByPiston` for the minecart with the given index:
`AbstractMinecart.move(MoverType.PISTON, delta)` while the blocks that move in `pistonDirection`
are not in its way, followed by the effects of the blocks between the old position and the new
one (`Entity.applyEffectsFromBlocks(previousPos, position())`). A minecart that the push takes
to another entity section enters it after the entities that entered it in their ticks, as
`Level.moveEntity` has it. -/
def moveByPiston (index : Nat) (delta : Vec3) (pistonDirection : Direction) : M Unit := do
  let l ← get
  match l.entity? index with
  | some ⟨_, base, .minecart kind d⟩ =>
    let act : CartM Unit := do
      move delta d.onRails (some pistonDirection)
      let c ← getThe Cart
      let now ← level
      let effectPos := if c.onGround then some (getOnPosLegacy now c) else none
      withLevel (Touch.applyEffectsFromBlocks dims c.index effectPos [⟨base.pos, c.pos, none⟩]
        (fluidEffects c.index c.actor))
      store
    discard <| act.run
      ⟨index, kind, base.pos, base.motion, base.onGround, d, true, l.nextEntityIndex + 1⟩
    Level.modifyEntity index fun e =>
      match e.data with
      | .minecart kind d =>
        if Level.sectionOf base.pos != Level.sectionOf e.base.pos then
          let entry := (l.gameTime, l.nextEntityIndex + 1)
          { e with data := .minecart kind { d with sectionEntry := entry } }
        else e
      | _ => e
  | _ => pure ()

/-- `tick()`: what the minecart with the given index does in a game tick. -/
def tick (index : Nat) : M Unit := do
  match (← get).entity? index with
  | some ⟨_, base, .minecart kind d⟩ =>
    discard <| cartTick.run ⟨index, kind, base.pos, base.motion, base.onGround, d, true, index + 1⟩
  | _ => pure ()

/-- The behaviour of the entity. -/
def behaviour : EntityBehaviour := ⟨tick⟩

end Redstone.Entity.Minecart
