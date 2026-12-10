module

public import RedstoneCore.Mechanics.Tick

/-!
# Redstone dust

Java classes: `RedStoneWireBlock`, `RedstoneWireEvaluator`, `DefaultRedstoneWireEvaluator`.

Redstone dust lies on top of a block. Each of its four sides is connected to nothing, to the
side, or up the neighbouring block, and it carries a power from 0 to 15. Its power is the
larger of the strongest signal it receives from blocks other than dust and one less than the
strongest power of the dust around it (next to it, or one level up or down where no conductor
is in the way). It gives its power to the block below it and to the blocks its sides point to.

Only the default evaluator is formalized; the experimental one (`ExperimentalRedstoneWireEvaluator`)
is behind a feature flag that is off.

The shape of dust is computed from the level (`connectionState?`), and the functions here
return it as that computation. It is written out, field by field, before it is compared with
another state or stored: by `Level.setBlock` and by the shape update for every block
(`Block.strict`), and here by `useWithoutItem` for its own comparison.

## The faces of a moving block

Dust asks whether faces of neighbouring blocks are sturdy: the top of the block it lies on
(`canSurviveOn`), and the top and one side of a block next to it that it may climb
(`getConnectingSide`). For a `moving_piston` with its block entity the answer depends on the
block entity. In a reaction (which can fail) such a question leaves the subset
(`faceSturdy?`). The signal of dust (`getSignal`), however, is a plain number that cannot fail,
and it depends on whether dust climbs a neighbour, so on the top face of that neighbour. For
this one question the top face of a moving block is computed exactly from its block entity
(`movingTopSturdy`), as the full model this one replaced computed it
(`git show b8c92ea5~1:formal/Redstone/Redstone/Block/Entity/Piston.lean`, `supportMasks`).

## What is left out (each of these leaves the subset)

* Any question a reaction asks about a face of a `moving_piston` that has its block entity:
  whether dust can lie on it (`canSurvive`, `neighborChanged`, the shape update from below), and
  whether dust next to it climbs it (`getConnectingSide`, when there is dust on top of it).
* A drop while drops are forbidden: dust that loses its support drops itself
  (`Level.dropResources`, `Level.destroyBlock`).

Not formalized at all, since nothing of the subset depends on them: the experimental evaluator,
the shapes, particles, `rotate` and `mirror`. Hoppers, trapdoors and shulker boxes, which dust
treats specially, are not in the palette.
-/

@[expose] public section

namespace Redstone.Component.Dust

open Blocks (RedstoneWire)

/-- `RedstoneSide.isConnected`. -/
def isConnected (s : RedstoneSide) : Bool := s != .none

/-- The value of the property `PROPERTY_BY_DIRECTION.get(d)`. Only horizontal directions have
one; the others give `none`. -/
def side (s : RedstoneWire) : Direction → RedstoneSide
  | .north => s.north
  | .east => s.east
  | .south => s.south
  | .west => s.west
  | _ => .none

/-- `state.setValue(PROPERTY_BY_DIRECTION.get(d), v)`. -/
def setSide (s : RedstoneWire) (d : Direction) (v : RedstoneSide) : RedstoneWire :=
  match d with
  | .north => { s with north := v }
  | .east => { s with east := v }
  | .south => { s with south := v }
  | .west => { s with west := v }
  | _ => s

/-- `defaultBlockState().setValue(POWER, power)`: the dot. -/
def dotState (power : Fin 16) : RedstoneWire := ⟨.none, .none, power, .none, .none⟩

/-- `crossState.setValue(POWER, power)`. -/
def crossState (power : Fin 16) : RedstoneWire := ⟨.side, .side, power, .side, .side⟩

/-- `isCross(state)`: all four sides are connected. -/
def isCross (s : RedstoneWire) : Bool :=
  isConnected s.north && isConnected s.south && isConnected s.east && isConnected s.west

/-- `isDot(state)`: no side is connected. -/
def isDot (s : RedstoneWire) : Bool :=
  !isConnected s.north && !isConnected s.south && !isConnected s.east && !isConnected s.west

/-- `state.is(Blocks.REDSTONE_WIRE)`, read off the constructor of the block state. -/
def isWire : Block → Bool
  | .redstoneWire _ => true
  | _ => false

theorem isWire_eq_is (b : Block) : isWire b = b.is .redstone_wire := by
  cases b <;> first | rfl | (rename_i i; cases i <;> rfl) | (rename_i i _; cases i <;> rfl)

/-! ### Faces of neighbours -/

/-- `state.isFaceSturdy(level, pos, d)` of the block `b` at `q` (`b` need not be the block the
level has at `q`: a shape update passes the state it knows). Every block of the palette answers
from its state, except a `moving_piston`, whose shape comes from the block entity at `q`
(`MovingPistonBlock.getCollisionShape`): with a piston block entity there the answer is not
modelled (`none`); without one the shape is empty, as its attributes say. -/
def faceSturdy? (l : Level) (q : Pos) (b : Block) (d : Direction) : Option Bool :=
  match b with
  | .movingPiston _ =>
    match l.blockEntities q with
    | some (.piston _) => none
    | _ => some (b.attrs.isFaceSturdy d)
  | _ => some (b.attrs.isFaceSturdy d)

/-- `PistonMovingBlockEntity.getMovementDirection()`. -/
def movementDirection (be : BlockEntities.Piston) : Direction :=
  if be.extending then be.direction else be.direction.opposite

/-- The top face of a `moving_piston` with the block entity `be` is sturdy
(`isFaceSturdy(level, pos, UP)` on `PistonMovingBlockEntity.getCollisionShape`, with no entity
being moved, so `NOTIFY_DIRECTION` is unset). The shape is the moved block displaced by what is
left of its way (`progress` is 0, 1/2 or 1), together with the extended base for the base of a
retracting piston. This is the top bit of `supportMasks` of the full model this one replaced,
which was checked there against the general computation on shapes:

* the base of a retracting piston: the extended base, whose top is sturdy when it faces down,
  until the head is in, when it is the full cube;
* the head of an extending piston: sturdy only once arrived, for a head that faces up;
* a moved full cube: sturdy once arrived, and half way when it moves down (it then fills the
  top half of its block);
* another moved block (a slab or a honey block, each a single box): arrived, its own top face;
  half way, only a bottom slab moving down covers the top face; at the start, nothing.

A piston always makes the moved state of its own head or base face its direction; a block
entity that does not is never created and answers `false`. -/
def movingTopSturdy (be : BlockEntities.Piston) : Bool :=
  let arrived := be.progress ≥ 2
  let half := be.progress == 1
  if be.isSourcePiston then
    match be.movedState with
    | .pistonBase _ s =>
      !be.extending && s.facing == be.direction && (arrived || s.facing == .down)
    | .pistonHead h =>
      be.extending && h.facing == be.direction && arrived && h.facing == .up
    | _ => false
  else
    let a := be.movedState.attrs
    if a.sturdyFull == 63 then arrived || (half && movementDirection be == .down)
    else if arrived then a.isFaceSturdy .up
    else half && be.movedState == .slab ⟨.bottom⟩ && movementDirection be == .down

/-- The top face of the block `b` at `q` is sturdy, with moving blocks computed exactly
(`movingTopSturdy`). For `getSignal`, which cannot fail. -/
def topSturdy (l : Level) (q : Pos) (b : Block) : Bool :=
  match b with
  | .movingPiston _ =>
    match l.blockEntities q with
    | some (.piston be) => movingTopSturdy be
    | _ => b.attrs.isFaceSturdy .up
  | _ => b.attrs.isFaceSturdy .up

/-- `canSurviveOn(level, pos, state)`: dust can lie on the block `b` at `q`: its top face is
sturdy (`state.isFaceSturdy(level, pos, Direction.UP)`; there is no hopper in the palette). -/
def canSurviveOn (l : Level) (q : Pos) (b : Block) : Option Bool := faceSturdy? l q b .up

/-- `canSurvive`: dust can lie on the block below `p`. -/
def canSurvive (l : Level) (p : Pos) : Option Bool :=
  let q := p.step .down
  canSurviveOn l q (l.blockAt q)

/-! ### Connections -/

/-- `BlockState.shouldRedstoneWireConnectTo(level, pos, direction)` (`RedStoneWireBlock.
shouldConnectTo`): dust connects to the block `b` lying in direction `direction` from it;
`none` stands for Java's `null`, used for a block one level up or down. Dust connects to dust;
a repeater only along its facing axis; an observer only when it faces away from the dust (its
output is at its back); every other signal source of the palette on every side. -/
def shouldConnectTo (b : Block) (direction : Option Direction) : Bool :=
  match b with
  | .redstoneWire _ => true
  | .repeater s =>
    direction = some s.facing.toDirection || direction = some s.facing.toDirection.opposite
  | .observer s => direction = some s.facing
  | _ => b.attrs.signalSource && direction.isSome

/-- The block above `p` is not a conductor, so the dust at `p` can connect upwards
(`!level.getBlockState(pos.above()).isRedstoneConductor(level, pos)`). -/
def canConnectUp (l : Level) (p : Pos) : Bool := !(l.blockAt (p.step .up)).isConductor

/-- `getConnectingSide(level, pos, direction, canConnectUp)`: how the dust at `p` connects
towards `d`. The game first asks whether the dust can lie on the neighbour and then whether
dust above it connects; both are questions without side effects, and they are asked here in
the other order, so that a neighbour whose top face is not modelled matters only when there is
dust on top of it. -/
def connectingSide? (l : Level) (p : Pos) (d : Direction) (canConnectUp : Bool) :
    Option RedstoneSide := do
  let relPos := p.step d
  let rel := l.blockAt relPos
  if canConnectUp && shouldConnectTo (l.blockAt (relPos.step .up)) none then
    if ← canSurviveOn l relPos rel then
      return if ← faceSturdy? l relPos rel d.opposite then .up else .side
  return if !shouldConnectTo rel (some d) &&
      (rel.isConductor || !shouldConnectTo (l.blockAt (relPos.step .down)) none) then .none
    else .side

/-- Whether `getConnectingSide(level, pos, direction, canConnectUp)` is connected, computed
without failing (`topSturdy`): `.up` and `.side` are both connected, so the face of the
neighbour towards the dust does not matter. -/
def connects (l : Level) (p : Pos) (d : Direction) (canConnectUp : Bool) : Bool :=
  let relPos := p.step d
  let rel := l.blockAt relPos
  (canConnectUp && shouldConnectTo (l.blockAt (relPos.step .up)) none && topSturdy l relPos rel) ||
    shouldConnectTo rel (some d) ||
    (!rel.isConductor && shouldConnectTo (l.blockAt (relPos.step .down)) none)

/-- The second half of `getConnectionState(level, state, pos)`: `s` was the state, and the
missing connections (`getMissingConnections` of the dot of the same power) are `north`, `east`,
`south` and `west`. A dot that connects to nothing stays a dot; otherwise a line with one end is
extended to the other side, and dust with no connection becomes a cross. -/
def connectionShape (s : RedstoneWire) (north east south west : RedstoneSide) : RedstoneWire :=
  let wasDot := isDot s
  let s : RedstoneWire := ⟨east, north, s.power, south, west⟩
  if wasDot && isDot s then s
  else
    let north := isConnected s.north
    let south := isConnected s.south
    let east := isConnected s.east
    let west := isConnected s.west
    let northSouthEmpty := !north && !south
    let eastWestEmpty := !east && !west
    let s := if !west && northSouthEmpty then { s with west := .side } else s
    let s := if !east && northSouthEmpty then { s with east := .side } else s
    let s := if !north && eastWestEmpty then { s with north := .side } else s
    let s := if !south && eastWestEmpty then { s with south := .side } else s
    s

/-- `getConnectionState(level, state, pos)`: the shape of the dust at `p`. Only the power of
`s` and whether it is a dot matter. -/
def connectionState? (l : Level) (s : RedstoneWire) (p : Pos) : Option RedstoneWire := do
  let up := canConnectUp l p
  let north ← connectingSide? l p .north up
  let east ← connectingSide? l p .east up
  let south ← connectingSide? l p .south up
  let west ← connectingSide? l p .west up
  return connectionShape s north east south west

/-- `getConnectionState` in a reaction: leaves the subset where it is not modelled. -/
def connectionState (s : RedstoneWire) (p : Pos) : M RedstoneWire := do
  let some s := connectionState? (← get) s p | outOfSubset
  return s

/-- Which sides of `getConnectionState(level, state, pos)` are connected, as a shape whose
connected sides are all `side` (`connects`). -/
def connectedSides (l : Level) (s : RedstoneWire) (p : Pos) : RedstoneWire :=
  let up := canConnectUp l p
  let c (d : Direction) : RedstoneSide := if connects l p d up then .side else .none
  connectionShape s (c .north) (c .east) (c .south) (c .west)

/-- `getStateForPlacement`: the state of dust placed at `p` by a player,
`getConnectionState(level, crossState, pos)`. -/
def stateForPlacement (p : Pos) : M RedstoneWire := connectionState (crossState 0) p

/-- `updateShape`: the reaction of the dust `s` at `p` to a shape update from direction `d`,
where the neighbour at `neighborPos` now is `neighbor`. -/
def updateShape (s : RedstoneWire) (p : Pos) (d : Direction) (neighborPos : Pos)
    (neighbor : Block) : M Block := do
  let l ← get
  match d with
  | .down =>
    let some ok := canSurviveOn l neighborPos neighbor | outOfSubset
    return if ok then .redstoneWire s else .AIR
  | .up => return .redstoneWire (← connectionState s p)
  | _ =>
    let some c := connectingSide? l p d (canConnectUp l p) | outOfSubset
    if isConnected c == isConnected (side s d) && !isCross s then
      return .redstoneWire (setSide s d c)
    else return .redstoneWire (← connectionState (setSide (crossState s.power) d c) p)

/-- `updateIndirectNeighbourShapes`: shape updates for the dust one level down or up from each
connected side, unless there is dust right next to that side. -/
def updateIndirectNeighbourShapes (s : RedstoneWire) (p : Pos) (flags limit : Nat) : M Unit :=
  Direction.horizontals.forM fun d => do
    if isConnected (side s d) && !isWire (← Level.getBlock (p.step d)) then
      for q in [(p.step d).step .down, (p.step d).step .up] do
        if isWire (← Level.getBlock q) then
          let neighborPos := q.step d.opposite
          Level.Core.neighborShapeChanged Level.runUpdates d.opposite q neighborPos
            (← Level.getBlock neighborPos) flags limit

/-! ### Power -/

/-- The environment as it is while `RedStoneWireBlock.shouldSignal` is false: `getSignal` and
`getDirectSignal` of dust return 0. -/
def muted (env : Env) : Env :=
  { env with
    block := fun b =>
      match b with
      | .redstoneWire _ =>
        { env.block b with signal := fun _ _ _ => 0, directSignal := fun _ _ _ => 0 }
      | _ => env.block b }

/-- `getBlockSignal(level, pos)`: the strongest signal `p` receives from its neighbours when
dust gives none. -/
def blockSignal (env : Env) (l : Level) (p : Pos) : Nat := l.bestNeighborSignalAt (muted env) p

/-- `getWireSignal(pos, state)`: the power of `b` if it is dust. -/
def wireSignal : Block → Nat
  | .redstoneWire s => s.power
  | _ => 0

/-- `getIncomingWireSignal(level, pos)`: one less than the strongest power of the dust next to
`p`, on top of a neighbouring conductor (unless a conductor covers `p`), or below a neighbour
that is not a conductor. -/
def incomingWireSignal (l : Level) (p : Pos) : Nat :=
  let aboveConducts := (l.blockAt (p.step .up)).isConductor
  let best := Direction.horizontals.foldl
    (fun best d =>
      let neighborPos := p.step d
      let neighbor := l.blockAt neighborPos
      let best := max best (wireSignal neighbor)
      if neighbor.isConductor && !aboveConducts then
        max best (wireSignal (l.blockAt (neighborPos.step .up)))
      else if !neighbor.isConductor then
        max best (wireSignal (l.blockAt (neighborPos.step .down)))
      else best) 0
  best - 1

/-- `calculateTargetStrength(level, pos)`: the power dust at `p` should have. -/
def targetStrength (env : Env) (l : Level) (p : Pos) : Nat :=
  let signal := blockSignal env l p
  if signal = 15 then signal else max signal (incomingWireSignal l p)

/-- `BlockPos.hashCode` spread as `HashMap.hash` does, reduced to an index of a table with 16
buckets. -/
def hashBucket (p : Pos) : Nat :=
  let h := (((p.y + p.z * 31) * 31 + p.x) % 4294967296).toNat
  (h ^^^ (h >>> 16)) % 16

/-- The order in which a `HashSet<BlockPos>` iterates over positions added in the order `ps`:
by bucket, then by order of insertion. This holds as long as the set has at most 12 elements
(the table then has 16 buckets) and fewer than 8 in each bucket. -/
def hashSetOrder (ps : List Pos) : List Pos :=
  (List.range 16).flatMap fun b => ps.filter (hashBucket · == b)

/-- `DefaultRedstoneWireEvaluator.updatePowerStrength(level, pos, state, ...)`: gives the dust
at `p` the power it should have and, if it changed, sends neighbour updates around `p` and
around its six neighbours, in the order of a hash set. -/
def updatePowerStrength (p : Pos) (s : RedstoneWire) : M Unit := do
  let target := targetStrength (← read) (← get) p
  if s.power.val ≠ target then
    if (← Level.getBlock p) = .redstoneWire s then
      discard <| Level.setBlock p (.redstoneWire { s with power := Fin.ofNat 16 target }) 2
    (hashSetOrder (p :: Direction.values.map p.step)).forM fun q =>
      Level.updateNeighborsAt q .redstone_wire

/-- `checkCornerChangeAt(level, pos)`: if there is dust at `p`, neighbour updates around it and
around its six neighbours. -/
def checkCornerChangeAt (p : Pos) : M Unit := do
  if isWire (← Level.getBlock p) then
    Level.updateNeighborsAt p .redstone_wire
    Direction.values.forM fun d => Level.updateNeighborsAt (p.step d) .redstone_wire

/-- `updateNeighborsOfNeighboringWires(level, pos)`: `checkCornerChangeAt` for the four
horizontal neighbours, then for the position on top of each neighbour that is a conductor, or
below each one that is not. -/
def updateNeighborsOfNeighboringWires (p : Pos) : M Unit := do
  Direction.horizontals.forM fun d => checkCornerChangeAt (p.step d)
  Direction.horizontals.forM fun d => do
    let target := p.step d
    if ← Level.isRedstoneConductorAt target then checkCornerChangeAt (target.step .up)
    else checkCornerChangeAt (target.step .down)

/-! ### Reactions -/

/-- `onPlace`: when dust replaces another block, its power is updated, then come neighbour
updates around the positions above and below it (`Direction.Plane.VERTICAL` is up, down), then
`updateNeighborsOfNeighboringWires`. -/
def onPlace (s : RedstoneWire) (p : Pos) (old : Block) : M Unit := do
  if !isWire old then
    updatePowerStrength p s
    [Direction.up, Direction.down].forM fun d =>
      Level.updateNeighborsAt (p.step d) .redstone_wire
    updateNeighborsOfNeighboringWires p

/-- `affectNeighborsAfterRemoval`: unless a piston moved the dust, neighbour updates around its
six neighbours, then `updatePowerStrength` for the removed state (which only sends updates,
since the dust is gone), then `updateNeighborsOfNeighboringWires`. -/
def affectNeighborsAfterRemoval (s : RedstoneWire) (p : Pos) (movedByPiston : Bool) : M Unit := do
  if !movedByPiston then
    Direction.values.forM fun d => Level.updateNeighborsAt (p.step d) .redstone_wire
    updatePowerStrength p s
    updateNeighborsOfNeighboringWires p

/-- `neighborChanged`: dust that lost its support drops (`dropResources`) and is removed;
otherwise its power is updated. -/
def neighborChanged (s : RedstoneWire) (p : Pos) : M Unit := do
  let some ok := canSurvive (← get) p | outOfSubset
  if ok then updatePowerStrength p s
  else
    Level.dropResources (.redstoneWire s) p
    discard <| Level.removeBlock p false

/-- `getSignal`: dust gives its power to the block below it and to the neighbours its sides are
connected to, and nothing to the block above it. `d` points from the neighbour that asks to the
dust, so the block below asks with `up`. The connections are computed again from the level, not
read from the state (`connectedSides`). -/
def signal (s : RedstoneWire) (l : Level) (p : Pos) (d : Direction) : Nat :=
  if d = .down then 0
  else if s.power.val = 0 then 0
  else if d ≠ .up && !isConnected (side (connectedSides l s p) d.opposite) then 0
  else s.power

/-- `updatesOnShapeChange(level, pos, oldState, newState)`: after a click changed the shape,
neighbour updates around each neighbouring conductor whose connection changed. -/
def updatesOnShapeChange (p : Pos) (old new : RedstoneWire) : M Unit :=
  Direction.horizontals.forM fun d => do
    let relPos := p.step d
    if isConnected (side old d) != isConnected (side new d) &&
        (← Level.isRedstoneConductorAt relPos) then
      Level.updateNeighborsAtExceptFromFacing relPos .redstone_wire (some d.opposite)

/-- `useWithoutItem`: a click with an empty hand turns a cross into a dot and a dot into a
cross, when the surroundings allow it. The player may build. The new shape is written out
(`Strict.wire`) before it is compared with the old one. -/
def useWithoutItem (s : RedstoneWire) (p : Pos) : M Bool := do
  if isCross s || isDot s then
    let new := if isCross s then dotState s.power else crossState s.power
    let new ← connectionState new p
    Strict.wire new fun new => do
      if new ≠ s then
        discard <| Level.setBlock p (.redstoneWire new) 3
        updatesOnShapeChange p s new
        return true
      else return false
  else return false

/-- The behaviour of redstone dust (`RedStoneWireBlock`). -/
def behaviour (s : Blocks.RedstoneWire) : Behaviour :=
  { Behaviour.inert (.redstoneWire s) with
    signal := signal s
    ownSignal := fun _ _ => s.power
    directSignal := signal s
    canSurvive := canSurvive
    updateShape := fun p d q neighbor => updateShape s p d q neighbor
    updateIndirectNeighbourShapes := updateIndirectNeighbourShapes s
    onPlace := fun p old _ => onPlace s p old
    affectNeighborsAfterRemoval := affectNeighborsAfterRemoval s
    neighborChanged := fun p _ _ => neighborChanged s p
    useWithoutItem := fun p _ => useWithoutItem s p }

end Redstone.Component.Dust
