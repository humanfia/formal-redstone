module

public import RedstoneCore.Mechanics.Behaviour

/-!
# Changing blocks, and the updates that follow

The operations of `Level` through which blocks act on the world: `setBlock` with its update
flags, neighbour updates, shape updates, scheduling ticks and block events. They follow
`Level.setBlock`, `LevelChunk.setBlockState` and `CollectingNeighborUpdater`.

## The neighbour updater

Updates are not delivered recursively. The first update requested starts the updater, which
then runs until nothing is left; updates requested meanwhile are collected and run later, most
recent request first, as `CollectingNeighborUpdater` does. In the game this is a loop inside
the first call. Here the operations that request updates are first written against an abstract
action `kick`, "run the updater if it was idle" (namespace `Level.Core`); the loop `runUpdates`
is then defined using them with a `kick` that does nothing, which is right because the updater
is busy for as long as the loop runs; and finally the operations are given their real meaning
by taking `kick := runUpdates`.

## What is left out (each of these leaves the subset)

* More than `maxChainedNeighborUpdates` updates in one run of the updater, which the game
  silently drops.
* A write outside the region of the level (`Level.setBlockRaw?`).
* A drop while drops are forbidden (`Level.dropResources`, `DropMode`).
* Game events: no block of the subset listens to them, so they are not sent at all.
-/

@[expose] public section

namespace Redstone

/-! ### Update flags

The flags of `setBlock` (`Block.UPDATE_*`), as bit positions. -/

namespace UpdateFlag

/-- Send neighbour updates. -/
def neighbors : Nat := 0
/-- Do not send shape updates. -/
def knownShape : Nat := 4
/-- Do not drop items when a shape update destroys a block. -/
def suppressDrops : Nat := 5
/-- The block is being moved by a piston. -/
def moveByPiston : Nat := 6
/-- Redstone wire ignores the shape updates. -/
def skipShapeUpdateOnWire : Nat := 7
/-- Do not run the side effects of removing a block entity. -/
def skipBlockEntitySideEffects : Nat := 8
/-- Do not call `onPlace`. -/
def skipOnPlace : Nat := 9

/-- `UPDATE_ALL`: neighbour updates and shape updates. The default of `setBlock`. -/
def all : Nat := 3

end UpdateFlag

/-- `max-chained-neighbor-updates`: updates requested beyond this number in one run of the
updater are dropped by the game. Here that leaves the subset. -/
def maxChainedNeighborUpdates : Nat := 1000000

/-! ### Values written out, for the kernel

Each function here is `k` applied to its first argument (`Strict.nat_eq`, ..., `Block.strict_eq`),
so nothing changes in what the model computes. What changes is the *term* `k` gets when the
Lean kernel evaluates: the value written out in constructors, and not the expression that
computes it. A block put into the world as an expression over a level keeps that level alive
in the term, and comparing two such expressions can be very expensive for the kernel. See the
full model this one replaced for the measurements
(`git show b8c92ea5~1:formal/Redstone/Redstone/Mechanics/Update.lean`). -/

namespace Strict

universe u

variable {α : Sort u}

/-- `k n`, with `n` evaluated first. -/
def nat (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

@[simp]
theorem nat_eq (n : Nat) (k : Nat → α) : nat n k = k n := by cases n <;> rfl

/-- `k z`, with `z` evaluated first. -/
def int (z : Int) (k : Int → α) : α :=
  match z with
  | .ofNat n => nat n fun n => k (.ofNat n)
  | .negSucc n => nat n fun n => k (.negSucc n)

@[simp]
theorem int_eq (z : Int) (k : Int → α) : int z k = k z := by cases z <;> simp [int]

/-- `k b`, with `b` evaluated first. -/
def bool (b : Bool) (k : Bool → α) : α :=
  match b with
  | true => k true
  | false => k false

@[simp]
theorem bool_eq (b : Bool) (k : Bool → α) : bool b k = k b := by cases b <;> rfl

/-- `k p`, with the coordinates of `p` evaluated first. -/
def pos (p : Pos) (k : Pos → α) : α :=
  int p.x fun x => int p.y fun y => int p.z fun z => k ⟨x, y, z⟩

@[simp]
theorem pos_eq (p : Pos) (k : Pos → α) : pos p k = k p := by simp [pos]

/-- `k s`, with `s` evaluated first. -/
def side (s : RedstoneSide) (k : RedstoneSide → α) : α :=
  match s with
  | .up => k .up
  | .side => k .side
  | .none => k .none

@[simp]
theorem side_eq (s : RedstoneSide) (k : RedstoneSide → α) : side s k = k s := by cases s <;> rfl

/-- `k s`, with the properties of the dust `s` evaluated first. -/
def wire (s : Blocks.RedstoneWire) (k : Blocks.RedstoneWire → α) : α :=
  side s.east fun east => side s.north fun north => side s.south fun south =>
    side s.west fun west => nat s.power.val fun n =>
      if h : n < 16 then k ⟨east, north, ⟨n, h⟩, south, west⟩ else k s

@[simp]
theorem wire_eq (s : Blocks.RedstoneWire) (k : Blocks.RedstoneWire → α) : wire s k = k s := by
  obtain ⟨e, n, ⟨p, hp⟩, s, w⟩ := s
  simp [wire, hp]

end Strict

/-- `k b` (`strict_eq`), with `b` written out first when it is redstone dust, the one state of
the subset that the model computes from the level. -/
def Block.strict.{u} {α : Sort u} (b : Block) (k : Block → α) : α :=
  match b with
  | .redstoneWire s => Strict.wire s fun s => k (.redstoneWire s)
  | _ => k b

@[simp]
theorem Block.strict_eq.{u} {α : Sort u} (b : Block) (k : Block → α) : b.strict k = k b := by
  unfold Block.strict
  split <;> simp

/-- `k u` (`strict_eq`), with the position the update is for written out. -/
def NeighborUpdate.strict.{u} {α : Sort u} (update : NeighborUpdate) (k : NeighborUpdate → α) :
    α :=
  match update with
  | .shape dir neighborState pos neighborPos flags limit =>
    Strict.pos pos fun pos => k (.shape dir neighborState pos neighborPos flags limit)
  | .simple pos block => Strict.pos pos fun pos => k (.simple pos block)
  | .full state pos block movedByPiston =>
    Strict.pos pos fun pos => k (.full state pos block movedByPiston)
  | .multi source block skip idx => Strict.pos source fun source => k (.multi source block skip idx)

@[simp]
theorem NeighborUpdate.strict_eq.{u} {α : Sort u} (update : NeighborUpdate)
    (k : NeighborUpdate → α) : update.strict k = k update := by
  cases update <;> simp [NeighborUpdate.strict]

namespace Level

/-! ### Reading -/

/-- The block at `p`. -/
def getBlock (p : Pos) : M Block := return (← get).blockAt p

/-- `getBlockState(pos).isRedstoneConductor(level, pos)`. -/
def isRedstoneConductorAt (p : Pos) : M Bool := return (← get).isRedstoneConductor p

/-- The attributes of the block at `p` that decide what it supports; leaves the subset for a
moving block (`Level.supportAttrs?`). -/
def getSupportAttrs (p : Pos) : M Attrs := do
  let some a := (← get).supportAttrs? p | outOfSubset
  return a

/-- The closed behaviour of a block state. -/
def behaviour (b : Block) : M (BehaviourOf (StateT Level Option)) := return (← read).block b

/-- `canSurvive` of the block `state` at `p`; leaves the subset where the answer is not
modelled. -/
def canSurvive (state : Block) (p : Pos) : M Bool := do
  let some ok := (← behaviour state).canSurvive (← get) p | outOfSubset
  return ok

/-! ### Block entities -/

/-- The block entity at `p`, if there is one now (`LevelChunk.getBlockEntity(pos, CHECK)`). -/
def peekBlockEntity (p : Pos) : M (Option BlockEntity) := return (← get).blockEntities p

/-- Replaces the data of the block entity at `p`. -/
def setBlockEntity (p : Pos) (be : BlockEntity) : M Unit :=
  modify fun l => { l with blockEntities := l.blockEntities.insert p be }

/-- Stops ticking the block entity at `p`. -/
def removeBlockEntityTicker (p : Pos) : M Unit :=
  modify fun l => { l with
    blockEntityTickers := l.blockEntityTickers.erase p
    pendingBlockEntityTickers := l.pendingBlockEntityTickers.erase p }

/-- Starts ticking the block entity at `p`, unless it is ticked already. A ticker added while
block entities are being ticked starts on the next game tick. -/
def addBlockEntityTicker (p : Pos) : M Unit :=
  modify fun l =>
    if l.blockEntityTickers.contains p || l.pendingBlockEntityTickers.contains p then l
    else if l.tickingBlockEntities then
      { l with pendingBlockEntityTickers := l.pendingBlockEntityTickers ++ [p] }
    else { l with blockEntityTickers := l.blockEntityTickers ++ [p] }

/-- `Level.getBlockEntity(pos)`, which is `LevelChunk.getBlockEntity(pos, IMMEDIATE)`: the block
entity at `p`, created on the spot if the block at `p` has one and it is missing (which happens
while a block is being placed). -/
def getBlockEntity (p : Pos) : M (Option BlockEntity) := do
  if let some be ← peekBlockEntity p then return some be
  let state ← getBlock p
  if !state.hasBlockEntity then return none
  let b ← behaviour state
  let some be := b.newBlockEntity | return none
  setBlockEntity p be
  if b.ticksBlockEntity then addBlockEntityTicker p
  return some be

/-- Removes the block entity at `p`. -/
def removeBlockEntity (p : Pos) : M Unit := do
  modify fun l => { l with blockEntities := l.blockEntities.erase p }
  removeBlockEntityTicker p

/-- Records that a piston installed the moving block `be` at `p` (`PistonBaseBlock.moveBlocks`,
`level.setBlockEntity(MovingPistonBlock.newMovingBlockEntity(...))`). The piston component calls
this for every moving block it installs, its own head and base included; the specification of
doors reads these records (`Level.Observations`). -/
def notePistonLoad (p : Pos) (be : BlockEntities.Piston) : M Unit :=
  modify fun l => { l with pistonLoads := l.pistonLoads ++ [(p, be)] }

/-! ### Scheduled ticks and block events -/

/-- `scheduleTick(pos, block, delay, priority)`. Nothing is scheduled if a tick of the same
block at the same position is already waiting. The counter advances in any case. -/
def scheduleTick (p : Pos) (block : BlockId) (delay : Nat) (priority : TickPriority := .normal) :
    M Unit :=
  modify fun l =>
    let t : ScheduledTick := ⟨p, block, delay, priority, l.subTickCount⟩
    let l := { l with subTickCount := l.subTickCount + 1 }
    if l.hasScheduledTick p block then l else { l with ticks := l.ticks ++ [t] }

/-- `blockEvent(pos, block, a, b)`: queues a block event, unless the same one is queued. -/
def blockEvent (p : Pos) (block : BlockId) (a b : Int) : M Unit :=
  modify fun l =>
    let e : BlockEvent := ⟨p, block, a, b⟩
    if l.blockEvents.contains e then l else { l with blockEvents := l.blockEvents ++ [e] }

/-! ### Drops -/

/-- `Block.dropResources(state, level, pos, blockEntity)`: the block drops its loot. With
`DropMode.forbid` a drop leaves the subset; with `DropMode.ignore` nothing is tracked. Every
block of the subset but air drops something or might, so the model does not look at loot
tables: any drop of a block that is not air is a drop. -/
def dropResources (state : Block) (_p : Pos) : M Unit := do
  if (← get).drops = .forbid && !state.isAir then outOfSubset

/-! ### The neighbour updater -/

/-- The level with the three fields of the neighbour updater replaced by what `f` makes of
them (`mapUpdater_eq`). The level is taken apart and put together again so that the other
fields stay the terms they were, which matters for the kernel: the updater changes the level
several times for each update it delivers. -/
def mapUpdater (l : Level)
    (f : List NeighborUpdate → List NeighborUpdate → Nat →
      List NeighborUpdate × List NeighborUpdate × Nat) : Level :=
  match l with
  | ⟨world, region, background, blockEntities, blockEntityTickers, pendingBlockEntityTickers,
      tickingBlockEntities, handlingTick, tickedBlockEntities, ticks, ticksToRun, subTickCount,
      blockEvents, updateStack, updatesAdded, updateCount, recentTorchToggles, drops, observed,
      pistonLoads⟩ =>
    match f updateStack updatesAdded updateCount with
    | (stack, added, count) =>
      ⟨world, region, background, blockEntities, blockEntityTickers, pendingBlockEntityTickers,
        tickingBlockEntities, handlingTick, tickedBlockEntities, ticks, ticksToRun, subTickCount,
        blockEvents, stack, added, count, recentTorchToggles, drops, observed, pistonLoads⟩

theorem mapUpdater_eq (l : Level)
    (f : List NeighborUpdate → List NeighborUpdate → Nat →
      List NeighborUpdate × List NeighborUpdate × Nat) :
    l.mapUpdater f =
      { l with
        updateStack := (f l.updateStack l.updatesAdded l.updateCount).1
        updatesAdded := (f l.updateStack l.updatesAdded l.updateCount).2.1
        updateCount := (f l.updateStack l.updatesAdded l.updateCount).2.2 } := by
  cases l
  rfl

/-- Adds an update to the neighbour updater (the first half of `addAndRun`). Returns whether
the updater was idle, in which case the caller has to run it. Beyond
`maxChainedNeighborUpdates` the game drops the update; here that leaves the subset. -/
def enqueueUpdate (u : NeighborUpdate) : M Bool := do
  let l ← get
  if l.updateCount ≥ maxChainedNeighborUpdates then outOfSubset
  modifyGet fun l =>
    u.strict fun u => Strict.bool (l.updateCount == 0) fun idle =>
      (idle, l.mapUpdater fun stack added count =>
        if idle then (u :: stack, added, count + 1)
        else (stack, added ++ [u], count + 1))

namespace Core

variable (kick : M Unit)

/-- `addAndRun`. -/
def addAndRun (u : NeighborUpdate) : M Unit := do
  if ← enqueueUpdate u then kick

/-- `updateNeighborsAtExceptFromFacing(pos, block, skip)`: tells the six neighbours of `p`,
except the one in direction `skip`, that `block` changed. -/
def updateNeighborsAtExceptFromFacing (p : Pos) (block : BlockId) (skip : Option Direction) :
    M Unit :=
  addAndRun kick (.multi p block skip (if Direction.updateOrder.head? = skip then 1 else 0))

/-- `updateNeighborsAt(pos, block)`: tells the six neighbours of `p` that `block` changed. -/
def updateNeighborsAt (p : Pos) (block : BlockId) : M Unit :=
  updateNeighborsAtExceptFromFacing kick p block none

/-- `neighborChanged(pos, block, orientation)`: tells the block at `p` that `block` changed. -/
def neighborChanged (p : Pos) (block : BlockId) : M Unit := addAndRun kick (.simple p block)

/-- `neighborChanged(state, pos, block, orientation, movedByPiston)`: as `neighborChanged`, but
the update is delivered to the behaviour of `state`. -/
def neighborChangedFor (state : Block) (p : Pos) (block : BlockId) (movedByPiston : Bool) :
    M Unit :=
  addAndRun kick (.full state p block movedByPiston)

/-- `neighborShapeChanged(direction, pos, neighborPos, neighborState, flags, limit)`. -/
def neighborShapeChanged (dir : Direction) (p neighborPos : Pos) (neighborState : Block)
    (flags limit : Nat) : M Unit :=
  addAndRun kick (.shape dir neighborState p neighborPos flags limit)

/-- `BlockState.updateNeighbourShapes(level, pos, flags, limit)`: shape updates for the six
neighbours of the block `state` at `p`. -/
def updateNeighbourShapes (state : Block) (p : Pos) (flags limit : Nat) : M Unit :=
  Direction.shapeOrder.forM fun d =>
    neighborShapeChanged kick d.opposite (p.step d) p state flags limit

/-- `updateNeighbourForOutputSignal(pos, block)`: tells the comparators that read the block at
`p`, directly or through a conductor, that it changed. -/
def updateNeighbourForOutputSignal (p : Pos) (block : BlockId) : M Unit :=
  Direction.horizontals.forM fun d => do
    let q := p.step d
    let s ← getBlock q
    if s.is .comparator then neighborChangedFor kick s q block false
    else if ← isRedstoneConductorAt q then
      let q := q.step d
      let s ← getBlock q
      if s.is .comparator then neighborChangedFor kick s q block false

/-- `LevelChunk.setBlockState(pos, state, flags)`: puts `state` at `p`, takes care of the block
entity and runs `affectNeighborsAfterRemoval` and `onPlace`. Returns the old state, or `none`
if nothing was done or the block was replaced again meanwhile. Outside the region of the
level it leaves the subset. -/
def setBlockInChunk (p : Pos) (state : Block) (flags : Nat) : M (Option Block) := do
  let old ← getBlock p
  if old = state then return none
  let some l' := (← get).setBlockRaw? p state | outOfSubset
  set l'
  let blockChanged := old.id != state.id
  let moved := flags.testBit UpdateFlag.moveByPiston
  let oldB ← behaviour old
  let newB ← behaviour state
  if blockChanged && old.hasBlockEntity && !newB.keepsBlockEntity old then
    if !flags.testBit UpdateFlag.skipBlockEntitySideEffects && (← peekBlockEntity p).isSome then
      oldB.preRemoveSideEffects p
    removeBlockEntity p
  if blockChanged && (flags.testBit UpdateFlag.neighbors || moved) then
    oldB.affectNeighborsAfterRemoval p moved
  if !(← getBlock p).is state.id then return none
  if !flags.testBit UpdateFlag.skipOnPlace then newB.onPlace p old moved
  if state.hasBlockEntity && (← getBlock p).is state.id then
    -- `blockEntity.isValidBlockState(state)`: the block entity is of the type of the block's.
    if ((← peekBlockEntity p).any (·.validFor state.id)) then
      if newB.ticksBlockEntity then addBlockEntityTicker p else removeBlockEntityTicker p
    else
      removeBlockEntity p
      if let some be := newB.newBlockEntity then
        setBlockEntity p be
        if newB.ticksBlockEntity then addBlockEntityTicker p
  return some old

/-- `Level.setBlock(pos, state, flags, limit)`. Returns whether the block was changed. -/
def setBlock (p : Pos) (state : Block) (flags : Nat := UpdateFlag.all) (limit : Nat := 512) :
    M Bool :=
  Strict.pos p fun p => state.strict fun state => do
  let some old ← setBlockInChunk p state flags | return false
  if (← getBlock p) = state then
    if flags.testBit UpdateFlag.neighbors then
      updateNeighborsAt kick p old.id
      if state.hasAnalogOutputSignal then updateNeighbourForOutputSignal kick p state.id
    if !flags.testBit UpdateFlag.knownShape && limit > 0 then
      -- `flags & ~(UPDATE_NEIGHBORS | UPDATE_SUPPRESS_DROPS)`
      let flags := flags &&& 0x3de
      (← behaviour old).updateIndirectNeighbourShapes p flags (limit - 1)
      updateNeighbourShapes kick state p flags (limit - 1)
      (← behaviour state).updateIndirectNeighbourShapes p flags (limit - 1)
  return true

/-- `Level.destroyBlock(pos, drop, breaker, limit)`: breaks the block at `p`, which drops what
it holds if `drop` (`dropResources`). Returns whether a block was broken. No block of the
subset holds a fluid, so what is left is air. -/
def destroyBlock (p : Pos) (drop : Bool) (limit : Nat := 512) : M Bool := do
  let state ← getBlock p
  if state.isAir then return false
  if drop then dropResources state p
  setBlock kick p .AIR UpdateFlag.all limit

/-- `Level.removeBlock(pos, movedByPiston)`. -/
def removeBlock (p : Pos) (movedByPiston : Bool) : M Bool :=
  setBlock kick p .AIR (if movedByPiston then 67 else 3)

/-- `Block.updateOrDestroy(state, newState, level, pos, flags, limit)`. -/
def updateOrDestroy (state newState : Block) (p : Pos) (flags limit : Nat) : M Unit := do
  if newState ≠ state then
    if newState.isAir then
      discard <| destroyBlock kick p (!flags.testBit UpdateFlag.suppressDrops) limit
    else
      -- `flags & ~UPDATE_SUPPRESS_DROPS`
      discard <| setBlock kick p newState (flags &&& 0x3df) limit

/-- `NeighborUpdater.executeShapeUpdate`: delivers a shape update. -/
def executeShapeUpdate (dir : Direction) (p neighborPos : Pos) (neighborState : Block)
    (flags limit : Nat) : M Unit := do
  let cur ← getBlock p
  if flags.testBit UpdateFlag.skipShapeUpdateOnWire && cur.is .redstone_wire then return
  let new ← (← behaviour cur).updateShape p dir neighborPos neighborState
  new.strict fun new => updateOrDestroy kick cur new p flags limit

/-- `NeighborUpdates.runNext`: runs the next step of an update. Returns the update with which
to continue, or `none` when it is finished. -/
def runNext : NeighborUpdate → M (Option NeighborUpdate)
  | .shape dir neighborState p neighborPos flags limit => do
    executeShapeUpdate kick dir p neighborPos neighborState flags limit
    return none
  | .simple p block => do
    (← behaviour (← getBlock p)).neighborChanged p block false
    return none
  | .full state p block moved => do
    (← behaviour state).neighborChanged p block moved
    return none
  | .multi source block skip idx => do
    let some d := Direction.updateOrder[idx]? | return none
    Strict.pos (source.step d) fun q => do
    (← behaviour (← getBlock q)).neighborChanged q block false
    let idx := idx + 1
    let idx := if skip.isSome && Direction.updateOrder[idx]? = skip then idx + 1 else idx
    Strict.nat idx fun idx =>
      if idx < Direction.updateOrder.length then pure (some (.multi source block skip idx))
      else pure none

end Core

/-! ### The updater's loop -/

/-- The loop of `CollectingNeighborUpdater.runUpdates`, bounded by `fuel` steps. Each step
moves the updates added meanwhile to the top of the stack, first added on top, and runs the
next step of the update that is then on top. -/
def runUpdatesLoop : Nat → M Unit
  | 0 => outOfSubset
  | fuel + 1 => do
    let l ← get
    match l.updatesAdded ++ l.updateStack with
    | [] => set (l.mapUpdater fun _ _ _ => ([], [], 0))
    | u :: rest =>
      set (l.mapUpdater fun _ _ count => (u :: rest, [], count))
      let next ← Core.runNext outOfSubset u
      modify fun l => l.mapUpdater fun _ added count => (next.toList ++ rest, added, count)
      runUpdatesLoop fuel

/-- Runs the neighbour updater until nothing is left. Every update takes at most six steps and
at most `maxChainedNeighborUpdates` updates are accepted, so the bound is never reached. -/
def runUpdates : M Unit := runUpdatesLoop (6 * maxChainedNeighborUpdates + 1)

/-! ### The operations, with the updater in place -/

@[inherit_doc Core.updateNeighborsAt]
def updateNeighborsAt (p : Pos) (block : BlockId) : M Unit :=
  Core.updateNeighborsAt runUpdates p block

@[inherit_doc Core.updateNeighborsAtExceptFromFacing]
def updateNeighborsAtExceptFromFacing (p : Pos) (block : BlockId) (skip : Option Direction) :
    M Unit :=
  Core.updateNeighborsAtExceptFromFacing runUpdates p block skip

@[inherit_doc Core.neighborChanged]
def neighborChanged (p : Pos) (block : BlockId) : M Unit := Core.neighborChanged runUpdates p block

@[inherit_doc Core.neighborChangedFor]
def neighborChangedFor (state : Block) (p : Pos) (block : BlockId) (movedByPiston : Bool) :
    M Unit :=
  Core.neighborChangedFor runUpdates state p block movedByPiston

@[inherit_doc Core.updateNeighbourShapes]
def updateNeighbourShapes (state : Block) (p : Pos) (flags : Nat) (limit : Nat := 512) : M Unit :=
  Core.updateNeighbourShapes runUpdates state p flags limit

@[inherit_doc Core.updateNeighbourForOutputSignal]
def updateNeighbourForOutputSignal (p : Pos) (block : BlockId) : M Unit :=
  Core.updateNeighbourForOutputSignal runUpdates p block

@[inherit_doc Core.setBlock]
def setBlock (p : Pos) (state : Block) (flags : Nat := UpdateFlag.all) (limit : Nat := 512) : M Bool :=
  Core.setBlock runUpdates p state flags limit

@[inherit_doc Core.destroyBlock]
def destroyBlock (p : Pos) (drop : Bool) (limit : Nat := 512) : M Bool :=
  Core.destroyBlock runUpdates p drop limit

@[inherit_doc Core.removeBlock]
def removeBlock (p : Pos) (movedByPiston : Bool) : M Bool :=
  Core.removeBlock runUpdates p movedByPiston

@[inherit_doc Core.updateOrDestroy]
def updateOrDestroy (state newState : Block) (p : Pos) (flags : Nat) (limit : Nat := 512) : M Unit :=
  Core.updateOrDestroy runUpdates state newState p flags limit

/-! ### Players -/

/-- A player uses the block at `p` with an empty hand on the given face
(`BlockState.useWithoutItem`). Returns whether the block reacted. -/
def useWithoutItem (p : Pos) (face : Direction) : M Bool := do
  (← behaviour (← getBlock p)).useWithoutItem p face

end Level

end Redstone
