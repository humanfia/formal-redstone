module

public import Redstone.Basic.Box
public import Redstone.Basic.Iterate
public import Redstone.Block.Entity
public import Redstone.World.Basic

/-!
# Levels

The state of a world of the subset between two moments of the game (`ServerLevel`): the blocks,
the block entities, the scheduled ticks, the pending block events, and the working state of the
neighbour updater.

## Partiality

The model is partial. Every reaction runs in a monad that can fail (`Redstone.M`, over
`Option`), and failing means *out of the subset*: the game would do something here that the
model does not reproduce exactly, so the model says nothing (`formal/Redstone/DESIGN.md`, §1).
When the model answers, its answer is the game's. A level therefore carries no flag for
"something went wrong": a step that leaves the subset has no result at all.

## Time

The level has no clock. A scheduled tick stores how many game ticks remain until it is due
(`ScheduledTick.due`), a recent toggle of a redstone torch how long ago it happened, and the
counter that orders scheduled ticks is renumbered at the end of every game tick. So two levels
that differ only by when they are observed are the same term, and a circuit at rest is a fixed
point of the game tick.

## The region

Blocks are read and written inside a set of positions, `region` (a decidable predicate). Outside
it the level reads `background`, which no reaction can change: a write outside the region
leaves the subset. The region of a test is the whole build space of the overworld
(`inBuildRegion`). For the filled-cavity experiment of a door the cells of the filled exterior
leave the region and become background, so that the door cannot change them; the cavity and
the input device stay in it.

Only the overworld is modelled, with every chunk loaded and ticking.
-/

@[expose] public section

namespace Redstone

/-- `Level.getMinY()` of the overworld. -/
def minY : Int := -64

/-- `Level.getMaxY()` of the overworld. -/
def maxY : Int := 319

/-- `WorldBorder.isWithinBounds(pos)` for the default world border: the block lies within
29999984 blocks of the origin along x and z. -/
def insideWorldBorder (p : Pos) : Bool :=
  decide (-29999984 ≤ p.x ∧ p.x < 29999984 ∧ -29999984 ≤ p.z ∧ p.z < 29999984)

/-- The blocks of the overworld that can hold a block: inside the world border and the build
height. -/
def buildRegion : Box := ⟨⟨-29999984, minY, -29999984⟩, ⟨29999983, maxY, 29999983⟩⟩

/-- Membership in `buildRegion`, as a predicate. -/
def inBuildRegion (p : Pos) : Bool := decide (buildRegion.Contains p)

/-- The priority of a scheduled tick (`TickPriority`). Higher priorities run first. -/
inductive TickPriority
  | extremelyHigh
  | veryHigh
  | high
  | normal
  | low
  | veryLow
  | extremelyLow
  deriving DecidableEq, Repr

namespace TickPriority

/-- The value of the priority, from `-3` (runs first) to `3` (runs last). -/
def value : TickPriority → Int
  | extremelyHigh => -3
  | veryHigh => -2
  | high => -1
  | normal => 0
  | low => 1
  | veryLow => 2
  | extremelyLow => 3

/-- `TickPriority.byValue`. -/
def ofValue (v : Int) : TickPriority :=
  if v ≤ -3 then extremelyHigh else if v = -2 then veryHigh else if v = -1 then high
  else if v = 0 then normal else if v = 1 then low else if v = 2 then veryLow else extremelyLow

end TickPriority

/-- A scheduled block tick (`ScheduledTick<Block>`). -/
structure ScheduledTick where
  pos : Pos
  /-- `type`: the block that asked for the tick. The tick does nothing if another block is
  there when it runs. -/
  block : BlockId
  /-- The game time at which the tick is due, minus the current game time: how many game ticks
  have to start before it is due. A tick is due in the game tick in which this is at most 0 once
  the clock has advanced. A tick scheduled with delay 0 is due in the next game tick and then
  has `due = -1`: it is overdue by one tick, as in the game. -/
  due : Int
  priority : TickPriority
  /-- A counter that orders ticks of equal due time and priority by when they were scheduled.
  It is renumbered at the end of every game tick, keeping the order (`Level.renumberTicks`). -/
  order : Nat
  deriving DecidableEq, Repr

namespace ScheduledTick

/-- `INTRA_TICK_DRAIN_ORDER`: by priority, then by scheduling order. -/
def intraLE (a b : ScheduledTick) : Bool :=
  a.priority.value < b.priority.value || (a.priority.value == b.priority.value && a.order ≤ b.order)

/-- `DRAIN_ORDER`: by due time, then by priority, then by scheduling order. -/
def drainLE (a b : ScheduledTick) : Bool :=
  a.due < b.due || (a.due == b.due && a.intraLE b)

/-- The chunk a tick belongs to. Ticks are queued per chunk. -/
def chunk (t : ScheduledTick) : Int × Int := (t.pos.x / 16, t.pos.z / 16)

/-- Inserts a tick into a queue sorted by `drainLE`. -/
def insertSorted (t : ScheduledTick) : List ScheduledTick → List ScheduledTick
  | [] => [t]
  | u :: us => if t.drainLE u then t :: u :: us else u :: insertSorted t us

/-- The ticks in `DRAIN_ORDER`: the order in which a trace lists the scheduled ticks. -/
def sortTicks (ts : List ScheduledTick) : List ScheduledTick :=
  ts.foldl (fun acc t => insertSorted t acc) []

/-- Adds a tick to the queue of its chunk, creating the queue if needed. -/
def addToQueues (t : ScheduledTick) :
    List ((Int × Int) × List ScheduledTick) → List ((Int × Int) × List ScheduledTick)
  | [] => [(t.chunk, [t])]
  | (c, q) :: qs => if c = t.chunk then (c, insertSorted t q) :: qs else (c, q) :: addToQueues t qs

/-- The queue whose first tick comes first in `intraLE`, and the other queues. Empty queues are
dropped. -/
def pickQueue : List (List ScheduledTick) → Option (List ScheduledTick × List (List ScheduledTick))
  | [] => none
  | [] :: qs => pickQueue qs
  | (t :: ts) :: qs =>
    match pickQueue qs with
    | none => some (t :: ts, [])
    | some ([], rest) => some (t :: ts, rest)
    | some (u :: us, rest) =>
      if t.intraLE u then some (t :: ts, (u :: us) :: rest) else some (u :: us, (t :: ts) :: rest)

/-- Splits a queue into its longest prefix of ticks that come no later than `bound`. -/
def takeUpTo (bound : Option ScheduledTick) :
    List ScheduledTick → List ScheduledTick × List ScheduledTick
  | [] => ([], [])
  | t :: ts =>
    if bound.all t.intraLE then
      let (a, b) := takeUpTo bound ts
      (t :: a, b)
    else ([], t :: ts)

/-- Merges the per-chunk queues of due ticks as `LevelTicks.drainContainers` does: take the
queue whose head comes first, drain it for as long as its head does not come after the head of
the next best queue, and repeat. -/
def mergeQueues : Nat → List (List ScheduledTick) → List ScheduledTick
  | 0, _ => []
  | fuel + 1, qs =>
    match pickQueue qs with
    | none => []
    | some ([], _) => []
    | some (t :: ts, rest) =>
      let bound := (pickQueue rest).bind fun (q, _) => q.head?
      let (taken, left) := takeUpTo bound ts
      t :: taken ++ mergeQueues fuel (left :: rest)

/-- The ticks among `ticks` that are due, in the order in which the game runs them. When every
due tick is due exactly now this is the order of `intraLE`; ticks that are overdue are favoured
only within their own chunk. -/
def dueInOrder (ticks : List ScheduledTick) : List ScheduledTick :=
  let due := ticks.filter (·.due ≤ 0)
  let queues := due.foldl (fun qs t => addToQueues t qs) []
  mergeQueues due.length (queues.map (·.2))

end ScheduledTick

/-- A pending block event (`BlockEventData`), such as a piston's order to extend. -/
structure BlockEvent where
  pos : Pos
  block : BlockId
  a : Int
  b : Int
  deriving DecidableEq, Repr

/-- An entry of the neighbour updater's stack (`CollectingNeighborUpdater.NeighborUpdates`). -/
inductive NeighborUpdate
  /-- The block at `pos` is told that its neighbour in direction `dir`, at `neighborPos`, now
  has the state `neighborState`. -/
  | shape (dir : Direction) (neighborState : Block) (pos neighborPos : Pos) (flags limit : Nat)
  /-- The block at `pos` is told that a neighbour changed; `block` is the block that changed. -/
  | simple (pos : Pos) (block : BlockId)
  /-- As `simple`, but delivered to `state` whatever is at `pos` by then. -/
  | full (state : Block) (pos : Pos) (block : BlockId) (movedByPiston : Bool)
  /-- The neighbours of `source` are told, one after the other, that `block` changed. `idx` is
  the position in `Direction.updateOrder` of the next one. -/
  | multi (source : Pos) (block : BlockId) (skip : Option Direction) (idx : Nat)
  deriving DecidableEq, Repr

/-- What happens to the drops of a broken block.

* `ignore`: nothing is tracked. This is exact when nothing drops (the game rule `block_drops`
  off, as in the recorded tests), and it is the reading of a survival construction, in which a
  dropped item is collected or despawns and no block of the subset reacts to it
  (`formal/Redstone/TRUST.md`).
* `forbid`: a drop leaves the subset. This is the reading of a door at work in survival: an item
  in the hallway would be an entity the model does not have. -/
inductive DropMode
  | ignore
  | forbid
  deriving DecidableEq, Repr

/-- The state of a world of the subset. -/
structure Level where
  /-- The blocks inside `region`. -/
  world : World
  /-- The positions at which blocks are read from `world` and written. -/
  region : Pos → Bool := inBuildRegion
  /-- The blocks outside `region`. No reaction changes them. -/
  background : Pos → Block := fun _ => .AIR
  /-- The block entity at each position. -/
  blockEntities : PosMap BlockEntity := .empty
  /-- The positions of the block entities that are ticked, in ticking order. -/
  blockEntityTickers : List Pos := []
  /-- Tickers added while block entities are being ticked; they join the list on the next tick. -/
  pendingBlockEntityTickers : List Pos := []
  /-- Block entities are being ticked right now. -/
  tickingBlockEntities : Bool := false
  /-- `ServerLevel.isHandlingTick()`: scheduled ticks and block events are running. -/
  handlingTick : Bool := false
  /-- The positions of the block entities ticked in the current game tick, or in the last one
  when no game tick is running; emptied when `handlingTick` ends. When `handlingTick` is false,
  a moving block was last ticked at the current game time exactly when its position is in this
  list (`PistonMovingBlockEntity.lastTicked`). -/
  tickedBlockEntities : List Pos := []
  /-- The scheduled ticks that are waiting, in the order in which they were scheduled. No two
  have the same position and block. -/
  ticks : List ScheduledTick := []
  /-- The scheduled ticks collected for the current game tick that have not run yet. -/
  ticksToRun : List ScheduledTick := []
  /-- The counter from which `ScheduledTick.order` is drawn. -/
  subTickCount : Nat := 0
  /-- The pending block events, in order, without repetition. -/
  blockEvents : List BlockEvent := []
  /-- The neighbour updater's stack; the head is the top. -/
  updateStack : List NeighborUpdate := []
  /-- The updates added while the top of the stack was running. -/
  updatesAdded : List NeighborUpdate := []
  /-- The number of updates added since the updater started running; zero when it is idle. -/
  updateCount : Nat := 0
  /-- `RedstoneTorchBlock.RECENT_TOGGLES`: the positions at which a redstone torch was switched
  off recently, oldest first, each with how many game ticks ago (`age`). Entries older than 60
  game ticks, which the game ignores, are dropped at the start of every game tick. -/
  recentTorchToggles : List (Pos × Nat) := []
  /-- What happens to drops. -/
  drops : DropMode := .ignore
  /-- The blocks after every block event run since the observations were last taken
  (`Level.takeObservations`): the intermediate states of a game tick. -/
  observed : List World := []
  /-- The moving blocks a piston installed since the observations were last taken, at their
  positions, in order (`Level.notePistonLoad`). -/
  pistonLoads : List (Pos × BlockEntities.Piston) := []

namespace Level

/-- A level with the given blocks and nothing pending, in the whole build space with air
around it. -/
def ofWorld (w : World) : Level := { world := w }

/-- The level with no blocks. -/
def empty : Level := ofWorld .empty

instance : Inhabited Level := ⟨empty⟩

/-- The block at `p` (`getBlockState`). -/
def blockAt (l : Level) (p : Pos) : Block :=
  if l.region p then l.world.blockAt p else l.background p

/-- `BlockState.isRedstoneConductor(level, pos)`. No block of the subset depends on the level
for this. -/
def isRedstoneConductor (l : Level) (p : Pos) : Bool := (l.blockAt p).isConductor

/-- The attributes that decide what the block at `p` can support (`isFaceSturdy`, which reads
`getBlockSupportShape(level, pos)`). For a `moving_piston` with its block entity these depend on
the block entity and the progress, which the subset does not model: there is no answer. -/
def supportAttrs? (l : Level) (p : Pos) : Option Attrs :=
  match l.blockAt p, l.blockEntities p with
  | .movingPiston _, some _ => none
  | b, _ => some b.attrs

/-- Replaces the block at `p` and nothing else: no reactions, no updates. Outside the region
there is no result. -/
def setBlockRaw? (l : Level) (p : Pos) (b : Block) : Option Level :=
  if l.region p then some { l with world := l.world.set p b } else none

/-- `hasScheduledTick`: a tick of `block` at `p` is waiting. Ticks collected for the current
game tick do not count. -/
def hasScheduledTick (l : Level) (p : Pos) (block : BlockId) : Bool :=
  l.ticks.any fun t => t.pos == p && t.block == block

/-- `willTickThisTick`: a tick of `block` at `p` was collected for the current game tick and has
not run yet. -/
def willTickThisTick (l : Level) (p : Pos) (block : BlockId) : Bool :=
  l.ticksToRun.any fun t => t.pos == p && t.block == block

/-- Renumbers the scheduling order of the waiting ticks as `0, 1, ...`, keeping their order:
only the order between ticks matters. -/
def renumberTicks (l : Level) : Level :=
  let sorted := (l.ticks.zipIdx.map fun (t, i) => (t.order, i)).mergeSort (fun a b => a.1 ≤ b.1)
  let rank (i : Nat) : Nat := (sorted.findIdx? (·.2 == i)).getD 0
  { l with
    ticks := l.ticks.zipIdx.map fun (t, i) => { t with order := rank i }
    subTickCount := l.ticks.length }

/-- What happened inside the game ticks since the observations were last taken. -/
structure Observations where
  /-- The blocks after each block event. -/
  observed : List World
  /-- The moving blocks a piston installed. -/
  pistonLoads : List (Pos × BlockEntities.Piston)

/-- Takes the observations, and leaves the level without them. -/
def takeObservations (l : Level) : Level × Observations :=
  ({ l with observed := [], pistonLoads := [] }, ⟨l.observed, l.pistonLoads⟩)

end Level

end Redstone
