module

public import RedstoneCore.Mechanics.Power

/-!
# Game ticks

One game tick of the level (`ServerLevel.tick`), restricted to the phases that do something in
the subset, in the game's order:

1. the clock advances: every scheduled tick comes one game tick closer to being due, and every
   recent toggle of a redstone torch one game tick older;
2. the scheduled block ticks that are due run;
3. the block events run, including those queued while running them; the blocks after each of
   them are recorded (`Level.observed`);
4. the block entities are ticked (the moving blocks of pistons).

The phases the subset leaves out do nothing to it: there are no fluids, no block of the palette
is randomly ticking (`RedstoneCore.Block.Attrs`), there are no entities, and the weather, the time of
day and light are read by no block of the palette.

At the end the scheduling order of the waiting ticks is renumbered (`Level.renumberTicks`), so
that a circuit at rest is a fixed point of the game tick.

## What is left out (each of these leaves the subset)

* More than `maxScheduledTicksPerTick` scheduled ticks due in one game tick: the game would
  leave the others for a later tick.
* More than `maxBlockEvents` block events in one game tick: the game has no bound.

Actions of players reach the server between two ticks, so a tick is the unit of time at which
the world can be observed.
-/

@[expose] public section

namespace Redstone

namespace Level

/-- `ServerLevel.tickBlock`: runs a scheduled tick, unless the block is no longer there. -/
def tickBlock (t : ScheduledTick) : M Unit := do
  let state ← getBlock t.pos
  if state.is t.block then (← behaviour state).tick t.pos

/-- `ServerLevel.MAX_SCHEDULED_TICKS_PER_TICK`. -/
def maxScheduledTicksPerTick : Nat := 65536

/-- The clock advances by one game tick: scheduled ticks come closer, torch toggles get older,
and toggles older than 60 game ticks, which the game ignores, are forgotten. -/
def advanceClock (l : Level) : Level :=
  { l with
    ticks := l.ticks.map fun t => { t with due := t.due - 1 }
    recentTorchToggles :=
      (l.recentTorchToggles.map fun (p, age) => (p, age + 1)).filter (·.2 ≤ 60) }

/-- `LevelTicks.tick`: collects the scheduled ticks that are due and runs them in order. Ticks
scheduled meanwhile wait for a later game tick, even with delay zero. -/
def runScheduledTicks : M Unit := do
  let l ← get
  let due := ScheduledTick.dueInOrder l.ticks
  if due.length > maxScheduledTicksPerTick then outOfSubset
  set { l with ticks := l.ticks.filter (!due.contains ·), ticksToRun := due }
  due.forM fun t => do
    modify fun l => { l with ticksToRun := l.ticksToRun.tail }
    tickBlock t
  modify fun l => { l with ticksToRun := [] }

/-- `ServerLevel.runBlockEvents`, bounded by `fuel` events: runs the block events in order
until none is left, and records the blocks after each. -/
def runBlockEventsLoop : Nat → M Unit
  | 0 => do
    if !(← get).blockEvents.isEmpty then outOfSubset
  | fuel + 1 => do
    let l ← get
    match l.blockEvents with
    | [] => pure ()
    | e :: rest =>
      set { l with blockEvents := rest }
      let state ← getBlock e.pos
      if state.is e.block then discard <| (← behaviour state).triggerEvent e.pos e.a e.b
      modify fun l => { l with observed := l.observed ++ [l.world] }
      runBlockEventsLoop fuel

/-- The bound on the number of block events run in one game tick. The game has none. -/
def maxBlockEvents : Nat := 1000000

/-- Runs the block events. -/
def runBlockEvents : M Unit := runBlockEventsLoop maxBlockEvents

/-- `Level.tickBlockEntities`: ticks the block entities in the order in which their tickers
were added. -/
def tickBlockEntities : M Unit := do
  modify fun l => { l with
    tickingBlockEntities := true
    blockEntityTickers := l.blockEntityTickers ++ l.pendingBlockEntityTickers
    pendingBlockEntityTickers := [] }
  let tickers := (← get).blockEntityTickers
  tickers.forM fun p => do
    let l ← get
    -- `BoundTickingBlockEntity.tick`: the ticker runs only while the block there is of the
    -- block entity's type (`BlockEntityType.isValid`); only then does a moving block record
    -- the time of its tick (`lastTicked`).
    if l.blockEntityTickers.contains p then
      if let some be := l.blockEntities p then
        let state := l.blockAt p
        if be.validFor state.id then
          modify fun l => { l with tickedBlockEntities := p :: l.tickedBlockEntities }
          (← behaviour state).blockEntityTick p
  modify fun l => { l with tickingBlockEntities := false }

/-- One game tick. -/
def tick : M Unit := do
  modify fun l => { advanceClock l with handlingTick := true }
  runScheduledTicks
  runBlockEvents
  modify fun l => { l with handlingTick := false, tickedBlockEntities := [] }
  tickBlockEntities
  modify renumberTicks

end Level

/-- How deep reactions may nest before the model gives up and leaves the subset. -/
def maxDepth : Nat := 512

namespace Rules

/-- Runs an action on a level under the rules `r`; `none` when it leaves the subset. -/
def run {α : Type} (r : Rules) (x : M α) (l : Level) : Option (α × Level) :=
  (x.run (r.env maxDepth)).run l

/-- The level after one game tick, if it stays in the subset. -/
def step (r : Rules) (l : Level) : Option Level := (r.run Level.tick l).map (·.2)

/-- The level after `n` game ticks, if it stays in the subset. -/
def steps (r : Rules) : Nat → Level → Option Level
  | 0, l => some l
  | n + 1, l => (r.step l).bind (r.steps n)

end Rules

end Redstone
