import Runner.Trace

/-!
# Running a scenario and comparing it with its trace

The model starts from frame 0 of the trace. Before each game tick the scenario's actions for
that tick are applied; after it the model is compared with the frame: every block and block
entity in the box, the order in which block entities tick, the scheduled ticks, the block
events, the scheduled fluid ticks (`compareFluidTicks`) and the entities. The first game tick at
which they differ ends the run, with the differences of that tick (`Divergence`).

This program is a test tool and not part of the formalization.
-/

open Lean (Json)
open Redstone

namespace Runner

def boxPositions (s : Scenario) : List Pos := Id.run do
  let mut out := []
  for x in [0:(s.hi.x - s.lo.x + 1).toNat] do
    for y in [0:(s.hi.y - s.lo.y + 1).toNat] do
      for z in [0:(s.hi.z - s.lo.z + 1).toNat] do
        out := ⟨s.lo.x + x, s.lo.y + y, s.lo.z + z⟩ :: out
  return out.reverse

/-- What the server's world looks like, accumulated from the frames. -/
structure Expected where
  blocks : Std.HashMap Key Block := {}
  blockEntities : Std.HashMap Key BlockEntity := {}

def Expected.apply (e : Expected) (f : Frame) : Expected :=
  { blocks := f.blocks.foldl (fun m (p, b) => m.insert (Pos.key p) b) e.blocks
    blockEntities := f.blockEntities.foldl
      (fun m (p, be) => match be with
        | some be => m.insert (Pos.key p) be
        | none => m.erase (Pos.key p)) e.blockEntities }

/-! The runner keeps the whole level of the model from tick to tick, the blocks outside the box
included: the trace shows nothing outside the box, so the blocks out there are the model's own,
and water that falls out of the box, say, is still there when the block it left ticks again, as
on the server. (The maps of a level are canonical, so there is nothing to rebuild.) -/

/-- Whether the scheduled fluid ticks of the model are compared with the trace. A trace lists
the ticks inside the box of the scenario, so those of the model outside it are not compared
(nor is anything else out there: the runner keeps the model's own blocks outside the box, but
the trace cannot show them, so a scenario should keep its fluids inside). -/
def compareFluidTicks : Bool := true

/-! ### The numbers of the entities

A trace numbers the entities that were in the world after the setup, after an action or at a
frame, in the order of their creation (`conformance/data/FORMAT.md`): an entity that is created
and removed within one tick never gets a number. The model numbers every entity it creates
(`Level.nextEntityIndex`), as the game gives every entity an id, because the id decides what an
entity does (the seed of its generator, the phase of some of its checks). So the two numberings
drift apart when an entity lives for less than a tick, and the runner keeps the translation. -/

/-- The translation between the numbers of a trace and those of the model. -/
structure Numbering where
  /-- Each number of the trace with the index of the entity in the model, last first. -/
  pairs : List (Nat × Nat) := []
  /-- The next number of the trace. -/
  next : Nat := 0

namespace Numbering

/-- The index in the model of the entity with the given number in the trace. -/
def modelIndex (n : Numbering) (traceIndex : Nat) : Option Nat :=
  (n.pairs.find? (·.1 == traceIndex)).map (·.2)

/-- The entities of the level that have no number yet get the next ones, in the order of their
creation: what the recorder does after the setup, after an action and at a frame. -/
def see (n : Numbering) (l : Level) : Numbering :=
  ((l.entities.map (·.index)).mergeSort (· ≤ ·)).foldl (init := n) fun n i =>
    if n.pairs.any (·.2 == i) then n else ⟨(n.next, i) :: n.pairs, n.next + 1⟩

end Numbering

/-- The place among the entities of the setup of each entity of frame 0: the entities of the
setup are created in order, and one that discards itself as it is loaded (an item of air) was
created all the same. `none` when the frame does not go with the setup that way (a mob that
brings its passengers, say): then the entities are taken to have been created one after the
other. -/
def alignSetup (setup : List (String × Bool)) (found : List Entity) : Option (List Nat) :=
  let kept := setup.zipIdx.filter fun ((_, discarded), _) => !discarded
  if kept.length == found.length &&
      (kept.zip found).all (fun (((type, _), _), e) => type == e.data.typeName) then
    some (kept.map (·.2))
  else none

def initialLevel (s : Scenario) (f : Frame) : Level :=
  let e := ({} : Expected).apply f
  -- the entities of frame 0 with the indices of their creation
  let (entities, created) :=
    match alignSetup s.setup f.entities with
    | some places =>
      ((f.entities.zip places).map fun ((ent : Entity), i) => { ent with index := i },
        s.setup.length)
    | none => (f.entities, 0)
  let l : Level := { Level.empty with
    world := World.ofList (e.blocks.toList.map fun (k, b) => (posOfKey k, b))
    blockEntities := PosMap.ofList (e.blockEntities.toList.map fun (k, be) => (posOfKey k, be))
    blockEntityTickers := f.tickers
    ticks := f.scheduled.zipIdx.map fun ((p, b, delay, prio), i) =>
      ⟨p, b, (f.gameTime + delay).toNat, .ofValue prio, i⟩
    fluidTicks := f.fluidTicks.zipIdx.map fun ((p, fluid, delay, prio), i) =>
      ⟨p, fluid, (f.gameTime + delay).toNat, .ofValue prio, f.scheduled.length + i⟩
    subTickCount := f.scheduled.length + f.fluidTicks.length
    blockEvents := f.blockEvents
    entities := entities
    nextEntityIndex := entities.foldl (fun n e => max n (e.index + 1)) created
    gameTime := f.gameTime
    dayTime := s.dayTime
    advanceTime := s.advanceTime
    weather := s.weather
    randomTickSpeed := s.randomTickSpeed
    blockDrops := s.blockDrops
    fireSpreadRadiusAroundPlayer := s.fireSpreadRadiusAroundPlayer
    randomTickBox := some (s.lo, s.hi) }
  { l with lightWorld := l.world }

def applyAction (a : Action) : M Unit := a.apply

/-- One difference between the model and the server after a game tick. `field` names what
differs: `gameTime`, `block`, `blockEntity`, `blockEntityTickers`, `scheduled`, `fluidTicks`,
`blockEvents`, `entityCount` or `entity`. `pos` is the position of a block or block entity,
`entity` the number of an entity in the trace. `expected` is what the server shows, `got` what
the model has. -/
structure Divergence where
  field : String
  pos : Option Pos := none
  entity : Option Nat := none
  expected : String
  got : String

/-- The divergence as one line of text. -/
def Divergence.describe (d : Divergence) : String :=
  let at_ := match d.pos, d.entity with
    | some p, _ => s!" at {showPos p}"
    | none, some i => s!" {i}"
    | none, none => ""
  s!"{d.field}{at_}: expected {d.expected}, got {d.got}"

/-- The divergence as JSON: `{"field", "pos", "entity", "expected", "got"}`, with `null` for a
position or entity that does not apply. -/
def Divergence.toJson (d : Divergence) : Json :=
  Json.mkObj [
    ("field", Lean.toJson d.field),
    ("pos", match d.pos with
      | some p => Json.arr #[Lean.toJson p.x, Lean.toJson p.y, Lean.toJson p.z]
      | none => Json.null),
    ("entity", match d.entity with
      | some i => Lean.toJson i
      | none => Json.null),
    ("expected", Lean.toJson d.expected),
    ("got", Lean.toJson d.got)]

/-- The differences between the model and the server after a tick. `numbering` translates the
numbers of the entities. Whether the model reached one of its bounds (`Level.overflow`) is not
among them: `runScenario` reports it on its own. -/
def compare (s : Scenario) (l : Level) (e : Expected) (f : Frame) (numbering : Numbering) :
    List Divergence := Id.run do
  let mut out : List Divergence := []
  if l.gameTime ≠ f.gameTime then
    out := ⟨"gameTime", none, none, toString f.gameTime, toString l.gameTime⟩ :: out
  for p in boxPositions s do
    let want := e.blocks.getD (Pos.key p) .AIR
    let got := l.blockAt p
    if want ≠ got then
      out := ⟨"block", some p, none, toString want, toString got⟩ :: out
    let wantBe := e.blockEntities.get? (Pos.key p)
    -- A trace shows saved data only: the fields the game does not save are left out.
    let gotBe := (l.blockEntities p).map
      (Component.Sculk.savedData ∘ Component.Container.savedData ∘ Component.Ground.savedData)
    if wantBe ≠ gotBe then
      out := ⟨"blockEntity", some p, none, toString (repr wantBe), toString (repr gotBe)⟩ :: out
  let tickers := l.blockEntityTickers ++ l.pendingBlockEntityTickers
  if tickers ≠ f.tickers then
    out := ⟨"blockEntityTickers", none, none, toString (f.tickers.map showPos),
      toString (tickers.map showPos)⟩ :: out
  -- The trace lists the scheduled ticks inside the box only (`conformance/data/FORMAT.md`): an
  -- explosion may light a fire above the box, which schedules its tick there.
  let inBox (p : Pos) : Bool :=
    s.lo.x ≤ p.x && p.x ≤ s.hi.x && s.lo.y ≤ p.y && p.y ≤ s.hi.y && s.lo.z ≤ p.z && p.z ≤ s.hi.z
  let scheduled := (ScheduledTickOf.sortTicks (l.ticks.filter (inBox ·.pos))).map fun t =>
    (t.pos, t.block, (t.trigger : Int) - l.gameTime, t.priority.value)
  if scheduled ≠ f.scheduled then
    let show' (ts : List (Pos × BlockId × Int × Int)) :=
      toString <| ts.map fun (p, b, d, pr) => s!"{b.name}@{showPos p} in {d} priority {pr}"
    out := ⟨"scheduled", none, none, show' f.scheduled, show' scheduled⟩ :: out
  if compareFluidTicks then
    -- The trace lists the fluid ticks inside the box only.
    let fluidTicks := (ScheduledTickOf.sortTicks (l.fluidTicks.filter (inBox ·.pos))).map fun t =>
      (t.pos, t.fluid, (t.trigger : Int) - l.gameTime, t.priority.value)
    if fluidTicks ≠ f.fluidTicks then
      let show' (ts : List (Pos × Fluid × Int × Int)) :=
        toString <| ts.map fun (p, b, d, pr) => s!"{b.name}@{showPos p} in {d} priority {pr}"
      out := ⟨"fluidTicks", none, none, show' f.fluidTicks, show' fluidTicks⟩ :: out
  if l.blockEvents ≠ f.blockEvents then
    out := ⟨"blockEvents", none, none, toString (repr f.blockEvents),
      toString (repr l.blockEvents)⟩ :: out
  if l.entities.length ≠ f.entities.length then
    out := ⟨"entityCount", none, none, toString f.entities.length,
      toString l.entities.length⟩ :: out
  for want in f.entities do
    match (numbering.modelIndex want.index).bind l.entity? with
    | none =>
      out := ⟨"entity", none, some want.index, toString (repr want), "nothing"⟩ :: out
    | some got =>
      let got := { got with index := want.index }
      if !(want == got) then
        out := ⟨"entity", none, some want.index, toString (repr want), toString (repr got)⟩ :: out
  return out.reverse

/-- How a run of a scenario ends. -/
inductive Outcome where
  /-- The model agrees with every frame of the trace. -/
  | pass
  /-- The model first differs from the server after game tick `tick`. -/
  | diverged (tick : Nat) (divergences : List Divergence)
  /-- The model reached one of its bounds (`Level.overflow`) in game tick `tick`; the
  differences of that tick are listed too. -/
  | overflow (tick : Nat) (divergences : List Divergence)

/-- Runs a scenario against the frames of its trace. -/
def runScenario (s : Scenario) (frames : List Frame) : Except String Outcome := do
  let f0 :: rest := frames | throw "the trace has no frames"
  if rest.length ≠ s.ticks then throw s!"the trace has {rest.length} ticks, the scenario {s.ticks}"
  let mut e := ({} : Expected).apply f0
  let mut l := initialLevel s f0
  let mut numbering := ({} : Numbering).see l
  let mut t := 0
  for f in rest do
    t := t + 1
    for (tick, a) in s.actions do
      if tick = t then
        -- an action names an entity by its number in the trace
        let a :=
          match a with
          | .kill index => Input.kill ((numbering.modelIndex index).getD l.nextEntityIndex)
          | a => a
        l := (rules.run (applyAction a) l).2
        numbering := numbering.see l
    l := l.step
    numbering := numbering.see l
    e := e.apply f
    let diffs := compare s l e f numbering
    if l.overflow then return .overflow t diffs
    if !diffs.isEmpty then return .diverged t diffs
  return .pass

end Runner
