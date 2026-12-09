import Runner.Trace

/-!
# Running a scenario and comparing it with its trace

The model starts from frame 0 of the trace. Before each game tick the scenario's actions for
that tick are applied; after it the model is compared with the frame: every block and block
entity in the box, the order in which block entities tick, the scheduled ticks and the block
events. The first game tick at which they differ ends the run, with the differences of that tick
(`Divergence`). A game tick or an action that leaves the subset ends the run too
(`Outcome.outOfSubset`): the model says nothing there, which is not a disagreement.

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

/-- The level of frame 0: the whole build space, air outside the blocks of the frame, nothing
dropping (the game rule `block_drops` is off in every scenario). -/
def initialLevel (f : Frame) : Level :=
  let e := ({} : Expected).apply f
  { Level.ofWorld (World.ofList (e.blocks.toList.map fun (k, b) => (posOfKey k, b))) with
    blockEntities := PosMap.ofList (e.blockEntities.toList.map fun (k, be) => (posOfKey k, be))
    blockEntityTickers := f.tickers
    ticks := f.scheduled.zipIdx.map fun ((p, b, delay, prio), i) =>
      ⟨p, b, delay, .ofValue prio, i⟩
    subTickCount := f.scheduled.length
    blockEvents := f.blockEvents }

/-- One difference between the model and the server after a game tick. `field` names what
differs: `block`, `blockEntity`, `blockEntityTickers`, `scheduled`, `blockEvents` or
`entityCount`. `expected` is what the server shows, `got` what the model has. -/
structure Divergence where
  field : String
  pos : Option Pos := none
  expected : String
  got : String

/-- The divergence as one line of text. -/
def Divergence.describe (d : Divergence) : String :=
  let at_ := match d.pos with
    | some p => s!" at {showPos p}"
    | none => ""
  s!"{d.field}{at_}: expected {d.expected}, got {d.got}"

/-- The divergence as JSON: `{"field", "pos", "entity", "expected", "got"}`, with `null` for a
position that does not apply (`entity` is always `null`: the subset has no entities). -/
def Divergence.toJson (d : Divergence) : Json :=
  Json.mkObj [
    ("field", Lean.toJson d.field),
    ("pos", match d.pos with
      | some p => Json.arr #[Lean.toJson p.x, Lean.toJson p.y, Lean.toJson p.z]
      | none => Json.null),
    ("entity", Json.null),
    ("expected", Lean.toJson d.expected),
    ("got", Lean.toJson d.got)]

/-- The differences between the model and the server after a tick. -/
def compare (s : Scenario) (l : Level) (e : Expected) (f : Frame) : List Divergence := Id.run do
  let mut out : List Divergence := []
  for p in boxPositions s do
    let want := e.blocks.getD (Pos.key p) .AIR
    let got := l.blockAt p
    if want ≠ got then
      out := ⟨"block", some p, toString want, toString got⟩ :: out
    let wantBe := e.blockEntities.get? (Pos.key p)
    let gotBe := (l.blockEntities p).map BlockEntity.saved
    if wantBe ≠ gotBe then
      out := ⟨"blockEntity", some p, toString (repr wantBe), toString (repr gotBe)⟩ :: out
  let tickers := l.blockEntityTickers ++ l.pendingBlockEntityTickers
  if tickers ≠ f.tickers then
    out := ⟨"blockEntityTickers", none, toString (f.tickers.map showPos),
      toString (tickers.map showPos)⟩ :: out
  -- The trace lists the scheduled ticks inside the box only.
  let inBox (p : Pos) : Bool :=
    s.lo.x ≤ p.x && p.x ≤ s.hi.x && s.lo.y ≤ p.y && p.y ≤ s.hi.y && s.lo.z ≤ p.z && p.z ≤ s.hi.z
  let scheduled := (ScheduledTick.sortTicks (l.ticks.filter (inBox ·.pos))).map fun t =>
    (t.pos, t.block, t.due, t.priority.value)
  if scheduled ≠ f.scheduled then
    let show' (ts : List (Pos × BlockId × Int × Int)) :=
      toString <| ts.map fun (p, b, d, pr) => s!"{b.name}@{showPos p} in {d} priority {pr}"
    out := ⟨"scheduled", none, show' f.scheduled, show' scheduled⟩ :: out
  if l.blockEvents ≠ f.blockEvents then
    out := ⟨"blockEvents", none, toString (repr f.blockEvents), toString (repr l.blockEvents)⟩ :: out
  if f.entityCount ≠ 0 then
    out := ⟨"entityCount", none, toString f.entityCount, "0"⟩ :: out
  return out.reverse

/-- How a run of a scenario ends. -/
inductive Outcome where
  /-- The model agrees with every frame of the trace. -/
  | pass
  /-- The model first differs from the server after game tick `tick`. -/
  | diverged (tick : Nat) (divergences : List Divergence)
  /-- An action before game tick `tick`, or the tick itself, leaves the subset. -/
  | outOfSubset (tick : Nat)

/-- Runs a scenario against the frames of its trace. -/
def runScenario (s : Scenario) (frames : List Frame) : Except String Outcome := do
  let f0 :: rest := frames | throw "the trace has no frames"
  if rest.length ≠ s.ticks then throw s!"the trace has {rest.length} ticks, the scenario {s.ticks}"
  let mut e := ({} : Expected).apply f0
  let mut l := initialLevel f0
  let mut t := 0
  for f in rest do
    t := t + 1
    for (tick, a) in s.actions do
      if tick = t then
        match l.input a with
        | some l' => l := l'
        | none => return .outOfSubset t
    match l.step with
    | some l' => l := l'.takeObservations.1
    | none => return .outOfSubset t
    e := e.apply f
    let diffs := compare s l e f
    if !diffs.isEmpty then return .diverged t diffs
  return .pass

end Runner
