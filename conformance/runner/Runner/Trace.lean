import Runner.Json

/-!
# Scenarios and traces

A scenario (`conformance/data/scenarios/<unit>/<name>.json`) says what is built and what is
done to it, game tick by game tick; its trace (`conformance/data/traces/<unit>/<name>.trace.json`)
is what the real server did, one frame per game tick (`conformance/data/FORMAT.md`). This file
reads both.

Only scenarios of the subset are read: blocks of the palette, no entities, and the default
settings. Anything else is an error.
-/

open Lean (Json)
open Redstone

namespace Runner

/-- The actions of a scenario are the inputs of the model. -/
abbrev Action := Redstone.Input

structure Scenario where
  name : String
  ticks : Nat
  lo : Pos
  hi : Pos
  actions : List (Nat × Action)

/-- A placing action (`conformance/data/FORMAT.md`, "place"). -/
def parsePlace (j : Json) : Except String PlaceAction := do
  let look ← (← (← j.getObjVal? "look").getArr?).toList.mapM fun d => do
    parseDirection (← d.getStr?)
  let a : PlaceAction := {
    item := ← parseBlockId (← (← j.getObjVal? "block").getStr?)
    clicked := ← parsePos (← j.getObjVal? "pos")
    face := ← parseDirection (← (← j.getObjVal? "face").getStr?)
    upperHalf := (j.getObjValAs? Bool "upper").toOption.getD false
    look
    secondaryUse := (j.getObjValAs? Bool "sneak").toOption.getD false }
  if !decide a.Valid then throw s!"a look order no player can have: {j.compress}"
  return a

def parseAction (j : Json) : Except String (Nat × Action) := do
  let tick ← (← j.getObjVal? "tick").getNat?
  let type ← (← j.getObjVal? "type").getStr?
  let pos := j.getObjVal? "pos" >>= parsePos
  let face := j.getObjVal? "face" >>= (·.getStr?) >>= parseDirection
  match type with
  | "use" => return (tick, .use (← pos) (← face))
  | "set" =>
    let flags := (j.getObjValAs? Nat "flags").toOption.getD 3
    return (tick, .set (← pos) (← parseBlock (← (← j.getObjVal? "state").getStr?)) flags)
  | "destroy" => return (tick, .destroy (← pos) ((j.getObjValAs? Bool "drop").toOption.getD false))
  | "place" => return (tick, .place (← parsePlace j))
  | "break" => return (tick, .«break» (← pos))
  | _ => throw s!"not an action of the subset: `{type}`"

def parseScenario (j : Json) : Except String Scenario := do
  let box ← j.getObjVal? "box"
  let actions := (j.getObjVal? "actions" >>= (·.getArr?)).toOption.getD #[]
  if let .ok (.arr es) := j.getObjVal? "entities" then
    if !es.isEmpty then throw "a scenario with entities is not one of the subset"
  if let .ok (.obj kvs) := j.getObjVal? "settings" then
    if !kvs.isEmpty then throw "a scenario with settings is not one of the subset"
  return {
    name := ← (← j.getObjVal? "name").getStr?
    ticks := ← (← j.getObjVal? "ticks").getNat?
    lo := ← parsePos (← box.getObjVal? "min")
    hi := ← parsePos (← box.getObjVal? "max")
    actions := ← actions.toList.mapM parseAction }

structure Frame where
  gameTime : Nat
  blocks : List (Pos × Block)
  blockEntities : List (Pos × Option BlockEntity)
  tickers : List Pos
  /-- Position, block, delay (due time minus game time) and priority. -/
  scheduled : List (Pos × BlockId × Int × Int)
  blockEvents : List BlockEvent
  /-- The number of entities. The subset has none. -/
  entityCount : Nat

def parseBlockEntity (j : Json) : Except String (Option BlockEntity) := do
  if j.isNull then return none
  let type ← (← j.getObjVal? "type").getStr?
  return some (← blockEntityOfNbt type (← parseNbt (← j.getObjVal? "nbt")))

def parseFrame (j : Json) : Except String Frame := do
  let arr (k : String) := (j.getObjVal? k >>= (·.getArr?)).toOption.getD #[]
  let obj (k : String) := (j.getObjVal? k >>= objEntries).toOption.getD []
  if !(arr "fluidTicks").isEmpty then throw "a trace with fluid ticks is not one of the subset"
  return {
    gameTime := ← (← j.getObjVal? "gameTime").getNat?
    blocks := ← (obj "blocks").mapM fun (k, v) =>
      return (← parsePosKey k, ← parseBlock (← v.getStr?))
    blockEntities := ← (obj "blockEntities").mapM fun (k, v) =>
      return (← parsePosKey k, ← parseBlockEntity v)
    tickers := ← (arr "blockEntityTickers").toList.mapM parsePos
    scheduled := ← (arr "scheduled").toList.mapM fun t =>
      return (← parsePos (← t.getObjVal? "pos"),
        ← parseBlockId (← (← t.getObjVal? "block").getStr?),
        ← (← t.getObjVal? "delay").getInt?, ← (← t.getObjVal? "priority").getInt?)
    blockEvents := ← (arr "blockEvents").toList.mapM fun e =>
      return ⟨← parsePos (← e.getObjVal? "pos"),
        ← parseBlockId (← (← e.getObjVal? "block").getStr?),
        ← (← e.getObjVal? "a").getInt?, ← (← e.getObjVal? "b").getInt?⟩
    entityCount := (arr "entities").size }

/-- The frames of a trace. -/
def parseTrace (j : Json) : Except String (List Frame) := do
  (← (← j.getObjVal? "frames").getArr?).toList.mapM parseFrame

/-- The trace of a scenario: the path with its last component `scenarios` replaced by `traces`
and the extension `.trace.json`, so `conformance/data/scenarios/<unit>/<name>.json` has its trace
at `conformance/data/traces/<unit>/<name>.trace.json`. -/
def tracePath (scenario : System.FilePath) : System.FilePath :=
  let parts := scenario.components
  let parts := match (parts.zipIdx.filter (·.1 == "scenarios")).getLast? with
    | some (_, i) => parts.set i "traces"
    | none => parts
  (System.mkFilePath parts).withExtension "trace.json"

end Runner
