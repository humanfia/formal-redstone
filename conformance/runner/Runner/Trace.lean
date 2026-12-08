import Runner.Snbt

/-!
# Scenarios and traces

A scenario (`conformance/data/scenarios/<unit>/<name>.json`) says what is built and what is
done to it, game tick by game tick; its trace (`conformance/data/traces/<unit>/<name>.trace.json`)
is what the real server did, one frame per game tick (`conformance/data/FORMAT.md`). This file
reads both.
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
  /-- The entities of the setup (`entities`), in order: the type of each, and whether it
  discards itself as it is loaded (an item whose stack is empty), so that it takes an entity id
  and is in no frame. -/
  setup : List (String × Bool)
  dayTime : Nat
  advanceTime : Bool
  weather : Weather
  randomTickSpeed : Nat
  blockDrops : Bool
  fireSpreadRadiusAroundPlayer : Int

/-- A coordinate of an entity in a scenario: a JSON number. -/
def parseCoordinate (j : Json) : Except String Float := do
  return (← j.getNum?).toFloat

def parseAction (j : Json) : Except String (Nat × Action) := do
  let tick ← (← j.getObjVal? "tick").getNat?
  let type ← (← j.getObjVal? "type").getStr?
  let pos := j.getObjVal? "pos" >>= parsePos
  let face := j.getObjVal? "face" >>= (·.getStr?) >>= parseDirection
  match type with
  | "use" => return (tick, .use (← pos) (← face))
  | "use_item" => return (tick, .useItem (← pos) (← face) (← (← j.getObjVal? "item").getStr?))
  | "set" =>
    let flags := (j.getObjValAs? Nat "flags").toOption.getD 3
    return (tick, .set (← pos) (← parseBlock (← (← j.getObjVal? "state").getStr?)) flags)
  | "destroy" => return (tick, .destroy (← pos) ((j.getObjValAs? Bool "drop").toOption.getD false))
  | "kill" => return (tick, .kill (← (← j.getObjVal? "entity").getNat?))
  | "summon" =>
    let e ← j.getObjVal? "entity"
    let pos ← match ← (← e.getObjVal? "pos").getArr? with
      | #[x, y, z] => pure (⟨← parseCoordinate x, ← parseCoordinate y, ← parseCoordinate z⟩ : Vec3)
      | _ => throw s!"not a position: {e.compress}"
    let nbt ← match e.getObjVal? "nbt" with
      | .ok v => Snbt.parse (← v.getStr?)
      | .error _ => pure (.compound [])
    return (tick, .summon (← (← e.getObjVal? "type").getStr?) pos nbt)
  | _ => throw s!"the Lean runner does not support the action `{type}`"

def parseScenario (j : Json) : Except String Scenario := do
  let box ← j.getObjVal? "box"
  let actions := (j.getObjVal? "actions" >>= (·.getArr?)).toOption.getD #[]
  let settings := (j.getObjVal? "settings").toOption.getD (Json.mkObj [])
  -- A setting that is absent has its default value; one that is present must be well formed.
  let setting (α : Type) [Lean.FromJson α] (key : String) (default : α) : Except String α :=
    match settings.getObjVal? key with
    | .ok v => Lean.fromJson? v
    | .error _ => pure default
  let weather ← match ← setting String "weather" "clear" with
    | "clear" => pure Weather.clear
    | "rain" => pure Weather.rain
    | "thunder" => pure Weather.thunder
    | w => throw s!"not a weather: {w}"
  let fireSpreadRadiusAroundPlayer ← setting Int "fireSpreadRadiusAroundPlayer" 128
  if fireSpreadRadiusAroundPlayer < -1 then
    throw s!"settings.fireSpreadRadiusAroundPlayer must be >= -1: {fireSpreadRadiusAroundPlayer}"
  return {
    name := ← (← j.getObjVal? "name").getStr?
    ticks := ← (← j.getObjVal? "ticks").getNat?
    lo := ← parsePos (← box.getObjVal? "min")
    hi := ← parsePos (← box.getObjVal? "max")
    actions := ← actions.toList.mapM parseAction
    setup := ← ((j.getObjVal? "entities" >>= (·.getArr?)).toOption.getD #[]).toList.mapM
      fun e => do
        let type ← (← e.getObjVal? "type").getStr?
        let nbt : Nbt :=
          match e.getObjVal? "nbt" >>= (·.getStr?) >>= Snbt.parse with
          | .ok v => v
          | .error _ => .compound []
        let emptyItem := type == "minecraft:item" &&
          match Entities.Item.ofNbt? nbt with
          | some d => d.count == 0 || d.item == "minecraft:air"
          | none => false
        return (type, emptyItem)
    dayTime := ← setting Nat "dayTime" 6000
    advanceTime := ← setting Bool "advanceTime" false
    weather
    randomTickSpeed := ← setting Nat "randomTickSpeed" 0
    blockDrops := ← setting Bool "blockDrops" false
    fireSpreadRadiusAroundPlayer }

structure Frame where
  gameTime : Nat
  blocks : List (Pos × Block)
  blockEntities : List (Pos × Option BlockEntity)
  tickers : List Pos
  scheduled : List (Pos × BlockId × Int × Int)
  fluidTicks : List (Pos × Fluid × Int × Int)
  blockEvents : List BlockEvent
  entities : List Entity

def parseBlockEntity (j : Json) : Except String (Option BlockEntity) := do
  if j.isNull then return none
  let type ← (← j.getObjVal? "type").getStr?
  match BlockEntity.ofNbt? type (← parseNbt (← j.getObjVal? "nbt")) with
  | some be => return some be
  | none => throw s!"cannot read the block entity {j.compress}"

def parseEntity (j : Json) : Except String Entity := do
  let type ← (← j.getObjVal? "type").getStr?
  let nbt ← parseNbt (← j.getObjVal? "nbt")
  let base := Entities.Base.ofTrace? (← parseVec3 (← j.getObjVal? "pos"))
    (← parseVec3 (← j.getObjVal? "motion")) (← (← j.getObjVal? "onGround").getBool?) nbt
  match base, EntityData.ofNbt? type nbt with
  | some base, some data => return ⟨← (← j.getObjVal? "index").getNat?, base, data⟩
  | _, _ => throw s!"cannot read the entity {j.compress}"

def parseFrame (j : Json) : Except String Frame := do
  let arr (k : String) := (j.getObjVal? k >>= (·.getArr?)).toOption.getD #[]
  let obj (k : String) := (j.getObjVal? k >>= objEntries).toOption.getD []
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
    fluidTicks := ← (arr "fluidTicks").toList.mapM fun t => do
      let name ← (← t.getObjVal? "fluid").getStr?
      let some fluid := Fluid.ofName? name | throw s!"not a fluid: {name}"
      return (← parsePos (← t.getObjVal? "pos"), fluid,
        ← (← t.getObjVal? "delay").getInt?, ← (← t.getObjVal? "priority").getInt?)
    blockEvents := ← (arr "blockEvents").toList.mapM fun e =>
      return ⟨← parsePos (← e.getObjVal? "pos"),
        ← parseBlockId (← (← e.getObjVal? "block").getStr?),
        ← (← e.getObjVal? "a").getInt?, ← (← e.getObjVal? "b").getInt?⟩
    entities := ← (arr "entities").toList.mapM parseEntity }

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
