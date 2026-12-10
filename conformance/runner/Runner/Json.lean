import RedstoneCore.Mechanics.Input
import Runner.Nbt

/-!
# Reading the JSON of scenarios and traces

The values the scenarios and traces of `conformance/data` are made of
(`conformance/data/FORMAT.md`): positions, directions, block states, and the typed JSON encoding
of NBT. This file imports the whole model, so the other files of the runner need not.
-/

open Lean (Json)
open Redstone

namespace Runner

abbrev Key := Int × Int × Int

def Pos.key (p : Pos) : Key := (p.x, p.y, p.z)

def posOfKey (k : Key) : Pos := ⟨k.1, k.2.1, k.2.2⟩

def showPos (p : Pos) : String := s!"({p.x}, {p.y}, {p.z})"

def parsePos (j : Json) : Except String Pos := do
  match ← j.getArr? with
  | #[x, y, z] => return ⟨← x.getInt?, ← y.getInt?, ← z.getInt?⟩
  | _ => throw s!"not a position: {j.compress}"

def parsePosKey (s : String) : Except String Pos :=
  match (s.splitOn ",").map String.toInt? with
  | [some x, some y, some z] => return ⟨x, y, z⟩
  | _ => throw s!"not a position: {s}"

def parseDirection (s : String) : Except String Direction :=
  match Direction.ofName? s with
  | some d => return d
  | none => throw s!"not a direction: {s}"

/-- A block state of the subset. A state outside it is an error: the scenario is not one of
the subset. -/
def parseBlock (s : String) : Except String Block :=
  match Block.parse? s with
  | some b => return b
  | none => throw s!"not a block state of the subset: {s}"

def parseBlockId (s : String) : Except String BlockId :=
  match BlockId.ofName? s with
  | some b => return b
  | none => throw s!"not a block of the subset: {s}"

def hexToNat (s : String) : Except String Nat :=
  s.foldl (init := pure 0) fun acc c => do
    let n ← acc
    if c.isDigit then return 16 * n + (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then return 16 * n + (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c && c ≤ 'F' then return 16 * n + (c.toNat - 'A'.toNat + 10)
    else throw s!"not hexadecimal: {s}"

def objEntries (j : Json) : Except String (List (String × Json)) :=
  match j with
  | .obj kvs => return kvs.toList
  | _ => throw s!"not an object: {j.compress}"

def parseIntStr (j : Json) : Except String Int := do
  match (← j.getStr?).toInt? with
  | some n => return n
  | none => throw s!"not an integer: {j.compress}"

/-- The typed JSON encoding of NBT used in traces. -/
partial def parseNbt (j : Json) : Except String Nbt := do
  match j with
  | .num _ => return .int (← j.getInt?)
  | .str s => return .string s
  | .arr a => return .list (← a.toList.mapM parseNbt)
  | .obj kvs =>
    match kvs.toList with
    | [("b", v)] => return .byte (← v.getInt?)
    | [("s", v)] => return .short (← v.getInt?)
    | [("l", v)] => return .long (← parseIntStr v)
    | [("f", v)] => return .float (← hexToNat (← v.getStr?))
    | [("d", v)] => return .double (← hexToNat (← v.getStr?))
    | [("B", v)] => return .byteArray (← (← v.getArr?).toList.mapM (·.getInt?))
    | [("I", v)] => return .intArray (← (← v.getArr?).toList.mapM (·.getInt?))
    | [("L", v)] => return .longArray (← (← v.getArr?).toList.mapM parseIntStr)
    | [("c", v)] =>
      return .compound (← (← objEntries v).mapM fun (k, x) => return (k, ← parseNbt x))
    | _ => throw s!"not an NBT tag: {j.compress}"
  | _ => throw s!"not an NBT tag: {j.compress}"

/-- The progress of a moving block, saved as a float, in halves: 0, 0.5 and 1 are the only
values a piston produces. -/
def progressOfBits (bits : Nat) : Except String Nat :=
  match bits with
  | 0x00000000 => return 0
  | 0x3f000000 => return 1
  | 0x3f800000 => return 2
  | _ => throw s!"a progress that is not 0, 0.5 or 1: {bits}"

/-- A block state saved as `{Name|id, Properties|properties}`, or as its name alone when it is
the default state of its block (`Block.default`). -/
def blockOfNbt (t : Nbt) : Except String Block := do
  if let .string s := t then return Block.default (← parseBlockId s)
  let name ← match (t.get? "Name" <|> t.get? "id").bind Nbt.toString? with
    | some n => pure n
    | none => throw "a saved block state without a name"
  let props := match t.get? "Properties" <|> t.get? "properties" with
    | some (.compound kvs) => kvs.filterMap fun ((k, v) : String × Nbt) => v.toString?.map (k, ·)
    | _ => ([] : List (String × String))
  let sorted := props.mergeSort (fun (a b : String × String) => decide (a.1 ≤ b.1))
  let s := if sorted.isEmpty then name
    else name ++ "[" ++ ",".intercalate (sorted.map fun (k, v) => k ++ "=" ++ v) ++ "]"
  parseBlock s

/-- A block entity of the subset, from its type and saved data. -/
def blockEntityOfNbt (type : String) (t : Nbt) : Except String BlockEntity := do
  match type with
  | "minecraft:comparator" =>
    let out := t.intD "OutputSignal" 0
    -- A comparator only ever stores a signal from 0 to 15; anything else was written by hand.
    if out < 0 || out > 15 then throw s!"a comparator output outside 0..15: {out}"
    return .comparator ⟨out.toNat⟩
  | "minecraft:piston" =>
    let some state := t.get? "blockState" | throw "a moving block without its block state"
    let progress ← match t.get? "progress" with
      | some (.float bits) => progressOfBits bits
      | _ => pure 0
    return .piston {
      movedState := ← blockOfNbt state
      direction := Direction.from3DDataValue (t.intD "facing" 0)
      extending := t.boolD "extending" false
      isSourcePiston := t.boolD "source" false
      progress
      progressO := progress }
  | "minecraft:dropper" =>
    -- Only an empty dropper is in the subset: no items, no loot table, no custom name or lock.
    let empty := match t.get? "Items" with
      | none => true
      | some (.list []) => true
      | _ => false
    let others := match t with
      | .compound kvs => kvs.any fun (k, _) => k != "Items" && k != "components"
      | _ => true
    if !empty || others then throw "a dropper that is not empty"
    return .dropper
  | _ => throw s!"not a block entity of the subset: {type}"

end Runner
