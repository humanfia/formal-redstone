import Redstone.Basic.Direction
import Redstone.Basic.Pos
import Redstone.Basic.Signal
import Redstone.Basic.Float32
import Redstone.Basic.Box
import Redstone.Basic.PosMap
import Redstone.Basic.Nbt
import Redstone.Basic.Random
import Redstone.Basic.Xoroshiro
import Redstone.Basic.Loot
import Redstone.Block.Basic
import Redstone.Block.Fluid
import Redstone.Block.Weathering
import Redstone.World.Basic
import Redstone.World.Level
import Redstone.World.Light
import Redstone.Entity.Basic
import Redstone.Mechanics.Behaviour
import Redstone.Mechanics.Update
import Redstone.Mechanics.Power
import Redstone.Mechanics.Fluid
import Redstone.Mechanics.RandomTick
import Redstone.Mechanics.Tick
import Redstone.Mechanics.Input
import Redstone.Mechanics.PistonMotion
import Redstone.Mechanics.Dispatch
import Lean.Data.Json

/-!
# Reading the JSON of scenarios and traces

The values the scenarios and traces of `conformance/data` are made of
(`conformance/data/FORMAT.md`): positions, directions, block states, doubles written as the
hexadecimal of their bits, and the typed JSON encoding of NBT. This file imports the whole model, so
the other files of the runner need not.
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

def parseBlock (s : String) : Except String Block :=
  match Block.parse? s with
  | some b => return b
  | none => throw s!"not a block state: {s}"

def parseBlockId (s : String) : Except String BlockId :=
  match BlockId.ofName? s with
  | some b => return b
  | none => throw s!"not a block: {s}"

def hexToNat (s : String) : Except String Nat :=
  s.foldl (init := pure 0) fun acc c => do
    let n ← acc
    if c.isDigit then return 16 * n + (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then return 16 * n + (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c && c ≤ 'F' then return 16 * n + (c.toNat - 'A'.toNat + 10)
    else throw s!"not hexadecimal: {s}"

def parseDouble (j : Json) : Except String Float := do
  return Float.ofBits (UInt64.ofNat (← hexToNat (← j.getStr?)))

def parseVec3 (j : Json) : Except String Vec3 := do
  match ← j.getArr? with
  | #[x, y, z] => return ⟨← parseDouble x, ← parseDouble y, ← parseDouble z⟩
  | _ => throw s!"not a vector: {j.compress}"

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

end Runner
