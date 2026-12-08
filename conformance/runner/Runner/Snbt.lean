import Runner.Json

/-!
# SNBT

The text form of NBT (`TagParser`), in which a scenario gives the data of an entity it
summons.
-/

open Lean (Json)
open Redstone

namespace Runner.Snbt

def isBare (c : Char) : Bool := c.isAlphanum || c == '.' || c == '_' || c == '+' || c == '-'

def skip : List Char → List Char
  | c :: cs => if c.isWhitespace then skip cs else c :: cs
  | [] => []

/-- A quoted string, after its opening quote `q`. -/
def quoted (q : Char) : List Char → String → Except String (String × List Char)
  | '\\' :: c :: cs, acc => quoted q cs (acc.push c)
  | c :: cs, acc => if c == q then pure (acc, cs) else quoted q cs (acc.push c)
  | [], _ => throw "SNBT: a string is not closed"

/-- A decimal number. SNBT allows `.5` and `5.`, which JSON does not. -/
def float? (text : String) : Option Float :=
  let (sign, digits) := if text.startsWith "-" then ("-", (text.drop 1).toString) else ("", text)
  let digits := if digits.startsWith "." then "0" ++ digits else digits
  let digits := if digits.endsWith "." then digits ++ "0" else digits
  match Json.parse (sign ++ digits) with
  | .ok (.num n) => some n.toFloat
  | _ => none

/-- The tag an unquoted token stands for: a number with its suffix, a boolean, or a string. -/
def ofBare (t : String) : Nbt :=
  let body := (t.dropEnd 1).toString
  let lower := t.toLower
  if lower == "true" then .byte 1
  else if lower == "false" then .byte 0
  else if let some n := t.toInt? then .int n
  else match t.back.toLower, body.toInt?, float? body with
    | 'b', some n, _ => .byte n
    | 's', some n, _ => .short n
    | 'l', some n, _ => .long n
    | 'f', _, some x => .float x.toFloat32.toBits.toNat
    | 'd', _, some x => .double x.toBits.toNat
    | _, _, _ =>
      match float? t with
      | some x => if t.contains '.' then .double x.toBits.toNat else .string t
      | none => .string t

mutual

partial def value (cs : List Char) : Except String (Nbt × List Char) := do
  match skip cs with
  | '{' :: cs => fields (skip cs) []
  | '[' :: 'B' :: ';' :: cs => do
    let (l, cs) ← elements (skip cs) []
    pure (.byteArray (l.filterMap (·.toInt?)), cs)
  | '[' :: 'I' :: ';' :: cs => do
    let (l, cs) ← elements (skip cs) []
    pure (.intArray (l.filterMap (·.toInt?)), cs)
  | '[' :: 'L' :: ';' :: cs => do
    let (l, cs) ← elements (skip cs) []
    pure (.longArray (l.filterMap (·.toInt?)), cs)
  | '[' :: cs => do
    let (l, cs) ← elements (skip cs) []
    pure (.list l, cs)
  | '"' :: cs => do
    let (v, cs) ← quoted '"' cs ""
    pure (.string v, cs)
  | '\'' :: cs => do
    let (v, cs) ← quoted '\'' cs ""
    pure (.string v, cs)
  | cs =>
    let token := cs.takeWhile isBare
    if token.isEmpty then throw s!"SNBT: unexpected `{String.ofList (cs.take 8)}`"
    else pure (ofBare (String.ofList token), cs.dropWhile isBare)

/-- The elements of a list, up to its closing bracket. -/
partial def elements (cs : List Char) (acc : List Nbt) : Except String (List Nbt × List Char) := do
  match cs with
  | ']' :: cs => pure (acc.reverse, cs)
  | cs =>
    let (v, cs) ← value cs
    match skip cs with
    | ',' :: cs => elements (skip cs) (v :: acc)
    | ']' :: cs => pure ((v :: acc).reverse, cs)
    | _ => throw "SNBT: a list is not closed"

/-- The entries of a compound, up to its closing brace. -/
partial def fields (cs : List Char) (acc : List (String × Nbt)) :
    Except String (Nbt × List Char) := do
  match cs with
  | '}' :: cs => pure (.compound acc.reverse, cs)
  | cs =>
    let (key, cs) ← match cs with
      | '"' :: cs => quoted '"' cs ""
      | '\'' :: cs => quoted '\'' cs ""
      | cs => pure (String.ofList (cs.takeWhile isBare), cs.dropWhile isBare)
    let ':' :: cs := skip cs | throw s!"SNBT: no value for the key `{key}`"
    let (v, cs) ← value cs
    match skip cs with
    | ',' :: cs => fields (skip cs) ((key, v) :: acc)
    | '}' :: cs => pure (.compound ((key, v) :: acc).reverse, cs)
    | _ => throw "SNBT: a compound is not closed"

end

/-- Reads a tag from its text form. -/
def parse (text : String) : Except String Nbt := do
  let (v, rest) ← value text.toList
  if (skip rest).isEmpty then pure v else throw "SNBT: text after the tag"

end Runner.Snbt
