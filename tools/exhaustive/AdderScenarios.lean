import Redstone.Props.Exhaustive.FourBitAdder.Case

/-!
# A sample of the runs of the exhaustive 4-bit adder, as scenarios for the real server

`Redstone/Props/Exhaustive/FourBitAdder` proves statements about 512 runs from the circuit at rest
(`Sums`) and about single levers used on canonical levels (`Flips`). This script writes a
sample of both as scenarios of the differential tests (`tests/FORMAT.md`), so that the real
server is asked what it does with the same blocks and the same inputs:

    lake build Redstone.Props.Exhaustive.FourBitAdder.Case
    lake env lean tools/exhaustive/AdderScenarios.lean
    tools/record.sh tests/scenarios/exhaustive

It is a script and not part of a library; nothing here is trusted by any theorem. The exporter
of `tools/theorems` is not used: it reads `Redstone/Props/Theorems` only and removes every scenario
of `tests/scenarios/theorems` that it did not write.

* `four-bit-adder--sum-a-b-c`: the circuit at rest, the levers of `(a, b, c)` used before game
  tick 1, 51 game ticks (the 31 of `Sums` and 20 more). The 32 inputs of `sumSample`.
* `four-bit-adder--flip-a-b-c-i`: the canonical level `settled a b c` loaded raw, the lever
  number `i` used before game tick 1, 53 game ticks (the 33 of `Flips` and 20 more). The 32
  runs of `flipSample`. Frame 0 of the trace is the server's answer to "is this level a state
  of the game": the harness places the blocks without updates, as `Level.ofCells` does.
-/

open Redstone Redstone.Theorems.Arithmetic.FourBitAdder Redstone.Exhaustive.FourBitAdder

namespace Redstone.Exhaustive.AdderScenarios

/-- 32 inputs: `a` and `b` run through all sixteen numbers twice, in different orders. None of
them is one of the ten inputs of `Redstone/Props/Theorems/Arithmetic`, whose scenarios are in
`tests/scenarios/theorems`. -/
def sumSample : List (ℕ × ℕ × Bool) :=
  (List.range 32).map fun j => ((7 * j + 3) % 16, (11 * j + 8 + j / 16) % 16, j % 2 == 1)

/-- 32 single levers: the three longest carries (the carry in switched on under `15 + 0`, and
off again; the bit 0 of `b` switched off under `15 + 1`), and 29 spread over the inputs and the
nine levers. -/
def flipSample : List (ℕ × ℕ × Bool × ℕ) :=
  [(15, 0, false, 8), (15, 0, true, 8), (15, 1, false, 4)] ++
    (List.range 29).map fun j => ((5 * j + 1) % 16, (3 * j + 7 + j / 16) % 16, j % 2 == 0, j % 9)

def posJson (p : Pos) : String := s!"[{p.x}, {p.y}, {p.z}]"

/-- A lever of the adder is used on its south face; the script writes no other input. -/
def useJson : Input → Option String
  | .use p .south =>
    some ("    {\"tick\": 1, \"type\": \"use\", \"pos\": " ++ posJson p ++ ", \"face\": \"south\"}")
  | _ => none

/-- The scenario: the blocks of `l` loaded raw, the inputs before game tick 1. -/
def scenario (name : String) (l : Level) (is : List Input) (ticks : ℕ) : String :=
  let blocks := l.world.toList.map fun (p, b) =>
    "    {\"pos\": " ++ posJson p ++ ", \"state\": \"" ++ toString b ++ "\"}"
  "{\n  \"name\": \"" ++ name ++ "\",\n  \"ticks\": " ++ toString ticks ++
    ",\n  \"box\": {\"min\": [-1, -8, -17], \"max\": [12, 3, 2]},\n  \"blocks\": [\n" ++
    ",\n".intercalate blocks ++ "\n  ],\n  \"actions\": [\n" ++
    ",\n".intercalate (is.filterMap useJson) ++ "\n  ]\n}\n"

def bit (c : Bool) : String := if c then "1" else "0"

def main : IO Unit := do
  let dir : System.FilePath := "tests/scenarios/exhaustive"
  IO.FS.createDirAll dir
  for (a, b, c) in sumSample do
    let name := s!"four-bit-adder--sum-{a}-{b}-{bit c}"
    IO.FS.writeFile (dir / (name ++ ".json")) (scenario name circuit (inputs a b c) (sumTicks + 20))
  for (a, b, c, i) in flipSample do
    let name := s!"four-bit-adder--flip-{a}-{b}-{bit c}-{i}"
    IO.FS.writeFile (dir / (name ++ ".json"))
      (scenario name (settled a b c) [.use (lever i) .south] (flipTicks + 20))
  IO.println s!"{sumSample.length} + {flipSample.length} scenarios written to {dir}"

end Redstone.Exhaustive.AdderScenarios

#eval Redstone.Exhaustive.AdderScenarios.main
