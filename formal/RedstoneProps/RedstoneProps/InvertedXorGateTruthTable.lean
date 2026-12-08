import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# XNOR gate: the XOR gate with an inverter behind it

The XOR gate of five torches of `formal/RedstoneProps/RedstoneProps/XorGateTruthTable.lean` (the
layout is explained there), and behind its output torch a repeater, a stone block and a sixth torch
on the far side of that block. The repeater reads the output torch of the XOR gate and powers the
block, so the sixth torch is lit exactly when the XOR torch is out: when the two levers are in the
same state.

```
y = -1, seen from above, x = 1, going south:

z = 1:  #     the block of the XOR output torch
z = 2:  t     the XOR output torch
z = 3:  >     repeater, delay 1, pointing south (on a stone block)
z = 4:  #     stone
z = 5:  o     the XNOR output torch, on the south side of the stone
```

`formal/RedstoneProps/RedstoneProps/XnorGateTruthTable.lean` takes the same signal from inside the
XOR gate, one torch earlier. Here the gate is XOR followed by NOT, as it is usually drawn. The
repeater is there because a torch does not power a block beside it: the usual build has a piece of
dust in its place.

What is proved, about the real rules of the model:

* `circuit_quiescent`: the level as built, with both levers off, is at rest.
* `truth_table`: for every combination of the inputs there is a level at rest (`settled`) with
  the levers in that state, in which the XNOR torch is lit exactly when the levers are in the
  same state, for ever, with the model within its bounds.
* `round`: whether the XOR torch and the XNOR torch are lit after every game tick of a round in
  which one lever at a time is switched, twelve game ticks apart. The XNOR torch follows the
  XOR torch four game ticks later (repeater and torch).
* `back_to_start`: after the round the blocks are those the circuit was built with.

Not proved: the round in the other order (the XOR gate itself is proved in both orders in
`Xor.lean`).

The level is loaded raw with both levers off; its blocks are those the model settles in when the
four blocks are added to the XOR gate at rest.
-/

set_option Elab.async false

namespace Redstone.Theorems.Logic.XnorInverter

open Redstone.Theorems.Pulse

/-- The first input: the lever on the west block. -/
def leverA : Pos := ⟨0, 2, 0⟩

/-- The second input: the lever on the east block. -/
def leverB : Pos := ⟨2, 2, 0⟩

/-- The output torch of the XOR gate. -/
def xorOut : Pos := ⟨1, -1, 2⟩

/-- The output: the torch behind the inverter block. -/
def out : Pos := ⟨1, -1, 5⟩

/-- The lever at `leverA`, on or off. -/
def leverAState (on : Bool) : Block := .lever ⟨.floor, .north, on⟩

/-- The lever at `leverB`, on or off. -/
def leverBState (on : Bool) : Block := .lever ⟨.floor, .north, on⟩

/-- The gate with both levers off: the XOR torch is out, the XNOR torch is lit. -/
def circuit : Level :=
  .ofCells [
    (⟨0, -2, 1⟩, .plain .stone),
    (⟨1, -2, 3⟩, .plain .stone),
    (⟨0, -1, -1⟩, .plain .stone),
    (⟨1, -1, -1⟩, .plain .stone),
    (⟨2, -1, -1⟩, .plain .stone),
    (⟨0, -1, 0⟩, blk% "minecraft:redstone_wall_torch[facing=south,lit=false]"),
    (⟨0, -1, 1⟩, blk% "minecraft:redstone_wire[east=up,north=side,power=14,south=none,west=none]"),
    (⟨1, -1, 1⟩, .plain .stone),
    (⟨1, -1, 2⟩, blk% "minecraft:redstone_wall_torch[facing=south,lit=false]"),
    (⟨1, -1, 3⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
    (⟨1, -1, 4⟩, .plain .stone),
    (⟨1, -1, 5⟩, blk% "minecraft:redstone_wall_torch[facing=south,lit=true]"),
    (⟨0, 0, -1⟩,
      blk% "minecraft:redstone_wire[east=side,north=none,power=15,south=none,west=side]"),
    (⟨1, 0, -1⟩,
      blk% "minecraft:redstone_wire[east=side,north=none,power=14,south=none,west=side]"),
    (⟨2, 0, -1⟩,
      blk% "minecraft:redstone_wire[east=side,north=none,power=15,south=none,west=side]"),
    (⟨1, 0, 1⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=15,south=none,west=side]"),
    (⟨0, 1, -1⟩, blk% "minecraft:redstone_wall_torch[facing=north,lit=true]"),
    (⟨2, 1, -1⟩, blk% "minecraft:redstone_wall_torch[facing=north,lit=true]"),
    (⟨0, 1, 0⟩, .plain .stone),
    (⟨1, 1, 0⟩, .plain .stone),
    (⟨2, 1, 0⟩, .plain .stone),
    (⟨1, 1, 1⟩, blk% "minecraft:redstone_wall_torch[facing=south,lit=true]"),
    (⟨0, 2, 0⟩, blk% "minecraft:lever[face=floor,facing=north,powered=false]"),
    (⟨1, 2, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
    (⟨2, 2, 0⟩, blk% "minecraft:lever[face=floor,facing=north,powered=false]")]

/-- The output: the block at `out`, which is the XNOR torch, lit or not. -/
def output (l : Level) : Block := l.blockAt out

/-- XNOR: the state of the output torch for the inputs `a` and `b`. -/
def expected (a b : Bool) : Block := .redstoneWallTorch ⟨.south, a == b⟩

/-- The states of the levers, in the order A, B. -/
def inputs (l : Level) : List Block := l.blocksAt [leverA, leverB]

/-- What the trace shows: is the XOR torch lit, and is the XNOR torch lit. -/
def observe (l : Level) : Option (Bool × Bool) := do
  return (← torchLit l xorOut, ← torchLit l out)

/-- One lever at a time, twelve game ticks apart: the inputs go from 00 through 10, 11 and 01
back to 00. -/
def schedule : Schedule :=
  .first [.use leverA .up] 12 ++ Schedule.first [.use leverB .up] 12 ++
    Schedule.first [.use leverA .up] 12 ++ Schedule.first [.use leverB .up] 12

checkpoints state := schedule from circuit

/-- The circuit as built, with both levers off, is at rest. -/
theorem circuit_quiescent : circuit.Quiescent := by circuit_decide

assert_standard_axioms circuit_quiescent

/-- The level at rest for each combination of the inputs: the level as built when both levers
are off, and otherwise the level the round reaches for that combination. -/
def settled : Bool → Bool → Level
  | false, false => circuit
  | false, true => rules.runSchedule (schedule.take 36) circuit
  | true, false => rules.runSchedule (schedule.take 12) circuit
  | true, true => rules.runSchedule (schedule.take 24) circuit

/-- **A off, B off.** The levers are in this state, and from then on the output is
`expected false false` for ever. -/
theorem row_00 (n : ℕ) :
    inputs circuit = [leverAState false, leverBState false] ∧
      output (rules.steps n circuit) = expected false false ∧
      (rules.steps n circuit).overflow = false := by
  rw [rules.steps_of_quiescent circuit_quiescent]
  simp only [output, Level.blockAt_advance, inputs, Level.overflow_advance]
  circuit_decide

assert_standard_axioms row_00

/-- **A off, B on.** The levers are in this state, and from then on the output is
`expected false true` for ever. -/
theorem row_01 (n : ℕ) :
    inputs (rules.runSchedule (schedule.take 36) circuit) = [leverAState false, leverBState true] ∧
      output (rules.steps n (rules.runSchedule (schedule.take 36) circuit)) = expected false true ∧
      (rules.steps n (rules.runSchedule (schedule.take 36) circuit)).overflow = false := by
  rw [state_run_36, rules.steps_of_quiescent (by circuit_decide)]
  simp only [output, Level.blockAt_advance, inputs, Level.overflow_advance]
  circuit_decide

assert_standard_axioms row_01

/-- **A on, B off.** The levers are in this state, and from then on the output is
`expected true false` for ever. -/
theorem row_10 (n : ℕ) :
    inputs (rules.runSchedule (schedule.take 12) circuit) = [leverAState true, leverBState false] ∧
      output (rules.steps n (rules.runSchedule (schedule.take 12) circuit)) = expected true false ∧
      (rules.steps n (rules.runSchedule (schedule.take 12) circuit)).overflow = false := by
  rw [state_run_12, rules.steps_of_quiescent (by circuit_decide)]
  simp only [output, Level.blockAt_advance, inputs, Level.overflow_advance]
  circuit_decide

assert_standard_axioms row_10

/-- **A on, B on.** The levers are in this state, and from then on the output is
`expected true true` for ever. -/
theorem row_11 (n : ℕ) :
    inputs (rules.runSchedule (schedule.take 24) circuit) = [leverAState true, leverBState true] ∧
      output (rules.steps n (rules.runSchedule (schedule.take 24) circuit)) = expected true true ∧
      (rules.steps n (rules.runSchedule (schedule.take 24) circuit)).overflow = false := by
  rw [state_run_24, rules.steps_of_quiescent (by circuit_decide)]
  simp only [output, Level.blockAt_advance, inputs, Level.overflow_advance]
  circuit_decide

assert_standard_axioms row_11

/-- **The truth table.** For every combination of the inputs, the level at rest for it has the
levers in that state, and however long it is left alone the output is `expected a b` and the
model stays within its bounds. -/
theorem truth_table (a b : Bool) (n : ℕ) :
    inputs (settled a b) = [leverAState a, leverBState b] ∧
      output (rules.steps n (settled a b)) = expected a b ∧
      (rules.steps n (settled a b)).overflow = false := by
  cases a <;> cases b <;> simp only [settled]
  exacts [row_00 n, row_01 n, row_10 n, row_11 n]

assert_standard_axioms truth_table

/-- **The round, game tick by game tick**: is the XOR torch lit, and is the XNOR torch lit,
after each of the 48 game ticks. The levers are used before the game ticks 1, 13, 25 and 37. -/
theorem round :
    after observe schedule circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
      19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
      42, 43, 44, 45, 46, 47, 48] =
        List.replicate 3 (some (false, true)) ++ List.replicate 4 (some (true, true)) ++
          List.replicate 10 (some (true, false)) ++ List.replicate 4 (some (false, false)) ++
          List.replicate 8 (some (false, true)) ++ List.replicate 4 (some (true, true)) ++
          List.replicate 6 (some (true, false)) ++ List.replicate 4 (some (false, false)) ++
          List.replicate 5 (some (false, true)) ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 48
  rw [state_run]
  circuit_decide

assert_standard_axioms round

/-- **Back to the start.** After the whole round the blocks are those the circuit was built with
and the level is at rest. -/
theorem back_to_start :
    (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [state_run]
  circuit_decide

assert_standard_axioms back_to_start

end Redstone.Theorems.Logic.XnorInverter
