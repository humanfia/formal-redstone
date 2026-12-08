import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# XOR gate with two pistons

A signal passes through a solid block and not through air (`PistonAnd.lean`). Here each input
has a line to the lamp that runs through a stone block, and each input's piston takes the block
out of the *other* input's line. The lamp is lit by either line, so it is lit exactly when one
lever is on and the other is not:

  `out = (A ∧ ¬B) ∨ (B ∧ ¬A)`.

```
y = 1, seen from above, x to the right
z = -2:  C' >  >  >  K' .  .      A, B: the levers          a, b: one piece of dust each
z = -1:  ^r .  .  .  ^  .  .      X, Y: the two stone blocks, on the faces of the pistons
z =  0:  A  a  X  O  Y  b  B      O: the lamp
z =  1:  .  .  v  .  .  .  vr     v: sticky piston facing north, holds X; moved by B
z =  2:  .  .  K  <  <  <  C      ^: sticky piston facing south, holds Y; moved by A
     x = -3 -2 -1  0  1  2  3     ^r, >: four repeaters from A round the corner block C' to the
                                      stone K' behind `^`
                                  vr, <: four repeaters from B round the corner block C to the
                                      stone K behind `v`
```

* The dust `a` lies between the lever `A` and the block `X` and points into `X`; a lamp next to
  a block that dust points into is lit. So `A` lights the lamp through `X`, while `X` is in its
  place; and likewise `B` through `Y`.
* The four repeaters from `A` end at the stone `K'` behind the piston that holds `Y`: while `A`
  is on, `Y` is pushed out of the line of `B`. The repeaters from `B` do the same to `X`. They
  take eight game ticks.

With both levers on both blocks are out of their lines and the lamp is dark.

Two pistons that each cut the other input's line is the usual piston XOR; the layout itself is
this file's own.

What is proved, about the real rules of the model:

* `circuit_quiescent`: the level as built, with both levers off, is at rest.
* `truth_table`: for every combination of the inputs there is a level at rest (`settled`) with
  the levers in that state, in which the lamp is lit exactly when one lever is on and the other
  off, for ever, with the model within its bounds.
* `round`: whether the lamp is lit after every game tick of two rounds in which one lever at a
  time is switched, fourteen game ticks apart, in the two orders (A, B, A, B and then B, A, B,
  A). From 00 the lamp lights in the game tick of the lever. Switching the second lever on
  takes the block away eight game ticks later, and the lamp goes dark in the twelfth game tick.
  Switching one of two levers off lets the block come back: the lamp lights in the tenth game
  tick. Switching the last lever off: dark in the fourth game tick. The lamp never changes and
  changes back.
* `back_to_start`, `orders_agree`: the rounds end with the blocks the circuit was built with,
  and reach the same blocks for each combination in both orders.
* `both_at_once`: both levers switched on before the same game tick. **The gate makes a
  pulse**: each line lights the lamp before the other input's piston has taken its block away,
  and the lamp is lit for eleven game ticks and dark from the twelfth on, where it stays for
  ever. Both off together make no pulse: the lamp stays dark.

The wires to the pistons were first five pieces of dust each. That gate has the same table and
is faster (the pulse is four game ticks), but checking that file took 5.6 GB, which makes
it a heavy file in the sense of `formal/RedstoneProps/README.md`. Which game tick needs the memory
was not measured; the suspect is a line of five going off next to the block that powers a
piston. With repeaters the file stays below that.

Not proved: a lever switched while a piston is moving.

The level is loaded raw with both levers off and both pistons retracted.
-/

set_option Elab.async false

namespace Redstone.Theorems.Logic.PistonXor

open Redstone.Theorems.Pulse

/-- The input `A`. -/
def leverA : Pos := ⟨-3, 1, 0⟩

/-- The input `B`. -/
def leverB : Pos := ⟨3, 1, 0⟩

/-- The output: the redstone lamp. -/
def out : Pos := ⟨0, 1, 0⟩

/-- A lever of the gate, on or off. -/
def leverState (on : Bool) : Block := .lever ⟨.floor, .north, on⟩

/-- The gate with both levers off: both pistons are retracted and both blocks are in their
lines. -/
def circuit : Level :=
  .ofCells [
    (⟨-2, 0, -2⟩, .plain .stone),
    (⟨-1, 0, -2⟩, .plain .stone),
    (⟨0, 0, -2⟩, .plain .stone),
    (⟨-3, 0, -1⟩, .plain .stone),
    (⟨-3, 0, 0⟩, .plain .stone),
    (⟨-2, 0, 0⟩, .plain .stone),
    (⟨2, 0, 0⟩, .plain .stone),
    (⟨3, 0, 0⟩, .plain .stone),
    (⟨3, 0, 1⟩, .plain .stone),
    (⟨0, 0, 2⟩, .plain .stone),
    (⟨1, 0, 2⟩, .plain .stone),
    (⟨2, 0, 2⟩, .plain .stone),
    (⟨-3, 1, -2⟩, .plain .stone),
    (⟨-2, 1, -2⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
    (⟨-1, 1, -2⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
    (⟨0, 1, -2⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
    (⟨1, 1, -2⟩, .plain .stone),
    (⟨-3, 1, -1⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
    (⟨1, 1, -1⟩, blk% "minecraft:sticky_piston[extended=false,facing=south]"),
    (⟨-3, 1, 0⟩, blk% "minecraft:lever[face=floor,facing=north,powered=false]"),
    (⟨-2, 1, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
    (⟨-1, 1, 0⟩, .plain .stone),
    (⟨0, 1, 0⟩, blk% "minecraft:redstone_lamp[lit=false]"),
    (⟨1, 1, 0⟩, .plain .stone),
    (⟨2, 1, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
    (⟨3, 1, 0⟩, blk% "minecraft:lever[face=floor,facing=north,powered=false]"),
    (⟨-1, 1, 1⟩, blk% "minecraft:sticky_piston[extended=false,facing=north]"),
    (⟨3, 1, 1⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
    (⟨-1, 1, 2⟩, .plain .stone),
    (⟨0, 1, 2⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
    (⟨1, 1, 2⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
    (⟨2, 1, 2⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
    (⟨3, 1, 2⟩, .plain .stone)]

/-- The output: the lamp, lit or not. -/
def output (l : Level) : Block := l.blockAt out

/-- Is the lamp lit? `none` if the lamp is not there. -/
def lit (l : Level) : Option Bool :=
  match l.blockAt out with
  | .redstoneLamp s => some s.lit
  | _ => none

/-- The state of the lamp for the inputs `a` and `b`. -/
def expected (a b : Bool) : Block := .redstoneLamp ⟨a != b⟩

/-- The states of the levers, in the order A, B. -/
def inputs (l : Level) : List Block := l.blocksAt [leverA, leverB]

/-- One lever is used and fourteen game ticks pass. -/
def step (p : Pos) : Schedule := .first [.use p .up] 14

/-- One lever at a time, fourteen game ticks apart: A, B, A, B, and then B, A, B, A. The inputs
go 00, 10, 11, 01, 00, 01, 11, 10, 00; 112 game ticks. -/
def schedule : Schedule :=
  step leverA ++ step leverB ++ step leverA ++ step leverB ++
    step leverB ++ step leverA ++ step leverB ++ step leverA

/-- Both levers are used before game tick 1 and again before game tick 15; 28 game ticks. -/
def together : Schedule :=
  .first [.use leverA .up, .use leverB .up] 14 ++
    Schedule.first [.use leverA .up, .use leverB .up] 14

checkpoints state := schedule from circuit
checkpoints both := together from circuit

/-- The circuit as built, with both levers off, is at rest. -/
theorem circuit_quiescent : circuit.Quiescent := by circuit_decide

assert_standard_axioms circuit_quiescent

/-- The level at rest for each combination of the inputs: the level as built when both levers
are off, and otherwise the level the first round reaches for that combination. -/
def settled : Bool → Bool → Level
  | false, false => circuit
  | true, false => rules.runSchedule (schedule.take 14) circuit
  | true, true => rules.runSchedule (schedule.take 28) circuit
  | false, true => rules.runSchedule (schedule.take 42) circuit

/-- **Both levers off.** From then on the lamp is dark for ever. -/
theorem row_00 (n : ℕ) :
    inputs circuit = [leverState false, leverState false] ∧
      output (rules.steps n circuit) = expected false false ∧
      (rules.steps n circuit).overflow = false := by
  rw [rules.steps_of_quiescent circuit_quiescent]
  simp only [output, Level.blockAt_advance, inputs, Level.overflow_advance]
  circuit_decide

assert_standard_axioms row_00

/-- **A on, B off.** From then on the lamp is lit for ever. -/
theorem row_10 (n : ℕ) :
    inputs (rules.runSchedule (schedule.take 14) circuit) =
        [leverState true, leverState false] ∧
      output (rules.steps n (rules.runSchedule (schedule.take 14) circuit)) =
        expected true false ∧
      (rules.steps n (rules.runSchedule (schedule.take 14) circuit)).overflow = false := by
  rw [state_run_14, rules.steps_of_quiescent (by circuit_decide)]
  simp only [output, Level.blockAt_advance, inputs, Level.overflow_advance]
  circuit_decide

assert_standard_axioms row_10

/-- **A on, B on.** From then on the lamp is dark for ever. -/
theorem row_11 (n : ℕ) :
    inputs (rules.runSchedule (schedule.take 28) circuit) =
        [leverState true, leverState true] ∧
      output (rules.steps n (rules.runSchedule (schedule.take 28) circuit)) =
        expected true true ∧
      (rules.steps n (rules.runSchedule (schedule.take 28) circuit)).overflow = false := by
  rw [state_run_28, rules.steps_of_quiescent (by circuit_decide)]
  simp only [output, Level.blockAt_advance, inputs, Level.overflow_advance]
  circuit_decide

assert_standard_axioms row_11

/-- **A off, B on.** From then on the lamp is lit for ever. -/
theorem row_01 (n : ℕ) :
    inputs (rules.runSchedule (schedule.take 42) circuit) =
        [leverState false, leverState true] ∧
      output (rules.steps n (rules.runSchedule (schedule.take 42) circuit)) =
        expected false true ∧
      (rules.steps n (rules.runSchedule (schedule.take 42) circuit)).overflow = false := by
  rw [state_run_42, rules.steps_of_quiescent (by circuit_decide)]
  simp only [output, Level.blockAt_advance, inputs, Level.overflow_advance]
  circuit_decide

assert_standard_axioms row_01

/-- **The truth table.** For every combination of the inputs, the level at rest for it has the
levers in that state, and however long it is left alone the lamp is lit exactly when one lever
is on and the other is off, and the model stays within its bounds. -/
theorem truth_table (a b : Bool) (n : ℕ) :
    inputs (settled a b) = [leverState a, leverState b] ∧
      output (rules.steps n (settled a b)) = expected a b ∧
      (rules.steps n (settled a b)).overflow = false := by
  cases a <;> cases b <;> simp only [settled]
  exacts [row_00 n, row_01 n, row_10 n, row_11 n]

assert_standard_axioms truth_table

/-- The lamp over the four switches of one round: lit in the game tick of the first lever;
dark from the twelfth game tick of the second; lit from the tenth game tick after one of the
two goes off; dark from the fourth game tick after the last goes off. -/
def roundTrace : List (Option Bool) :=
  List.replicate 14 (some true) ++
    (List.replicate 11 (some true) ++ List.replicate 3 (some false)) ++
    (List.replicate 9 (some false) ++ List.replicate 5 (some true)) ++
    (List.replicate 3 (some true) ++ List.replicate 11 (some false))

/-- **The two rounds, game tick by game tick.** Whether the lamp is lit after each of the 112
game ticks: the same trace in both orders of the levers. -/
theorem round :
    after lit schedule circuit (List.range' 1 112) = roundTrace ++ roundTrace ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [show List.range' 1 112 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
    42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87,
    88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108,
    109, 110, 111, 112] from by decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 112
  rw [state_run]
  circuit_decide

assert_standard_axioms round

/-- **Back to the start.** After each round the blocks are those the circuit was built with
and the level is at rest. -/
theorem back_to_start :
    (rules.runSchedule (schedule.take 56) circuit).world = circuit.world ∧
      (rules.runSchedule (schedule.take 56) circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [state_run_56, state_run]
  circuit_decide

assert_standard_axioms back_to_start

/-- **The order of the levers does not matter.** The second round reaches, for each
combination of the inputs, the blocks of the first round, and is at rest there. -/
theorem orders_agree :
    (rules.runSchedule (schedule.take 70) circuit).world = (settled false true).world ∧
      (rules.runSchedule (schedule.take 70) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 84) circuit).world = (settled true true).world ∧
      (rules.runSchedule (schedule.take 84) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 98) circuit).world = (settled true false).world ∧
      (rules.runSchedule (schedule.take 98) circuit).Quiescent := by
  simp only [settled]
  rw [state_run_70, state_run_84, state_run_98, state_run_14, state_run_28, state_run_42]
  circuit_decide

assert_standard_axioms orders_agree

/-- **Both levers in the same game tick: a pulse of eleven game ticks.** Both levers are
switched on before game tick 1: the lamp is lit after the game ticks 1 to 11 and dark from game
tick 12 on, and after game tick 14 the level is at rest with the blocks that one lever at a
time reaches for 11. Both are switched off before game tick 15: the lamp stays dark, and after
game tick 28 the blocks are those the circuit was built with. -/
theorem both_at_once :
    after lit together circuit (List.range' 1 28) =
        List.replicate 11 (some true) ++ List.replicate 17 (some false) ∧
      (rules.runSchedule (together.take 14) circuit).world = (settled true true).world ∧
      (rules.runSchedule (together.take 14) circuit).Quiescent ∧
      (rules.runSchedule together circuit).world = circuit.world ∧
      (rules.runSchedule together circuit).Quiescent ∧
      (rules.runSchedule together circuit).overflow = false := by
  rw [show List.range' 1 28 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28] from by decide]
  simp only [after, List.map_cons, List.map_nil, settled]
  rw_runs both 1 28
  rw [both_run, state_run_28]
  circuit_decide

assert_standard_axioms both_at_once

end Redstone.Theorems.Logic.PistonXor
