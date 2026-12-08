import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# AND gate with a piston

A signal passes through a solid block and not through air. The input `B` is a lever on a stone
block; a repeater reads that block and points at a gap, and behind the gap stands a redstone
lamp. The input `A` is a lever on a stone block next to a sticky piston, which pushes a stone
block into the gap. The lamp is lit exactly when the repeater is on and the block is in the
gap: when both levers are on.

```
y = 1, seen from above, x to the right          y = 2
z = -2:  .  #  v  .                             .  A  .  .
z = -1:  .  .  S  .                             .  .  .  .
z =  0:  #  >  g  O                             B  .  .  .
     x = 0 … 3                                  x = 0 … 3

#: stone, with a lever on top (A, B)    v: sticky piston facing south    S: the stone block it
moves    >: repeater, delay 1, pointing east (on a stone block)    g: the gap    O: the lamp
```

This is the usual way to gate a line with a piston; the layout itself (lever, repeater, gap and
lamp in a row, the piston from the side) is this file's own.

What is proved, about the real rules of the model:

* `circuit_quiescent`: the level as built, with both levers off, is at rest.
* `truth_table`: for every combination of the inputs there is a level at rest (`settled`) with
  the levers in that state, in which the lamp is lit exactly when both levers are on, for ever,
  with the model within its bounds.
* `round` and `reverse_round`: what is seen after every game tick of two rounds in which one
  lever at a time is switched, eight game ticks apart, in the two orders: whether the lamp is
  lit and whether the stone block is in the gap. With `B` on, switching `A` on lights the lamp
  in the third game tick (the block arrives after two game ticks and the lamp lights at once);
  switching `A` off takes the block away at once, and the lamp goes dark four game ticks later,
  in the fifth game tick, which is the delay of a lamp. With `A` on, the lamp follows `B`
  through the repeater: on in the second game tick, off in the sixth.
* `back_to_start`, `reverse_agrees`: both rounds end with the blocks the circuit was built
  with, and reach the same blocks for each combination of the inputs.

Not proved: both levers switched in one game tick, and a lever switched while the piston is
moving.

The level is loaded raw with both levers off and the piston retracted.
-/

set_option Elab.async false

namespace Redstone.Theorems.Logic.PistonAnd

open Redstone.Theorems.Pulse

/-- The input `A`: the lever on the block next to the piston. -/
def leverA : Pos := ⟨1, 2, -2⟩

/-- The input `B`: the lever on the block behind the repeater. -/
def leverB : Pos := ⟨0, 2, 0⟩

/-- The gap between the repeater and the lamp. -/
def gap : Pos := ⟨2, 1, 0⟩

/-- The output: the redstone lamp. -/
def out : Pos := ⟨3, 1, 0⟩

/-- The lever at `leverA`, on or off. -/
def leverAState (on : Bool) : Block := .lever ⟨.floor, .north, on⟩

/-- The lever at `leverB`, on or off. -/
def leverBState (on : Bool) : Block := .lever ⟨.floor, .north, on⟩

/-- The gate with both levers off: the piston is retracted and the gap is empty. -/
def circuit : Level :=
  .ofCells [
    (⟨1, 0, 0⟩, .plain .stone),
    (⟨1, 1, -2⟩, .plain .stone),
    (⟨2, 1, -2⟩, blk% "minecraft:sticky_piston[extended=false,facing=south]"),
    (⟨2, 1, -1⟩, .plain .stone),
    (⟨0, 1, 0⟩, .plain .stone),
    (⟨1, 1, 0⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
    (⟨3, 1, 0⟩, blk% "minecraft:redstone_lamp[lit=false]"),
    (⟨1, 2, -2⟩, blk% "minecraft:lever[face=floor,facing=north,powered=false]"),
    (⟨0, 2, 0⟩, blk% "minecraft:lever[face=floor,facing=north,powered=false]")]

/-- The output: the block at `out`, which is the lamp, lit or not. -/
def output (l : Level) : Block := l.blockAt out

/-- AND: the state of the lamp for the inputs `a` and `b`. -/
def expected (a b : Bool) : Block := .redstoneLamp ⟨a && b⟩

/-- The states of the levers, in the order A, B. -/
def inputs (l : Level) : List Block := l.blocksAt [leverA, leverB]

/-- What the traces show: is the lamp lit, and is the stone block in the gap; `none` if the
lamp is not there, so that a dark lamp is never read off a missing one. -/
def observe (l : Level) : Option (Bool × Bool) :=
  match l.blockAt out with
  | .redstoneLamp s => some (s.lit, decide (l.blockAt gap = .plain .stone))
  | _ => none

/-- One lever at a time, eight game ticks apart: the inputs go from 00 through 10, 11 and 01
back to 00. -/
def schedule : Schedule :=
  .first [.use leverA .up] 8 ++ Schedule.first [.use leverB .up] 8 ++
    Schedule.first [.use leverA .up] 8 ++ Schedule.first [.use leverB .up] 8

/-- The same round the other way: the inputs go from 00 through 01, 11 and 10 back to 00. -/
def reverse : Schedule :=
  .first [.use leverB .up] 8 ++ Schedule.first [.use leverA .up] 8 ++
    Schedule.first [.use leverB .up] 8 ++ Schedule.first [.use leverA .up] 8

checkpoints state := schedule from circuit

checkpoints back := reverse from circuit

/-- The circuit as built, with both levers off, is at rest. -/
theorem circuit_quiescent : circuit.Quiescent := by circuit_decide

assert_standard_axioms circuit_quiescent

/-- The level at rest for each combination of the inputs: the level as built when both levers
are off, and otherwise the level the first round reaches for that combination. -/
def settled : Bool → Bool → Level
  | false, false => circuit
  | false, true => rules.runSchedule (schedule.take 24) circuit
  | true, false => rules.runSchedule (schedule.take 8) circuit
  | true, true => rules.runSchedule (schedule.take 16) circuit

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
    inputs (rules.runSchedule (schedule.take 24) circuit) = [leverAState false, leverBState true] ∧
      output (rules.steps n (rules.runSchedule (schedule.take 24) circuit)) = expected false true ∧
      (rules.steps n (rules.runSchedule (schedule.take 24) circuit)).overflow = false := by
  rw [state_run_24, rules.steps_of_quiescent (by circuit_decide)]
  simp only [output, Level.blockAt_advance, inputs, Level.overflow_advance]
  circuit_decide

assert_standard_axioms row_01

/-- **A on, B off.** The levers are in this state, and from then on the output is
`expected true false` for ever. -/
theorem row_10 (n : ℕ) :
    inputs (rules.runSchedule (schedule.take 8) circuit) = [leverAState true, leverBState false] ∧
      output (rules.steps n (rules.runSchedule (schedule.take 8) circuit)) = expected true false ∧
      (rules.steps n (rules.runSchedule (schedule.take 8) circuit)).overflow = false := by
  rw [state_run_8, rules.steps_of_quiescent (by circuit_decide)]
  simp only [output, Level.blockAt_advance, inputs, Level.overflow_advance]
  circuit_decide

assert_standard_axioms row_10

/-- **A on, B on.** The levers are in this state, and from then on the output is
`expected true true` for ever. -/
theorem row_11 (n : ℕ) :
    inputs (rules.runSchedule (schedule.take 16) circuit) = [leverAState true, leverBState true] ∧
      output (rules.steps n (rules.runSchedule (schedule.take 16) circuit)) = expected true true ∧
      (rules.steps n (rules.runSchedule (schedule.take 16) circuit)).overflow = false := by
  rw [state_run_16, rules.steps_of_quiescent (by circuit_decide)]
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

/-- **The first round, game tick by game tick**: is the lamp lit, and is the stone block in the
gap, after each of the 32 game ticks. `A` is switched on before game tick 1, `B` on before game
tick 9, `A` off before game tick 17 and `B` off before game tick 25. -/
theorem round :
    after observe schedule circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
      19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] =
        [some (false, false), some (false, false)] ++ List.replicate 7 (some (false, true)) ++
          List.replicate 7 (some (true, true)) ++ List.replicate 4 (some (true, false)) ++
          List.replicate 12 (some (false, false)) ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 32
  rw [state_run]
  circuit_decide

assert_standard_axioms round

/-- **The round in the other order, game tick by game tick.** `B` is switched on before game
tick 1, `A` on before game tick 9, `B` off before game tick 17 and `A` off before game
tick 25. -/
theorem reverse_round :
    after observe reverse circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
      19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] =
        List.replicate 10 (some (false, false)) ++ List.replicate 11 (some (true, true)) ++
          List.replicate 3 (some (false, true)) ++ List.replicate 8 (some (false, false)) ∧
      (rules.runSchedule reverse circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs back 1 32
  rw [back_run]
  circuit_decide

assert_standard_axioms reverse_round

/-- **Back to the start.** After the whole round the blocks are those the circuit was built with
and the level is at rest. -/
theorem back_to_start :
    (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [state_run]
  circuit_decide

assert_standard_axioms back_to_start

/-- **The order of the levers does not matter.** The reverse round reaches, for each combination
of the inputs, the very blocks the first round reaches, and ends with the blocks the circuit was
built with; and it is at rest there. -/
theorem reverse_agrees :
    (rules.runSchedule (reverse.take 8) circuit).world =
        (rules.runSchedule (schedule.take 24) circuit).world ∧
      (rules.runSchedule (reverse.take 16) circuit).world =
        (rules.runSchedule (schedule.take 16) circuit).world ∧
      (rules.runSchedule (reverse.take 24) circuit).world =
        (rules.runSchedule (schedule.take 8) circuit).world ∧
      (rules.runSchedule (reverse.take 32) circuit).world = circuit.world ∧
      (rules.runSchedule (reverse.take 8) circuit).Quiescent ∧
      (rules.runSchedule (reverse.take 16) circuit).Quiescent ∧
      (rules.runSchedule (reverse.take 24) circuit).Quiescent ∧
      (rules.runSchedule (reverse.take 32) circuit).Quiescent := by
  rw [back_run_8, back_run_16, back_run_24, back_run_32, state_run_8, state_run_16, state_run_24]
  circuit_decide

assert_standard_axioms reverse_agrees

end Redstone.Theorems.Logic.PistonAnd
