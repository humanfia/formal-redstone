import RedstoneProps.AndGateTruthTable
import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# The AND gate with both levers switched in the same game tick

The gate of `formal/RedstoneProps/RedstoneProps/AndGateTruthTable.lean`, whose theorems switch one
lever at a time. Here two levers are used before the same game tick: both on, both off, and one on
while the other goes off. An input of the model is one use of one lever, so "the same game tick"
means two inputs, one after the other, before one game tick; the run is made in both orders of the
two inputs.

The run, 8 game ticks for each step, from the level as built (both levers off):

| step | before game tick | levers used | inputs after |
|---|---|---|---|
| 1 | 1 | A and B | 1 1 |
| 2 | 9 | A and B | 0 0 |
| 3 | 17 | A | 1 0 |
| 4 | 25 | A and B | 0 1 |
| 5 | 33 | A and B | 1 0 |
| 6 | 41 | A | 0 0 |

What is proved, about the real rules of the model:

* `trace`: whether the output torch is lit after each of the 48 game ticks.
  Both levers on light the torch in the fourth game tick, as one lever does when the other
  is already on; both off put it out in the fourth game tick. In the two swaps (one lever on,
  the other off, in the same game tick) the torch stays out throughout: the AND gate has no
  glitch there.
* `settles`: after each step the level is at rest, and its blocks are those the gate reaches for
  the same inputs when the levers are switched one at a time (`And.settled`, the levels of the
  truth table there).
* `order_irrelevant`: with the two levers of a step used in the other order (B, then A), the
  output is the same after every game tick, and the run ends in the same blocks.

Not proved: two levers used in *different* game ticks that are closer together than the gate
needs to settle.
-/

set_option Elab.async false

namespace Redstone.Theorems.Logic.SimultaneousAnd

open Redstone.Theorems.Pulse

/-- The level of the gate, with both levers off. -/
def circuit : Level := And.circuit

/-- Is the output torch lit? -/
def lit (l : Level) : Option Bool := torchLit l And.out

/-- Both levers, `A` first. -/
def both : List Input := [.use And.leverA .up, .use And.leverB .up]

/-- Both levers, `B` first. -/
def bothBA : List Input := [.use And.leverB .up, .use And.leverA .up]

/-- Six steps of 8 game ticks: both on, both off, `A` on, both (a swap), both (a swap back),
`A` off. -/
def schedule : Schedule :=
  .first both 8 ++ Schedule.first both 8 ++ Schedule.first [.use And.leverA .up] 8 ++
    Schedule.first both 8 ++ Schedule.first both 8 ++ Schedule.first [.use And.leverA .up] 8

/-- The same run with the two levers of a step used in the other order. -/
def scheduleBA : Schedule :=
  .first bothBA 8 ++ Schedule.first bothBA 8 ++ Schedule.first [.use And.leverA .up] 8 ++
    Schedule.first bothBA 8 ++ Schedule.first bothBA 8 ++ Schedule.first [.use And.leverA .up] 8

checkpoints state := schedule from circuit

checkpoints other := scheduleBA from circuit

/-- **The run, game tick by game tick**: whether the output torch is lit after each of the 48
game ticks. -/
theorem trace :
    after lit schedule circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
      20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42,
      43, 44, 45, 46, 47, 48] =
        List.replicate 3 (some false) ++ List.replicate 8 (some true) ++
          List.replicate 37 (some false) ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 48
  rw [state_run]
  circuit_decide

assert_standard_axioms trace

/-- **After each step the gate is where one lever at a time takes it.** The level is at rest,
and its blocks are those of the truth table of `And.lean` for the same inputs. -/
theorem settles :
    (rules.runSchedule (schedule.take 8) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 8) circuit).world = (And.settled true true).world ∧
      (rules.runSchedule (schedule.take 16) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 16) circuit).world = (And.settled false false).world ∧
      (rules.runSchedule (schedule.take 24) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 24) circuit).world = (And.settled true false).world ∧
      (rules.runSchedule (schedule.take 32) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 32) circuit).world = (And.settled false true).world ∧
      (rules.runSchedule (schedule.take 40) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 40) circuit).world = (And.settled true false).world ∧
      (rules.runSchedule (schedule.take 48) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 48) circuit).world = (And.settled false false).world := by
  simp only [And.settled]
  rw [state_run_8, state_run_16, state_run_24, state_run_32, state_run_40,
    state_run_48, And.state_run_10, And.state_run_5, And.state_run_15]
  circuit_decide

assert_standard_axioms settles

/-- **The order of the two inputs of one game tick does not matter here.** With `B` used before
`A` in every step that uses both, the output torch is lit after the same game ticks, and the
run ends in the same blocks. -/
theorem order_irrelevant :
    after lit scheduleBA circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
      19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
      42, 43, 44, 45, 46, 47, 48] = after lit schedule circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
      12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
      35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] ∧
      (rules.runSchedule scheduleBA circuit).world = (rules.runSchedule schedule circuit).world ∧
      (rules.runSchedule scheduleBA circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 48
  rw_runs other 1 48
  rw [state_run, other_run]
  circuit_decide

assert_standard_axioms order_irrelevant

end Redstone.Theorems.Logic.SimultaneousAnd
