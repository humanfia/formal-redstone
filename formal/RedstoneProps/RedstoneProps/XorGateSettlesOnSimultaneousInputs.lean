import RedstoneProps.XorGateTruthTable
import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# The XOR gate with both levers switched in the same game tick

The gate of `formal/RedstoneProps/RedstoneProps/XorGateTruthTable.lean`, whose theorems switch one
lever at a time. Here two levers are used before the same game tick: both on, both off, and one on
while the other goes off. An input of the model is one use of one lever, so "the same game tick"
means two inputs, one after the other, before one game tick.

The run, 10 game ticks for each step, from the level as built (both levers off):

| step | before game tick | levers used | inputs after |
|---|---|---|---|
| 1 | 1 | A and B | 1 1 |
| 2 | 11 | A and B | 0 0 |
| 3 | 21 | A | 1 0 |
| 4 | 31 | A and B | 0 1 |
| 5 | 41 | A and B | 1 0 |
| 6 | 51 | A | 0 0 |

What is proved, about the real rules of the model:

* `trace`: whether the output torch is lit after each of the 60 game ticks.
  **Both levers on, from 00, make a pulse**: the output is 0 before and 0 after, but the
  torch is lit after the game ticks 4 and 5. The torch `N` (neither lever on) goes out in game
  tick 2 and the torch `C` (both levers on) is lit only in game tick 4, so for two game ticks the
  dust between them has no power and the output torch takes that for "exactly one lever on".
  Both levers off, from 11, make no pulse, and neither do the two swaps, in which the output is
  1 before and after and stays lit throughout.
* `settles`: after each step the level is at rest, and its blocks are those the gate reaches for
  the same inputs when the levers are switched one at a time (`Xor.settled`, the levels of the
  truth table there).

Whatever reads the output of this XOR gate sees one redstone tick of signal when both inputs
rise together. Not proved: two levers used in *different* game ticks that are closer together
than the gate needs to settle, and the run with the two levers of a step used in the other
order (`SimultaneousAnd.lean` has that for the AND gate).
-/

set_option Elab.async false

namespace Redstone.Theorems.Logic.SimultaneousXor

open Redstone.Theorems.Pulse

/-- The level of the gate, with both levers off. -/
def circuit : Level := Xor.circuit

/-- Is the output torch lit? -/
def lit (l : Level) : Option Bool := torchLit l Xor.out

/-- Both levers, `A` first. -/
def both : List Input := [.use Xor.leverA .up, .use Xor.leverB .up]

/-- Six steps of 10 game ticks: both on, both off, `A` on, both (a swap), both (a swap back),
`A` off. -/
def schedule : Schedule :=
  .first both 10 ++ Schedule.first both 10 ++ Schedule.first [.use Xor.leverA .up] 10 ++
    Schedule.first both 10 ++ Schedule.first both 10 ++ Schedule.first [.use Xor.leverA .up] 10

checkpoints state := schedule from circuit

/-- **The run, game tick by game tick**: whether the output torch is lit after each of the 60
game ticks. -/
theorem trace :
    after lit schedule circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
      20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42,
      43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] =
        List.replicate 3 (some false) ++ [some true, some true] ++
          List.replicate 18 (some false) ++ List.replicate 30 (some true) ++
          List.replicate 7 (some false) ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 60
  rw [state_run]
  circuit_decide

assert_standard_axioms trace

/-- **After each step the gate is where one lever at a time takes it.** The level is at rest,
and its blocks are those of the truth table of `Xor.lean` for the same inputs. -/
theorem settles :
    (rules.runSchedule (schedule.take 10) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 10) circuit).world = (Xor.settled true true).world ∧
      (rules.runSchedule (schedule.take 20) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 20) circuit).world = (Xor.settled false false).world ∧
      (rules.runSchedule (schedule.take 30) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 30) circuit).world = (Xor.settled true false).world ∧
      (rules.runSchedule (schedule.take 40) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 40) circuit).world = (Xor.settled false true).world ∧
      (rules.runSchedule (schedule.take 50) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 50) circuit).world = (Xor.settled true false).world ∧
      (rules.runSchedule (schedule.take 60) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 60) circuit).world = (Xor.settled false false).world := by
  simp only [Xor.settled]
  rw [state_run_10, state_run_20, state_run_30, state_run_40, state_run_50,
    state_run_60, Xor.state_run_14, Xor.state_run_7, Xor.state_run_21]
  circuit_decide

assert_standard_axioms settles

end Redstone.Theorems.Logic.SimultaneousXor
