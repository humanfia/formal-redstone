import RedstoneProps.FacingHoppersBounceItem
import RedstoneProps.ShiftInvarianceWithHoppers

/-!
# Two hoppers that face each other: the item goes back and forth for ever

`Bounce.lean` has the two hoppers that pass one item back and forth, a run of 30 game ticks
and a cycle certificate: the 14 game ticks from game tick 15 to game tick 29 take the level to
itself, moved on in time by 14 game ticks, the time stamps of the two hoppers included. A
certificate is one period.

Here the clock is proved to run **for ever**. The level is of the class
`ShiftInvariant.Depot` (two hoppers and air), for which a game tick commutes with the time
shift that moves the time stamps of the hoppers
(`formal/RedstoneProps/RedstoneProps/ShiftInvarianceWithHoppers.lean`). So the level `n` game ticks
after game tick 15 is the level after game tick `15 + n % 14` of the run that was evaluated, moved
on in time by the whole periods (`level_for_ever`), for every `n`.

What follows for every `n`, counted from game tick 15:

* `counts_for_ever`: the item is in the right hopper while `n % 14 < 7` and in the left hopper
  otherwise: **one hop every 7 game ticks, for ever**.
* `overflow_for_ever`: the level never reaches a bound of the model.
* `blocks_for_ever`: the two hoppers stay as they are (they are never locked).

The statements are about the whole level: it is the level of the evaluated run moved on in
time by `Level.shiftStamped`, that is, the game time, the clock of the day if it runs, and the
time stamps of the hoppers are `(n / 14) * 14` later, and everything else, the random number
generator included, is the same.
-/

set_option Elab.async false

namespace Redstone.Theorems.Hopper.ForeverBounce

open Bounce

/-- The level after game tick 15 is of the class for which a game tick commutes with the time
shift: two hoppers with their block entities, air, nothing scheduled, no entity. -/
theorem depot : ShiftInvariant.Depot (rules.runSchedule (schedule.take 15) circuit) := by
  rw [state_run_15]
  exact ShiftInvariant.Depot.of_depot (by circuit_decide)

assert_standard_axioms depot

/-- **The level for ever.** `n` game ticks after game tick 15 the level is the level after game
tick `15 + n % 14` of the run, moved on in time by the whole periods
(`Level.shiftStamped`): the game time, the clock of the day if it runs, and the time stamps of
the two hoppers are `(n / 14) * 14` later, and nothing else differs. -/
theorem level_for_ever (n : ℕ) :
    rules.steps n (rules.runSchedule (schedule.take 15) circuit) =
      (rules.runSchedule (schedule.take (15 + n % 14)) circuit).shiftStamped ((n / 14) * 14)
        ((n / 14) * 0) :=
  ShiftInvariant.Depot.steps_cycleStamped_take cycle depot (by decide) (by circuit_decide) n

assert_standard_axioms level_for_ever

/-- The counts of the two hoppers do not depend on the time stamps. -/
theorem counts_shiftStamped (l : Level) (dt dc : ℕ) :
    counts (l.shiftStamped dt dc) = counts l := by
  unfold counts count
  rw [ShiftInvariant.containerItems_shiftStamped, ShiftInvariant.containerItems_shiftStamped]

assert_standard_axioms counts_shiftStamped

/-- One period, game tick by game tick: where the item is after the game ticks 15 to 28, and
that no bound of the model is reached. -/
theorem period (i : ℕ) (hi : i < 14) :
    counts (rules.runSchedule (schedule.take (15 + i)) circuit) =
        some (if i < 7 then (0, 1) else (1, 0)) ∧
      (rules.runSchedule (schedule.take (15 + i)) circuit).overflow = false := by
  interval_cases i
  · change counts (rules.runSchedule (schedule.take 15) circuit) = _ ∧
      (rules.runSchedule (schedule.take 15) circuit).overflow = false
    rw [state_run_15]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 16) circuit) = _ ∧
      (rules.runSchedule (schedule.take 16) circuit).overflow = false
    rw [state_run_16]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 17) circuit) = _ ∧
      (rules.runSchedule (schedule.take 17) circuit).overflow = false
    rw [state_run_17]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 18) circuit) = _ ∧
      (rules.runSchedule (schedule.take 18) circuit).overflow = false
    rw [state_run_18]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 19) circuit) = _ ∧
      (rules.runSchedule (schedule.take 19) circuit).overflow = false
    rw [state_run_19]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 20) circuit) = _ ∧
      (rules.runSchedule (schedule.take 20) circuit).overflow = false
    rw [state_run_20]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 21) circuit) = _ ∧
      (rules.runSchedule (schedule.take 21) circuit).overflow = false
    rw [state_run_21]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 22) circuit) = _ ∧
      (rules.runSchedule (schedule.take 22) circuit).overflow = false
    rw [state_run_22]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 23) circuit) = _ ∧
      (rules.runSchedule (schedule.take 23) circuit).overflow = false
    rw [state_run_23]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 24) circuit) = _ ∧
      (rules.runSchedule (schedule.take 24) circuit).overflow = false
    rw [state_run_24]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 25) circuit) = _ ∧
      (rules.runSchedule (schedule.take 25) circuit).overflow = false
    rw [state_run_25]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 26) circuit) = _ ∧
      (rules.runSchedule (schedule.take 26) circuit).overflow = false
    rw [state_run_26]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 27) circuit) = _ ∧
      (rules.runSchedule (schedule.take 27) circuit).overflow = false
    rw [state_run_27]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 28) circuit) = _ ∧
      (rules.runSchedule (schedule.take 28) circuit).overflow = false
    rw [state_run_28]
    circuit_decide

assert_standard_axioms period

/-- **The item changes sides every 7 game ticks, for ever.** `n` game ticks after game tick 15
it is in the right hopper if `n % 14 < 7`, and in the left hopper otherwise. -/
theorem counts_for_ever (n : ℕ) :
    counts (rules.steps n (rules.runSchedule (schedule.take 15) circuit)) =
      some (if n % 14 < 7 then (0, 1) else (1, 0)) := by
  rw [level_for_ever, counts_shiftStamped]
  exact (period (n % 14) (Nat.mod_lt n (by decide))).1

assert_standard_axioms counts_for_ever

/-- **The clock never reaches a bound of the model.** -/
theorem overflow_for_ever (n : ℕ) :
    (rules.steps n (rules.runSchedule (schedule.take 15) circuit)).overflow = false := by
  rw [level_for_ever, Level.overflow_shiftStamped]
  exact (period (n % 14) (Nat.mod_lt n (by decide))).2

assert_standard_axioms overflow_for_ever

/-- **The two hoppers stay as they are for ever**: enabled, facing each other. -/
theorem blocks_for_ever (n : ℕ) :
    (rules.steps n (rules.runSchedule (schedule.take 15) circuit)).blockAt left =
        .hopper ⟨true, .east⟩ ∧
      (rules.steps n (rules.runSchedule (schedule.take 15) circuit)).blockAt right =
        .hopper ⟨true, .west⟩ := by
  rw [ShiftInvariant.Depot.blockAt_steps depot, ShiftInvariant.Depot.blockAt_steps depot,
    state_run_15]
  circuit_decide

assert_standard_axioms blocks_for_ever

end Redstone.Theorems.Hopper.ForeverBounce
