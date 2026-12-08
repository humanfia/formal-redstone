import RedstoneProps.FourRepeaterClockCycles
import RedstoneProps.ShiftInvariance

/-!
# The four-repeater clock runs for ever

`formal/RedstoneProps/RedstoneProps/FourRepeaterClockCycles.lean`, one of the worked examples of the
proof method, has the circuit (four repeaters in a ring, joined by four corners of redstone dust),
its first eighteen game ticks, and a cycle certificate: eight game ticks take the level after game
tick 10 to itself, moved on in time. This file adds what the certificate alone does not say.

**The clock runs for ever** (`runs_for_ever`): for every number `n` of game ticks after game
tick 10, the four repeaters are on or off as they are after game tick `10 + n % 8` of the run;
and the model reaches no bound.

It follows from the certificate because a game tick commutes with the time shift on the
levels of this clock (`ShiftInvariant.step_shift` in
`formal/RedstoneProps/RedstoneProps/ShiftInvariance.lean`): stone, redstone dust and repeaters are
all in the class that theorem is about (`calm`).
-/

set_option Elab.async false

namespace Redstone.Theorems.Clock.ForeverRepeaterClock

open Basics.RepeaterClock

/-- `lit` reads the blocks, which the time shift leaves alone. -/
theorem lit_shift (l : Level) (dt dc : ℕ) : lit (l.shift dt dc) = lit l := rfl

assert_standard_axioms lit_shift

/-- The level the certificate `cycle` starts from is in the class of levels on which a game
tick commutes with the time shift. -/
theorem calm : ShiftInvariant.Calm (rules.runSchedule (schedule.take 10) circuit) := by
  rw [state_run_10]
  exact ShiftInvariant.Calm.of_calm (by circuit_decide)

assert_standard_axioms calm

/-- **The clock runs for ever.** For every `n`, the four repeaters `n` game ticks after game
tick 10 are on or off as they are after game tick `10 + n % 8` of the run; and the model
reaches no bound. -/
theorem runs_for_ever (n : ℕ) :
    lit (rules.steps n (rules.runSchedule (schedule.take 10) circuit)) =
        lit (rules.runSchedule (schedule.take (10 + n % 8)) circuit) ∧
      (rules.steps n (rules.runSchedule (schedule.take 10) circuit)).overflow = false := by
  rw [ShiftInvariant.steps_cycle_take cycle calm (by decide) (by circuit_decide) n,
    lit_shift, Level.overflow_shift]
  refine ⟨rfl, ?_⟩
  have hn : n % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize n % 8 = i at hn
  interval_cases i
  · exact (congrArg Level.overflow state_run_10).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_11).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_12).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_13).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_14).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_15).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_16).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_17).trans (by circuit_decide)

assert_standard_axioms runs_for_ever

end Redstone.Theorems.Clock.ForeverRepeaterClock
