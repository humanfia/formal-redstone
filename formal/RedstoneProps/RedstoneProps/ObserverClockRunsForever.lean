import RedstoneProps.ObserverClockAlternates
import RedstoneProps.ShiftInvariance

/-!
# The observer clock runs for ever

`formal/RedstoneProps/RedstoneProps/ObserverClockAlternates.lean` has the circuit (two observers
that look at each other), its first fourteen game ticks, and a cycle certificate: six game ticks
take the level after game tick 8 to itself, moved on in time. This file adds what the certificate
alone does not say.

**The clock runs for ever** (`runs_for_ever`): for every number `n` of game ticks after game
tick 8, the two observers are on or off as they are after game tick `8 + n % 6` of the run,
which `Clock.pulses_alternate` lists: the first observer is on for the first two game ticks of
every period, the second for the next two, neither for the last two; and the model reaches no
bound.

It follows from the certificate because a game tick commutes with the time shift on the
levels of this clock (`ShiftInvariant.step_shift` in
`formal/RedstoneProps/RedstoneProps/ShiftInvariance.lean`): observers are in the class that theorem
is about (`calm`).
-/

set_option Elab.async false

namespace Redstone.Theorems.Observer.ForeverClock

open Clock

/-- `lit` reads the blocks, which the time shift leaves alone. -/
theorem lit_shift (l : Level) (dt dc : ℕ) : lit (l.shift dt dc) = lit l := rfl

assert_standard_axioms lit_shift

/-- The level the certificate `cycle` starts from is in the class of levels on which a game
tick commutes with the time shift. -/
theorem calm : ShiftInvariant.Calm (rules.runSchedule (schedule.take 8) circuit) := by
  rw [state_run_8]
  exact ShiftInvariant.Calm.of_calm (by circuit_decide)

assert_standard_axioms calm

/-- **The clock runs for ever.** For every `n`, the two observers `n` game ticks after game
tick 8 are on or off as they are after game tick `8 + n % 6` of the run; and the model reaches
no bound. -/
theorem runs_for_ever (n : ℕ) :
    lit (rules.steps n (rules.runSchedule (schedule.take 8) circuit)) =
        lit (rules.runSchedule (schedule.take (8 + n % 6)) circuit) ∧
      (rules.steps n (rules.runSchedule (schedule.take 8) circuit)).overflow = false := by
  rw [ShiftInvariant.steps_cycle_take cycle calm (by decide) (by circuit_decide) n,
    lit_shift, Level.overflow_shift]
  refine ⟨rfl, ?_⟩
  have hn : n % 6 < 6 := Nat.mod_lt _ (by decide)
  generalize n % 6 = i at hn
  interval_cases i
  · exact (congrArg Level.overflow state_run_8).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_9).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_10).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_11).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_12).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_13).trans (by circuit_decide)

assert_standard_axioms runs_for_ever

end Redstone.Theorems.Observer.ForeverClock
