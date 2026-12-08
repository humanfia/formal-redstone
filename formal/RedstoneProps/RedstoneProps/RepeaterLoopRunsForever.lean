import RedstoneProps.RepeaterLoopAlternates
import RedstoneProps.ShiftInvariance

/-!
# The two-repeater loop runs for ever

`formal/RedstoneProps/RedstoneProps/RepeaterLoopAlternates.lean` has the circuit (two repeaters side
by side, with two pieces of redstone dust at each end), for the delays 1-1 and 4-4, the first game
ticks of both, and a cycle certificate for each: four game ticks take the level after game tick 7 to
itself, and sixteen game ticks the level after game tick 24 of the slow loop, moved on in
time. This file adds what the certificates alone do not say.

**Both loops run for ever** (`runs_for_ever`, `slow_runs_for_ever`): for every number `n` of
game ticks after the game tick the certificate starts from, the two repeaters and the power
of the four pieces of dust are as they are after game tick `7 + n % 4` of the run (delays 1
and 1) or `24 + n % 16` of the run (delays 4 and 4); and the model reaches no bound.

It follows from the certificate because a game tick commutes with the time shift on the
levels of this clock (`ShiftInvariant.step_shift` in
`formal/RedstoneProps/RedstoneProps/ShiftInvariance.lean`): stone, redstone dust and repeaters are
all in the class that theorem is about (`calm`, `slow_calm`).
-/

set_option Elab.async false

namespace Redstone.Theorems.Clock.ForeverRepeaterLoop

open RepeaterLoop

/-- `look` reads the blocks, which the time shift leaves alone. -/
theorem look_shift (l : Level) (dt dc : ℕ) : look (l.shift dt dc) = look l := rfl

assert_standard_axioms look_shift

/-- The level the certificate `cycle` starts from is in the class of levels on which a game
tick commutes with the time shift. -/
theorem calm : ShiftInvariant.Calm (rules.runSchedule (schedule.take 7) circuit) := by
  rw [state_run_7]
  exact ShiftInvariant.Calm.of_calm (by circuit_decide)

assert_standard_axioms calm

/-- **The loop with delays 1 and 1 runs for ever.** For every `n`, the two repeaters and the
power of the dust `n` game ticks after game tick 7 are as they are after game tick `7 + n % 4`
of the run; and the model reaches no bound. -/
theorem runs_for_ever (n : ℕ) :
    look (rules.steps n (rules.runSchedule (schedule.take 7) circuit)) =
        look (rules.runSchedule (schedule.take (7 + n % 4)) circuit) ∧
      (rules.steps n (rules.runSchedule (schedule.take 7) circuit)).overflow = false := by
  rw [ShiftInvariant.steps_cycle_take cycle calm (by decide) (by circuit_decide) n,
    look_shift, Level.overflow_shift]
  refine ⟨rfl, ?_⟩
  have hn : n % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize n % 4 = i at hn
  interval_cases i
  · exact (congrArg Level.overflow state_run_7).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_8).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_9).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_10).trans (by circuit_decide)

assert_standard_axioms runs_for_ever

/-- The level the certificate `slow_cycle` starts from is in the class of levels on which a game
tick commutes with the time shift. -/
theorem slow_calm : ShiftInvariant.Calm (rules.runSchedule (slowSchedule.take 24) slow) := by
  rw [sstate_run_24]
  exact ShiftInvariant.Calm.of_calm (by circuit_decide)

assert_standard_axioms slow_calm

/-- **The loop with delays 4 and 4 runs for ever.** For every `n`, the two repeaters and the
power of the dust `n` game ticks after game tick 24 are as they are after game tick
`24 + n % 16` of the run; and the model reaches no bound. -/
theorem slow_runs_for_ever (n : ℕ) :
    look (rules.steps n (rules.runSchedule (slowSchedule.take 24) slow)) =
        look (rules.runSchedule (slowSchedule.take (24 + n % 16)) slow) ∧
      (rules.steps n (rules.runSchedule (slowSchedule.take 24) slow)).overflow = false := by
  rw [ShiftInvariant.steps_cycle_take slow_cycle slow_calm (by decide) (by circuit_decide) n,
    look_shift, Level.overflow_shift]
  refine ⟨rfl, ?_⟩
  have hn : n % 16 < 16 := Nat.mod_lt _ (by decide)
  generalize n % 16 = i at hn
  interval_cases i
  · exact (congrArg Level.overflow sstate_run_24).trans (by circuit_decide)
  · exact (congrArg Level.overflow sstate_run_25).trans (by circuit_decide)
  · exact (congrArg Level.overflow sstate_run_26).trans (by circuit_decide)
  · exact (congrArg Level.overflow sstate_run_27).trans (by circuit_decide)
  · exact (congrArg Level.overflow sstate_run_28).trans (by circuit_decide)
  · exact (congrArg Level.overflow sstate_run_29).trans (by circuit_decide)
  · exact (congrArg Level.overflow sstate_run_30).trans (by circuit_decide)
  · exact (congrArg Level.overflow sstate_run_31).trans (by circuit_decide)
  · exact (congrArg Level.overflow sstate_run_32).trans (by circuit_decide)
  · exact (congrArg Level.overflow sstate_run_33).trans (by circuit_decide)
  · exact (congrArg Level.overflow sstate_run_34).trans (by circuit_decide)
  · exact (congrArg Level.overflow sstate_run_35).trans (by circuit_decide)
  · exact (congrArg Level.overflow sstate_run_36).trans (by circuit_decide)
  · exact (congrArg Level.overflow sstate_run_37).trans (by circuit_decide)
  · exact (congrArg Level.overflow sstate_run_38).trans (by circuit_decide)
  · exact (congrArg Level.overflow sstate_run_39).trans (by circuit_decide)

assert_standard_axioms slow_runs_for_ever

end Redstone.Theorems.Clock.ForeverRepeaterLoop
