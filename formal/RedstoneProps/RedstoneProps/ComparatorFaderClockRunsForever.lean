import RedstoneProps.ComparatorFaderClockCycles
import RedstoneProps.ShiftInvariance

/-!
# The comparator fader clock runs for ever

`formal/RedstoneProps/RedstoneProps/ComparatorFaderClockCycles.lean` has the circuit (a loop of two
comparators in which a signal fades, and a torch behind a repeater that charges it again), one
period of it game tick by game tick, and a cycle certificate: 36 game ticks take the level after
game tick 37 to itself, moved on in time. This file adds what the certificate alone does not say.

**The clock runs for ever** (`runs_for_ever`): for every number `n` of game ticks after game
tick 37, the torch is lit or out and the output has the power that they have after game tick
`37 + n % 36` of the run; and the model reaches no bound. In particular the torch never burns
out: it is switched off once in 36 game ticks.

It follows from the certificate because a game tick commutes with the time shift on the levels
of this clock (`ShiftInvariant.step_shift` in
`formal/RedstoneProps/RedstoneProps/ShiftInvariance.lean`): stone, redstone dust, comparators, a
repeater and a redstone torch are all in the class that theorem is about (`calm`).
-/

set_option Elab.async false

namespace Redstone.Theorems.Clock.ForeverComparatorFader

open ComparatorFader

/-- `observe` reads the blocks, which the time shift leaves alone. -/
theorem observe_shift (l : Level) (dt dc : ℕ) : observe (l.shift dt dc) = observe l := rfl

assert_standard_axioms observe_shift

/-- The level the certificate `cycle` starts from is in the class of levels on which a game
tick commutes with the time shift. -/
theorem calm : ShiftInvariant.Calm (rules.runSchedule (schedule.take 37) circuit) := by
  rw [state_run_37]
  exact ShiftInvariant.Calm.of_calm (by circuit_decide)

assert_standard_axioms calm

/-- **The clock runs for ever.** For every `n`, the torch and the output `n` game ticks after
game tick 37 are as they are after game tick `37 + n % 36` of the run; and the model reaches no
bound. -/
theorem runs_for_ever (n : ℕ) :
    observe (rules.steps n (rules.runSchedule (schedule.take 37) circuit)) =
        observe (rules.runSchedule (schedule.take (37 + n % 36)) circuit) ∧
      (rules.steps n (rules.runSchedule (schedule.take 37) circuit)).overflow = false := by
  rw [ShiftInvariant.steps_cycle_take cycle calm (by decide) (by circuit_decide) n,
    observe_shift, Level.overflow_shift]
  refine ⟨rfl, ?_⟩
  have hn : n % 36 < 36 := Nat.mod_lt _ (by decide)
  generalize n % 36 = i at hn
  interval_cases i
  · exact (congrArg Level.overflow state_run_37).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_38).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_39).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_40).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_41).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_42).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_43).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_44).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_45).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_46).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_47).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_48).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_49).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_50).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_51).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_52).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_53).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_54).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_55).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_56).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_57).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_58).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_59).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_60).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_61).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_62).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_63).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_64).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_65).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_66).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_67).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_68).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_69).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_70).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_71).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_72).trans (by circuit_decide)

assert_standard_axioms runs_for_ever

end Redstone.Theorems.Clock.ForeverComparatorFader
