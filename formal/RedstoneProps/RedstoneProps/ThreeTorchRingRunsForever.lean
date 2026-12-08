import RedstoneProps.ThreeTorchRingCycles
import RedstoneProps.ShiftInvariance

/-!
# The ring of three torches runs for ever

`formal/RedstoneProps/RedstoneProps/ThreeTorchRingCycles.lean` has the circuit (three torch
inverters joined by redstone dust), its first game ticks, and a cycle certificate: twelve game ticks
take the level after game tick 60 to itself, moved on in time. This file adds what the certificate
alone does not say.

**The clock runs for ever** (`runs_for_ever`): for every number `n` of game ticks after game
tick 60, the three torches are lit or out as they are after game tick `60 + n % 12` of the run;
and the model reaches no bound. In particular no torch of the ring ever burns out, although
each is switched off five times within the sixty game ticks the burn-out list remembers:
eight would burn it out.

It follows from the certificate because a game tick commutes with the time shift on the
levels of this clock (`ShiftInvariant.step_shift` in
`formal/RedstoneProps/RedstoneProps/ShiftInvariance.lean`): stone, redstone dust and redstone
torches are all in the class that theorem is about (`calm`). The burn-out list of the torches is
part of the certificate, and the shift moves its times.
-/

set_option Elab.async false

namespace Redstone.Theorems.Clock.ForeverTorchRing3

open TorchRing3

/-- `lit` reads the blocks, which the time shift leaves alone. -/
theorem lit_shift (l : Level) (dt dc : ℕ) : lit (l.shift dt dc) = lit l := rfl

assert_standard_axioms lit_shift

/-- The level the certificate `cycle` starts from is in the class of levels on which a game
tick commutes with the time shift. -/
theorem calm : ShiftInvariant.Calm (rules.runSchedule (schedule.take 60) circuit) := by
  rw [state_run_60]
  exact ShiftInvariant.Calm.of_calm (by circuit_decide)

assert_standard_axioms calm

/-- **The clock runs for ever.** For every `n`, the three torches `n` game ticks after game
tick 60 are lit or out as they are after game tick `60 + n % 12` of the run; and the model
reaches no bound. -/
theorem runs_for_ever (n : ℕ) :
    lit (rules.steps n (rules.runSchedule (schedule.take 60) circuit)) =
        lit (rules.runSchedule (schedule.take (60 + n % 12)) circuit) ∧
      (rules.steps n (rules.runSchedule (schedule.take 60) circuit)).overflow = false := by
  rw [ShiftInvariant.steps_cycle_take cycle calm (by decide) (by circuit_decide) n,
    lit_shift, Level.overflow_shift]
  refine ⟨rfl, ?_⟩
  have hn : n % 12 < 12 := Nat.mod_lt _ (by decide)
  generalize n % 12 = i at hn
  interval_cases i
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

assert_standard_axioms runs_for_ever

end Redstone.Theorems.Clock.ForeverTorchRing3
