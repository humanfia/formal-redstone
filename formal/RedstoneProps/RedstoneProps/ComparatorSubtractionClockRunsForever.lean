import RedstoneProps.ComparatorSubtractionClockCycles
import RedstoneProps.ShiftInvariance

/-!
# The comparator subtraction clock runs for ever

`formal/RedstoneProps/RedstoneProps/ComparatorSubtractionClockCycles.lean` has the circuit (a
comparator in subtraction mode, fed back into its side by three pieces of dust), its first fourteen
game ticks, and a cycle certificate: four game ticks take the level after game tick 6 to itself,
moved on in time. This file adds what the certificate alone does not say.

**The clock runs for ever** (`runs_for_ever`): for every number `n` of game ticks after game
tick 6, the output the comparator stores and the power of the three pieces of dust are what
they are `n % 4` game ticks after game tick 6, that is, after game tick `6 + n % 4` of the
run, which `ComparatorSubtraction.alternates` lists; and the model reaches no bound.

It follows from the certificate because a game tick commutes with the time shift on the
levels of this clock (`ShiftInvariant.step_shift` in
`formal/RedstoneProps/RedstoneProps/ShiftInvariance.lean`): stone, a block of redstone, redstone
dust and a comparator, with the block entity of the comparator, are all in the class that theorem is
about (`calm`).
-/

set_option Elab.async false

namespace Redstone.Theorems.Clock.ForeverComparatorSubtraction

open ComparatorSubtraction

/-- The level the certificate starts from is in the class of levels on which a game tick
commutes with the time shift. -/
theorem calm : ShiftInvariant.Calm (rules.runSchedule (schedule.take 6) circuit) := by
  rw [state_run_6]
  exact ShiftInvariant.Calm.of_calm (by circuit_decide)

assert_standard_axioms calm

/-- `look` reads the blocks and the block entities, which the time shift leaves alone. -/
theorem look_shift (l : Level) (dt dc : ℕ) : look (l.shift dt dc) = look l := rfl

assert_standard_axioms look_shift

/-- **The clock runs for ever.** For every `n`, the stored output of the comparator and the
power of the dust `n` game ticks after game tick 6 are as they are after game tick
`6 + n % 4` of the run; and the model reaches no bound. -/
theorem runs_for_ever (n : ℕ) :
    look (rules.steps n (rules.runSchedule (schedule.take 6) circuit)) =
        look (rules.runSchedule (schedule.take (6 + n % 4)) circuit) ∧
      (rules.steps n (rules.runSchedule (schedule.take 6) circuit)).overflow = false := by
  rw [ShiftInvariant.steps_cycle_take cycle calm (by decide) (by circuit_decide) n, look_shift,
    Level.overflow_shift]
  refine ⟨rfl, ?_⟩
  have hn : n % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize n % 4 = i at hn
  interval_cases i
  · exact (congrArg Level.overflow state_run_6).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_7).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_8).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_9).trans (by circuit_decide)

assert_standard_axioms runs_for_ever

end Redstone.Theorems.Clock.ForeverComparatorSubtraction
