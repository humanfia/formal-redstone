import Redstone.Props.Theorems.PistonBasic.StickyPistonClock
import Redstone.Props.Lemmas.ShiftInvariant

/-!
# The sticky piston clock runs for ever

`Redstone/Props/Theorems/PistonBasic/StickyPistonClock.lean` has the circuit (a sticky piston that
pushes away and pulls back the block of redstone that powers it through one piece of dust),
its first thirteen game ticks, and a cycle certificate up to the random number generator: six
game ticks take the level after game tick 7 to itself, moved on in time. This file adds what
the certificate alone does not say.

**The clock runs for ever** (`level_for_ever`, `runs_for_ever`): for every number `n` of game
ticks after game tick 7, the piston, the two cells in front of it and the dust are as they are
after game tick `7 + n % 6` of the run, which `StickyPistonClock.runs` and `dust_flashes` list;
and the model reaches no bound.

It follows from the certificate because a game tick commutes with the time shift on the
levels of this clock whatever the state of the random number generator, up to that state
(`ShiftInvariant.step_upToRandom` in `Redstone/Props/Lemmas/ShiftInvariant.lean`):
stone, the block of redstone, redstone dust and the three blocks of a piston, with the block
entities of the blocks it is moving, are all in the class that theorem is about (`calm`).

**What "up to the random number generator" leaves open.** Every stroke of a piston draws a
number from the level's random number generator for the pitch of its sound, so the state of
the generator after `n` game ticks is not that of the first period, and nothing is said about
it. Nothing else in the level depends on it: the theorem `level_for_ever` is an equation
between whole levels in every other field.
-/

set_option Elab.async false

namespace Redstone.Theorems.PistonBasic.ForeverStickyPistonClock

open StickyPistonClock

/-- The level the certificate starts from is in the class of levels on which a game tick
commutes with the time shift up to the random number generator. -/
theorem calm : ShiftInvariant.Calm (rules.runSchedule (schedule.take 7) circuit) := by
  rw [state_run_7]
  exact ShiftInvariant.Calm.of_calm (by circuit_decide)

assert_standard_axioms calm

/-- **The whole level, for ever, up to the random number generator.** For every `n`, the level
`n` game ticks after game tick 7 is the level after game tick `7 + n % 6` of the run,
moved on in time by the whole periods that have passed, with some state of the random number
generator: the same blocks, block entities, scheduled ticks, pending block events and
counters. -/
theorem level_for_ever (n : ℕ) :
    ∃ g, rules.steps n (rules.runSchedule (schedule.take 7) circuit) =
      ((rules.runSchedule (schedule.take (7 + n % 6)) circuit).shift (n / 6 * 6)
        (n / 6 * 0)).withRandom g :=
  ShiftInvariant.steps_cycleUpToRandom_take cycle calm (by decide) (by circuit_decide) n

assert_standard_axioms level_for_ever

/-- **The clock runs for ever.** For every `n`, the piston and the two cells in front of it,
and the power of the dust, `n` game ticks after game tick 7 are as they are after game tick
`7 + n % 6` of the run; and the model reaches no bound. -/
theorem runs_for_ever (n : ℕ) :
    (rules.steps n (rules.runSchedule (schedule.take 7) circuit)).blocksAt cells =
        (rules.runSchedule (schedule.take (7 + n % 6)) circuit).blocksAt cells ∧
      (rules.steps n (rules.runSchedule (schedule.take 7) circuit)).dustPower dust =
        (rules.runSchedule (schedule.take (7 + n % 6)) circuit).dustPower dust ∧
      (rules.steps n (rules.runSchedule (schedule.take 7) circuit)).overflow = false := by
  obtain ⟨g, h⟩ := level_for_ever n
  rw [h]
  refine ⟨rfl, rfl, ?_⟩
  change (rules.runSchedule (schedule.take (7 + n % 6)) circuit).overflow = false
  have hn : n % 6 < 6 := Nat.mod_lt _ (by decide)
  generalize n % 6 = i at hn
  interval_cases i
  · exact (congrArg Level.overflow state_run_7).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_8).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_9).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_10).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_11).trans (by circuit_decide)
  · exact (congrArg Level.overflow state_run_12).trans (by circuit_decide)

assert_standard_axioms runs_for_ever

end Redstone.Theorems.PistonBasic.ForeverStickyPistonClock
