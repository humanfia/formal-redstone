import Redstone.Props.Theorems.PistonBasic.TwoPistonClock
import Redstone.Props.Lemmas.ShiftInvariant

/-!
# The two-piston clock runs for ever

`Redstone/Props/Theorems/PistonBasic/TwoPistonClock.lean` has the circuit (two pistons that pass a
block of redstone to each other, each powered through a repeater and three pieces of dust when
the block is in front of it), its first eighteen game ticks, and a cycle certificate up to the
random number generator: eight game ticks take the level after game tick 10 to itself, moved
on in time. This file adds what the certificate alone does not say.

**The clock runs for ever** (`level_for_ever`, `runs_for_ever`): for every number `n` of game
ticks after game tick 10, the two pistons, the two cells between them and the two repeaters
are as they are after game tick `10 + n % 8` of the run, which `TwoPistonClock.second_period`
lists; and the model reaches no bound.

It follows from the certificate because a game tick commutes with the time shift on the
levels of this clock whatever the state of the random number generator, up to that state
(`ShiftInvariant.step_upToRandom` in `Redstone/Props/Lemmas/ShiftInvariant.lean`):
stone, the block of redstone, redstone dust, repeaters and the three blocks of a piston, with
the block entities of the blocks it is moving, are all in the class that theorem is about
(`calm`).

**What "up to the random number generator" leaves open.** Every stroke of a piston draws a
number from the level's random number generator for the pitch of its sound, so the state of
the generator after `n` game ticks is not that of the first period, and nothing is said about
it. Nothing else in the level depends on it: the theorem `level_for_ever` is an equation
between whole levels in every other field.
-/

set_option Elab.async false

namespace Redstone.Theorems.PistonBasic.ForeverTwoPistonClock

open TwoPistonClock

/-- The level the certificate starts from is in the class of levels on which a game tick
commutes with the time shift up to the random number generator. -/
theorem calm : ShiftInvariant.Calm (rules.runSchedule (schedule.take 10) circuit) := by
  rw [state_run_10]
  exact ShiftInvariant.Calm.of_calm (by circuit_decide)

assert_standard_axioms calm

/-- **The whole level, for ever, up to the random number generator.** For every `n`, the level
`n` game ticks after game tick 10 is the level after game tick `10 + n % 8` of the run,
moved on in time by the whole periods that have passed, with some state of the random number
generator: the same blocks, block entities, scheduled ticks, pending block events and
counters. -/
theorem level_for_ever (n : ℕ) :
    ∃ g, rules.steps n (rules.runSchedule (schedule.take 10) circuit) =
      ((rules.runSchedule (schedule.take (10 + n % 8)) circuit).shift (n / 8 * 8)
        (n / 8 * 6)).withRandom g :=
  ShiftInvariant.steps_cycleUpToRandom_take cycle calm (by decide) (by circuit_decide) n

assert_standard_axioms level_for_ever

/-- **The clock runs for ever.** For every `n`, the two pistons, the two cells between them
and the two repeaters `n` game ticks after game tick 10 are as they are after game tick
`10 + n % 8` of the run; and the model reaches no bound. -/
theorem runs_for_ever (n : ℕ) :
    (rules.steps n (rules.runSchedule (schedule.take 10) circuit)).blocksAt observed =
        (rules.runSchedule (schedule.take (10 + n % 8)) circuit).blocksAt observed ∧
      (rules.steps n (rules.runSchedule (schedule.take 10) circuit)).overflow = false := by
  obtain ⟨g, h⟩ := level_for_ever n
  rw [h]
  refine ⟨rfl, ?_⟩
  change (rules.runSchedule (schedule.take (10 + n % 8)) circuit).overflow = false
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

end Redstone.Theorems.PistonBasic.ForeverTwoPistonClock
