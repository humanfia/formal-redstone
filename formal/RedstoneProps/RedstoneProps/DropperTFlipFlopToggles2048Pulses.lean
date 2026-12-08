import RedstoneProps.DropperTFlipFlopToggles2048Pulses.AllPulses

/-!
# The dropper T flip-flop toggles on each of its first 2048 pulses

The statement of `formal/RedstoneProps/RedstoneProps/DropperTFlipFlopToggles2048Pulses`
(`Basic.lean` has the circuit and the levels between the pulses): the T flip-flop of two droppers of
`formal/RedstoneProps/RedstoneProps/DropperTFlipFlopToggles.lean`, given its pulse of four game
ticks every 16 game ticks, from the state with the item in the first dropper.

* `toggles_each_pulse`: for every `j ≤ 2048`, after `j` pulses the item is in the first dropper
  and the comparator gives 1 if `j` is even, in the second dropper with the comparator at 0 if
  `j` is odd; the gate is off, and locked exactly when the item is in the first dropper; the
  level is quiescent and no bound of the model was reached.
* `process_canon`: the whole level after `j` pulses is `canon j`: the level of its state as
  `DropperTFF.lean` loads it, with the game time `16 j`, `6 j` ticks scheduled and the random
  number generator advanced `j` times.
* `toggles_schedule`: the same read off one run, the pulse schedule played `j` times.

**What is not proved: the pulses after the 2048th.** Every pulse is checked by evaluation for
its own `j`; the random number generator is in a different state before each one. A statement
for every `j` needs a game tick that commutes with the time shift up to the generator on these
levels, which no class of `formal/RedstoneProps/RedstoneProps/ShiftInvariance` gives for droppers
that fire (`ContainerSignal/Overview.lean`, "Not yet proved").
-/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- **The level after every pulse checked**: for `j ≤ 2048` the circuit after `j` pulses is
`canon j`. -/
theorem process_canon (j : ℕ) (hj : j ≤ checkedPulses) : process j = canon j :=
  process_eq_canon (fun k hk => all_pulses k hk) j hj

assert_standard_axioms process_canon

/-- **The flip-flop toggles on each of its first 2048 pulses.** -/
theorem toggles_each_pulse (j : ℕ) (hj : j ≤ checkedPulses) : Shows (process j) j := by
  rw [process_canon j hj]
  rcases j with _ | k
  · exact Shows.of_shows (by circuit_decide)
  · exact (all_pulses k (by omega)).2

assert_standard_axioms toggles_each_pulse

/-- The same, read off the run of the pulse schedule played `j` times. -/
theorem toggles_schedule (j : ℕ) (hj : j ≤ checkedPulses) :
    Shows (rules.runSchedule (List.replicate j schedule).flatten itemInFirst) j := by
  rw [← process_eq_runSchedule]
  exact toggles_each_pulse j hj

assert_standard_axioms toggles_schedule

end Redstone.Exhaustive.DropperTFF
