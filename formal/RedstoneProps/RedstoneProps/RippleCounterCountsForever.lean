import RedstoneProps.RippleCounterCounts
import RedstoneProps.ShiftInvariance

/-!
# The two-bit ripple counter counts modulo four, for ever

`formal/RedstoneProps/RedstoneProps/RippleCounterCounts.lean` has the circuit (two copper-bulb T
flip-flops, the second switched by the carry of the first through a comparator and a torch) and what
it does in four presses of its button, 28 game ticks apart: the count goes 1, 2, 3 and back to 0,
and after the four the blocks are those the counter started with, at rest
(`RippleCounter.back_to_start`). This file adds that the same happens at every later press.

After its first four presses the level is not the counter as built moved on in time: the
burn-out list of the torch has a switch-off of that round on it. From there on it is steady,
so the round the theorems start from is the second.

* `round`: four presses take the counter after its first four presses to **itself, moved on in
  time** by 112 game ticks, with 20 more ticks scheduled. This is an equation between whole
  levels: scheduled ticks, counters, the burn-out list and the random number generator
  included.
* `every_round`: for every number `k` of rounds of four presses and every `j`, the count `j`
  game ticks into the round after the first `k + 1` is the count `j` game ticks into the
  second round; and the model has reached a bound in the one exactly if it has in the other.
* `counts_for_ever`: so in every round after the first, the count after each of the four
  presses is 1, 2, 3 and 0; the model reaches no bound. (The first round does the same:
  `RippleCounter.counts`.)

It follows from `round` because a run with inputs commutes with the time shift on the levels
of this circuit (`ShiftInvariant.runSchedule_cycle` in
`formal/RedstoneProps/RedstoneProps/ShiftInvariance.lean`): every block of the counter is in the
class that theorem is about (`calm`), and using a block with an empty hand is an input it covers
(`inputs`).

What this is about is the schedule of `RippleCounter`: a press every 28 game ticks. For
presses at other times the statement is the one of that file: between presses each count holds
for ever.
-/

set_option Elab.async false

namespace Redstone.Theorems.Memory.ForeverRippleCounter

open RippleCounter

checkpoints again := schedule from state_112

/-- The counter after its first four presses is in the class of levels on which a run with
inputs commutes with the time shift. -/
theorem calm : ShiftInvariant.Calm state_112 := ShiftInvariant.Calm.of_calm (by circuit_decide)

assert_standard_axioms calm

/-- The four presses are inputs the commutation covers. -/
theorem inputs : ShiftInvariant.scheduleOK schedule = true := by circuit_decide

assert_standard_axioms inputs

/-- **One round.** Four presses take the counter after its first four presses to itself, moved
on in time by 112 game ticks, with 20 more ticks scheduled. -/
theorem round :
    rules.runSchedule schedule (rules.runSchedule schedule circuit) =
      (rules.runSchedule schedule circuit).shift 112 20 := by
  rw [state_run, again_run]
  exact Level.eq_of_beqBlocks (by circuit_decide)

assert_standard_axioms round

/-- `count` reads the blocks, which the time shift leaves alone. -/
theorem count_shift (l : Level) (dt dc : ℕ) : count (l.shift dt dc) = count l := rfl

assert_standard_axioms count_shift

/-- **Every round is the second round.** After the first `k + 1` rounds of four presses, the
count `j` game ticks into the next round is the count `j` game ticks into the second round;
and so is whether the model has reached a bound. -/
theorem every_round (k j : ℕ) :
    count (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take j)
        circuit) = count (rules.runSchedule (schedule ++ schedule.take j) circuit) ∧
      (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take j)
        circuit).overflow = (rules.runSchedule (schedule ++ schedule.take j) circuit).overflow := by
  have hround : rules.runSchedule schedule state_112 = state_112.shift 112 20 := by
    have h := round
    rwa [state_run] at h
  have e : rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take j)
      circuit =
      rules.runSchedule ((List.replicate k schedule).flatten ++ schedule.take j) state_112 := by
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, Rules.runSchedule_append,
      state_run]
  have e' : rules.runSchedule (schedule ++ schedule.take j) circuit =
      rules.runSchedule (schedule.take j) state_112 := by
    rw [Rules.runSchedule_append, state_run]
  rw [e, e', ShiftInvariant.runSchedule_cycle inputs calm hround k
    (ShiftInvariant.scheduleOK_take inputs j), count_shift, Level.overflow_shift]
  exact ⟨rfl, rfl⟩

assert_standard_axioms every_round

/-- **The counter counts modulo four, for ever.** In every round after the first (`k + 1`
rounds have passed), the count 28 game ticks after each of the four presses is 1, 2, 3 and 0,
as (light of the high bulb, light of the low bulb); and at each of these four game ticks the
model has reached no bound. -/
theorem counts_for_ever (k : ℕ) :
    count (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take 28)
        circuit) = (some false, some true) ∧
      count (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take 56)
        circuit) = (some true, some false) ∧
      count (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take 84)
        circuit) = (some true, some true) ∧
      count (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take 112)
        circuit) = (some false, some false) ∧
      (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take 28)
        circuit).overflow = false ∧
      (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take 56)
        circuit).overflow = false ∧
      (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take 84)
        circuit).overflow = false ∧
      (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take 112)
        circuit).overflow = false := by
  rw [(every_round k 28).1, (every_round k 56).1, (every_round k 84).1, (every_round k 112).1,
    (every_round k 28).2, (every_round k 56).2, (every_round k 84).2, (every_round k 112).2]
  simp only [Rules.runSchedule_append, state_run, again_run_28, again_run_56, again_run_84,
    again_run_112]
  circuit_decide

assert_standard_axioms counts_for_ever

end Redstone.Theorems.Memory.ForeverRippleCounter
