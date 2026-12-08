import RedstoneProps.TorchRepeaterTFlipFlopToggles
import RedstoneProps.ShiftInvariance

/-!
# The torch and repeater T flip-flop toggles on every pulse, for ever

`formal/RedstoneProps/RedstoneProps/TorchRepeaterTFlipFlopToggles.lean` has the circuit (a master
and a slave repeater latch, with a torch that feeds `not Q` back) and what it does in two pulses of
its lever, each 16 game ticks long and 16 game ticks apart: the first rising edge sets `Q`, the
second clears it, and after the two the blocks are those the circuit started with, at rest
(`TorchRepeaterTFF.back_to_start`). This file adds that the same happens at every later pulse.

After its first two pulses the level is not the circuit as built moved on in time: the
burn-out list of the torches has the three switch-offs of that round on it. From there on it
is steady, so the round the theorems start from is the second.

* `round`: two pulses take the circuit after its first two pulses to **itself, moved on in
  time** by 64 game ticks, with 27 more ticks scheduled. This is an equation between whole
  levels: scheduled ticks, counters, the burn-out list and the random number generator
  included.
* `every_round`: for every number `k` of rounds of two pulses and every `j`, the lever, `Q`
  and the lamp `j` game ticks into the round after the first `k + 1` are as they are `j` game
  ticks into the second round; and the model has reached a bound in the one exactly if it has
  in the other.
* `toggles_for_ever`: so in every round after the first, the first rising edge sets `Q` and
  lights the lamp, the falling edge leaves them, the second rising edge clears `Q`, and the
  second falling edge leaves it; the model reaches no bound. (The first round does the same:
  `TorchRepeaterTFF.toggles_on`, `toggles_off`, `back_to_start`.)

It follows from `round` because a run with inputs commutes with the time shift on the levels
of this circuit (`ShiftInvariant.runSchedule_cycle` in
`formal/RedstoneProps/RedstoneProps/ShiftInvariance.lean`): stone, the lever, redstone dust,
repeaters, redstone torches and the lamp are all in the class that theorem is about (`calm`), and
using a block with an empty hand is an input it covers (`inputs`).

What this is about is the schedule of `TorchRepeaterTFF`: the lever is switched every 16 game
ticks. For other timings the statement is the one of that file: between edges `Q` holds for
ever.
-/

set_option Elab.async false

namespace Redstone.Theorems.Memory.ForeverTorchRepeaterTFF

open TorchRepeaterTFF

checkpoints again := schedule from state_64

/-- The circuit after its first two pulses is in the class of levels on which a run with
inputs commutes with the time shift. -/
theorem calm : ShiftInvariant.Calm state_64 := ShiftInvariant.Calm.of_calm (by circuit_decide)

assert_standard_axioms calm

/-- The four uses of the lever are inputs the commutation covers. -/
theorem inputs : ShiftInvariant.scheduleOK schedule = true := by circuit_decide

assert_standard_axioms inputs

/-- **One round.** Two pulses take the circuit after its first two pulses to itself, moved on
in time by 64 game ticks, with 27 more ticks scheduled. -/
theorem round :
    rules.runSchedule schedule (rules.runSchedule schedule circuit) =
      (rules.runSchedule schedule circuit).shift 64 27 := by
  rw [state_run, again_run]
  exact Level.eq_of_beqBlocks (by circuit_decide)

assert_standard_axioms round

/-- `flipFlop` reads the blocks, which the time shift leaves alone. -/
theorem flipFlop_shift (l : Level) (dt dc : ℕ) : flipFlop (l.shift dt dc) = flipFlop l := rfl

assert_standard_axioms flipFlop_shift

/-- **Every round is the second round.** After the first `k + 1` rounds of two pulses, the
lever, `Q` and the lamp `j` game ticks into the next round are as they are `j` game ticks into
the second round; and so is whether the model has reached a bound. -/
theorem every_round (k j : ℕ) :
    flipFlop (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take j)
        circuit) = flipFlop (rules.runSchedule (schedule ++ schedule.take j) circuit) ∧
      (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take j)
        circuit).overflow = (rules.runSchedule (schedule ++ schedule.take j) circuit).overflow := by
  have hround : rules.runSchedule schedule state_64 = state_64.shift 64 27 := by
    have h := round
    rwa [state_run] at h
  have e : rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take j)
      circuit =
      rules.runSchedule ((List.replicate k schedule).flatten ++ schedule.take j) state_64 := by
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, Rules.runSchedule_append,
      state_run]
  have e' : rules.runSchedule (schedule ++ schedule.take j) circuit =
      rules.runSchedule (schedule.take j) state_64 := by
    rw [Rules.runSchedule_append, state_run]
  rw [e, e', ShiftInvariant.runSchedule_cycle inputs calm hround k
    (ShiftInvariant.scheduleOK_take inputs j), flipFlop_shift, Level.overflow_shift]
  exact ⟨rfl, rfl⟩

assert_standard_axioms every_round

/-- **Every pulse toggles, for ever.** In every round after the first (`k + 1` rounds have
passed): 16 game ticks in, after the first rising edge, the lever is on, `Q` is 1 and the lamp
is lit; 32 game ticks in, after the falling edge, `Q` is still 1; 48 game ticks in, after the
second rising edge, `Q` is 0 and the lamp is dark; at the end of the round the lever is off
and `Q` is 0; and at each of these four game ticks the model has reached no bound. -/
theorem toggles_for_ever (k : ℕ) :
    flipFlop (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take 16)
        circuit) = (some true, some true, some true) ∧
      flipFlop (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take 32)
        circuit) = (some false, some true, some true) ∧
      flipFlop (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take 48)
        circuit) = (some true, some false, some false) ∧
      flipFlop (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take 64)
        circuit) = (some false, some false, some false) ∧
      (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take 16)
        circuit).overflow = false ∧
      (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take 32)
        circuit).overflow = false ∧
      (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take 48)
        circuit).overflow = false ∧
      (rules.runSchedule ((List.replicate (k + 1) schedule).flatten ++ schedule.take 64)
        circuit).overflow = false := by
  rw [(every_round k 16).1, (every_round k 32).1, (every_round k 48).1, (every_round k 64).1,
    (every_round k 16).2, (every_round k 32).2, (every_round k 48).2, (every_round k 64).2]
  simp only [Rules.runSchedule_append, state_run, again_run_16, again_run_32, again_run_48,
    again_run_64]
  circuit_decide

assert_standard_axioms toggles_for_ever

end Redstone.Theorems.Memory.ForeverTorchRepeaterTFF
