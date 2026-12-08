import RedstoneProps.CopperBulbTFlipFlopToggles
import RedstoneProps.ShiftInvariance

/-!
# The copper-bulb T flip-flop toggles on every press, for ever

`formal/RedstoneProps/RedstoneProps/CopperBulbTFlipFlopToggles.lean` has the circuit (a stone
button, a copper bulb, a comparator that reads the bulb, a lamp) and what it does in two presses of
the button, 28 game ticks apart: the first lights the bulb, the second puts it out, and after the
two the blocks are those the circuit started with, at rest (`CopperBulbTFF.back_to_start`). This
file adds that the same happens at every later press.

* `round`: the two presses take the circuit as built to **itself, moved on in time** by 56
  game ticks, with 8 more ticks scheduled. This is an equation between whole levels, not only
  between their blocks: scheduled ticks, counters and the random number generator included.
* `every_round`: for every number `k` of rounds of two presses and every `j`, the button, the
  bulb and the comparator `j` game ticks into the round after those `k` are as they are `j`
  game ticks into the first round; and the model has reached a bound in the one exactly if it
  has in the other.
* `toggles_for_ever`: so after any number of rounds, the next press lights the bulb, with the
  comparator at 15, and the press after it puts the bulb out again; the model reaches no
  bound.

It follows from `round` because a run with inputs commutes with the time shift on the levels
of this circuit (`ShiftInvariant.runSchedule_cycle` in
`formal/RedstoneProps/RedstoneProps/ShiftInvariance.lean`): stone, the stone button, the copper
bulb, the comparator with its block entity and the lamp are all in the class that theorem is about
(`calm`), and using a block with an empty hand is an input it covers (`inputs`).

What this is about is the schedule of `CopperBulbTFF`: a press every 28 game ticks. For
presses at other times the statement is the one of that file: between presses the output holds
for ever.
-/

set_option Elab.async false

namespace Redstone.Theorems.Memory.ForeverCopperBulbTFF

open CopperBulbTFF

/-- The circuit as built is in the class of levels on which a run with inputs commutes with
the time shift. -/
theorem calm : ShiftInvariant.Calm circuit := ShiftInvariant.Calm.of_calm (by circuit_decide)

assert_standard_axioms calm

/-- The two presses are inputs the commutation covers. -/
theorem inputs : ShiftInvariant.scheduleOK schedule = true := by circuit_decide

assert_standard_axioms inputs

/-- **One round.** The two presses take the circuit as built to itself, moved on in time by 56
game ticks, with 8 more ticks scheduled. -/
theorem round : rules.runSchedule schedule circuit = circuit.shift 56 8 := by
  rw [state_run]
  exact Level.eq_of_beqBlocks (by circuit_decide)

assert_standard_axioms round

/-- `flipFlop` reads the blocks, which the time shift leaves alone. -/
theorem flipFlop_shift (l : Level) (dt dc : ℕ) : flipFlop (l.shift dt dc) = flipFlop l := rfl

assert_standard_axioms flipFlop_shift

/-- **Every round is the first round.** After `k` rounds of two presses, the button, the bulb
and the comparator `j` game ticks into the next round are as they are `j` game ticks into the
first; and so is whether the model has reached a bound. -/
theorem every_round (k j : ℕ) :
    flipFlop (rules.runSchedule ((List.replicate k schedule).flatten ++ schedule.take j)
        circuit) = flipFlop (rules.runSchedule (schedule.take j) circuit) ∧
      (rules.runSchedule ((List.replicate k schedule).flatten ++ schedule.take j)
        circuit).overflow = (rules.runSchedule (schedule.take j) circuit).overflow := by
  rw [ShiftInvariant.runSchedule_cycle inputs calm round k
    (ShiftInvariant.scheduleOK_take inputs j), flipFlop_shift, Level.overflow_shift]
  exact ⟨rfl, rfl⟩

assert_standard_axioms every_round

/-- **Every press toggles, for ever.** After any number `k` of rounds of two presses: 28 game
ticks into the next round (the first press, with the button out again) the bulb is lit and the
comparator gives its signal; at the end of that round (the second press) the bulb is out and
the comparator gives none; and the model has reached no bound. -/
theorem toggles_for_ever (k : ℕ) :
    flipFlop (rules.runSchedule ((List.replicate k schedule).flatten ++ schedule.take 28)
        circuit) = (some false, some (true, false), some true) ∧
      flipFlop (rules.runSchedule ((List.replicate k schedule).flatten ++ schedule.take 56)
        circuit) = (some false, some (false, false), some false) ∧
      (rules.runSchedule ((List.replicate k schedule).flatten ++ schedule.take 28)
        circuit).overflow = false ∧
      (rules.runSchedule ((List.replicate k schedule).flatten ++ schedule.take 56)
        circuit).overflow = false := by
  rw [(every_round k 28).1, (every_round k 56).1, (every_round k 28).2, (every_round k 56).2,
    state_run_28, state_run_56]
  circuit_decide

assert_standard_axioms toggles_for_ever

end Redstone.Theorems.Memory.ForeverCopperBulbTFF
