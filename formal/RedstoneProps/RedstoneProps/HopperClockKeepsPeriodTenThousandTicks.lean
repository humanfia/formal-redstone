import RedstoneProps.HopperClockKeepsPeriodTenThousandTicks.AllPeriods1
import RedstoneProps.HopperClockKeepsPeriodTenThousandTicks.AllPeriods2
import RedstoneProps.HopperClockKeepsPeriodTenThousandTicks.AllPeriods3

/-!
# Etho's hopper clock keeps its period for some 10 000 game ticks

The statement of `formal/RedstoneProps/RedstoneProps/HopperClockKeepsPeriodTenThousandTicks`
(`Basic.lean` has the clocks, the tables of a period and the levels between the periods), for the
clock of `formal/RedstoneProps/RedstoneProps/HopperClockCycles.lean` with one, two and three items:

* `runs_one`: with one item, for every game tick `n < 720 * 14 = 10080` after game tick 1,
  `observe` (block of redstone over the left hopper, over the right hopper, items in the left
  and in the right hopper) sees what it sees `n % 14` game ticks into the first period, and
  `overflow` is `false`; and at the start of each of the 721 periods the whole level is `canon clock1 j`: the level at the
  start of the first period moved on in time, with the random number generator advanced four
  times per period. `overflow_one` adds that the level after the last checked period has no
  overflow either.
* `runs_two`: the same with two items, period 20, for `n < 500 * 20 = 10000` after game
  tick 4.
* `runs_three`: the same with three items, period 36, for `n < 280 * 36 = 10080` after game
  tick 4.

**What is not proved: the clock for ever.** The periods after the checked ones are not
evaluated, and nothing here carries the evaluation of one period over to the next: that needs a
game tick that commutes with the time shift up to the random number generator on levels with
pistons next to hoppers (`ContainerSignal/Overview.lean`, "Not yet proved", says what stands in
the way).
-/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

theorem canon_zero_1 : canon clock1 0 = clock1.base := Level.eq_of_beqBlocks (by circuit_decide)

assert_standard_axioms canon_zero_1

theorem canon_zero_2 : canon clock2 0 = clock2.base := Level.eq_of_beqBlocks (by circuit_decide)

assert_standard_axioms canon_zero_2

theorem canon_zero_3 : canon clock3 0 = clock3.base := Level.eq_of_beqBlocks (by circuit_decide)

assert_standard_axioms canon_zero_3

/-- **One item: period 14 for 720 periods**, from game tick 1 of `HopperClock.circuit1`. -/
theorem runs_one :
    (∀ j, j ≤ checked1 → rules.steps (14 * j) one_1 = canon clock1 j) ∧
      ∀ n, n < checked1 * 14 → observe (rules.steps n one_1) = clock1.obs (n % 14) ∧
        (rules.steps n one_1).overflow = false :=
  runs_of_periods clock1 checked1 canon_zero_1 all_periods_1

assert_standard_axioms runs_one

/-- No overflow at the start of any checked period with one item, the last one included. -/
theorem overflow_one (j : ℕ) : (canon clock1 j).overflow = false :=
  (overflow_canon clock1 j).trans (by circuit_decide)

assert_standard_axioms overflow_one

/-- **Two items: period 20 for 500 periods**, from game tick 4 of `HopperClock.circuit2`. -/
theorem runs_two :
    (∀ j, j ≤ checked2 → rules.steps (20 * j) two_4 = canon clock2 j) ∧
      ∀ n, n < checked2 * 20 → observe (rules.steps n two_4) = clock2.obs (n % 20) ∧
        (rules.steps n two_4).overflow = false :=
  runs_of_periods clock2 checked2 canon_zero_2 all_periods_2

assert_standard_axioms runs_two

/-- No overflow at the start of any checked period with two items, the last one included. -/
theorem overflow_two (j : ℕ) : (canon clock2 j).overflow = false :=
  (overflow_canon clock2 j).trans (by circuit_decide)

assert_standard_axioms overflow_two

/-- **Three items: period 36 for 280 periods**, from game tick 4 of `HopperClock.circuit3`. -/
theorem runs_three :
    (∀ j, j ≤ checked3 → rules.steps (36 * j) three_4 = canon clock3 j) ∧
      ∀ n, n < checked3 * 36 → observe (rules.steps n three_4) = clock3.obs (n % 36) ∧
        (rules.steps n three_4).overflow = false :=
  runs_of_periods clock3 checked3 canon_zero_3 all_periods_3

assert_standard_axioms runs_three

/-- No overflow at the start of any checked period with three items, the last one included. -/
theorem overflow_three (j : ℕ) : (canon clock3 j).overflow = false :=
  (overflow_canon clock3 j).trans (by circuit_decide)

assert_standard_axioms overflow_three

/-- The level `one_1` is the clock with one item after game tick 1, and so on: the runs above
start where the first period of `HopperClock.lean` starts. -/
theorem bases :
    rules.runSchedule (schedule1.take 1) circuit1 = one_1 ∧
      rules.runSchedule (schedule2.take 4) circuit2 = two_4 ∧
      rules.runSchedule (schedule3.take 4) circuit3 = three_4 :=
  ⟨one_run_1, two_run_4, three_run_4⟩

assert_standard_axioms bases

end Redstone.Exhaustive.HopperClock
