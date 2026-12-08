import Mathlib.Tactic.IntervalCases
import Redstone.Props.Theorems.ContainerSignal.HopperClock

/-!
# Etho's hopper clock over many periods: the statement, and the levels between the periods

The clock is the one of `Redstone/Props/Theorems/ContainerSignal/HopperClock.lean` (two hoppers that
point into each other, two comparators, two sticky pistons that move a block of redstone over
the hopper to be locked), with one, two and three items. That file proves two periods game tick
by game tick and a cycle certificate of one period up to the random number generator. Here the
periods are followed further, each one checked by evaluation
(`Redstone/Props/Exhaustive/HopperClock/ Periods*/`): 720 periods with one item, 500 with two and
280 with three, some 10 000 game ticks each.

**The levels between the periods** (`canon c j`). After `j` periods the clock `c` is in the
level it is in at the start of the first period (`c.base`: the level after game tick 1 with one
item, after game tick 4 with two and three), moved on in time by `j` periods with `6 j` more
ticks scheduled (`Level.shift`, and the times the hoppers record moved on too,
`HopperClock.later`), with the random number generator advanced four times per period: each
of the four piston strokes of a period draws one number for the pitch of its sound.

**The statement** (`Runs`, in `Redstone/Props/Exhaustive/HopperClock/Runs.lean`): for every game
tick `n` of the checked periods, what `HopperClock.observe` sees (is the block of redstone over the
left hopper, over the right hopper, how many items are in each hopper) is what it sees in game
tick `n % period` of the first period (`c.table`), the model has not hit one of its bounds in
any of these game ticks (`overflow = false`), and the whole level at the start of every checked
period is `canon c j` (whose `overflow` is that of `c.base`, `overflow_canon`, which is `false`).

What this is not: the clock for ever. Every period is evaluated for its own `j`; a statement for
every number of periods needs a game tick that commutes with the time shift on levels with
pistons next to hoppers, which no class of `Redstone/Props/Lemmas/ShiftInvariant` gives
(`ContainerSignal/Overview.lean`, "Not yet proved").
-/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- One of the three clocks: the level at the start of the first period, the period, how many
periods are checked, and what `observe` sees in each game tick of a period. -/
structure Clock where
  /-- The level at the start of the first period. -/
  base : Level
  /-- The period in game ticks. -/
  period : ℕ
  /-- What `observe` sees `i` game ticks into a period, for `i < period`. -/
  table : List (Bool × Bool × ℕ × ℕ)

/-- What `observe` sees `i` game ticks into a period: always `some`, since every block it reads
is there. -/
def Clock.obs (c : Clock) (i : ℕ) : Option (Bool × Bool × ℕ × ℕ) :=
  some (c.table.getD i (false, false, 0, 0))

/-- The clock with one item, from the level after game tick 1: period 14. -/
def clock1 : Clock where
  base := one_1
  period := 14
  table := [(true, false, 1, 0), (true, false, 1, 0), (false, false, 1, 0), (false, false, 1, 0),
    (false, true, 1, 0), (false, true, 1, 0), (false, true, 1, 0), (false, true, 0, 1),
    (false, true, 0, 1), (false, false, 0, 1), (false, false, 0, 1), (true, false, 0, 1),
    (true, false, 0, 1), (true, false, 0, 1)]

/-- The clock with two items, from the level after game tick 4: period 20. -/
def clock2 : Clock where
  base := two_4
  period := 20
  table := List.replicate 5 (true, false, 1, 1) ++ List.replicate 2 (true, false, 2, 0) ++
    List.replicate 2 (false, false, 1, 1) ++ List.replicate 6 (false, true, 1, 1) ++
    List.replicate 2 (false, true, 0, 2) ++ List.replicate 2 (false, false, 1, 1) ++
    [(true, false, 1, 1)]

/-- The clock with three items, from the level after game tick 4: period 36. -/
def clock3 : Clock where
  base := three_4
  period := 36
  table := List.replicate 5 (true, false, 1, 2) ++ List.replicate 8 (true, false, 2, 1) ++
    List.replicate 2 (true, false, 3, 0) ++ List.replicate 2 (false, false, 2, 1) ++
    List.replicate 6 (false, true, 2, 1) ++ List.replicate 8 (false, true, 1, 2) ++
    List.replicate 2 (false, true, 0, 3) ++ List.replicate 2 (false, false, 1, 2) ++
    [(true, false, 1, 2)]

/-- The random number generator advanced `k` times. -/
def advanceRandom (r : JavaRandom) (k : ℕ) : JavaRandom := (fun r : JavaRandom => (r.next 31).2)^[k] r

/-- **The clock at the start of period `j`**, written down from `j`. -/
def canon (c : Clock) (j : ℕ) : Level :=
  later c.base (c.period * j) (6 * j) (advanceRandom c.base.random (4 * j))

/-- What is checked of one period: the period takes `canon c j` to `canon c (j + 1)`, and in
each of its game ticks `observe` sees what the table says and the model has not hit one of its
bounds (`overflow = false`). -/
def Period (c : Clock) (j : ℕ) : Prop :=
  rules.steps c.period (canon c j) = canon c (j + 1) ∧
    ∀ i, i < c.period → observe (rules.steps i (canon c j)) = c.obs i ∧
      (rules.steps i (canon c j)).overflow = false

/-- `canon c j` has the `overflow` of the level it is written down from. -/
theorem overflow_canon (c : Clock) (j : ℕ) : (canon c j).overflow = c.base.overflow := rfl

/-- `i` game ticks are the first `i` game ticks of a run without input that is longer. -/
theorem steps_eq_take {i m : ℕ} (h : i ≤ m) (l : Level) :
    rules.steps i l = rules.runSchedule ((Schedule.idle m).take i) l := by
  rw [Schedule.idle, List.take_replicate, Nat.min_eq_left h, ← Schedule.idle,
    Rules.runSchedule_idle]

/-- `steps_eq_take` for a schedule that is a run without input. -/
theorem steps_eq_take' {s : Schedule} {i m : ℕ} (hs : s = .idle m) (h : i ≤ m) (l : Level) :
    rules.steps i l = rules.runSchedule (s.take i) l := by
  subst hs
  exact steps_eq_take h l

/-- One period of the clock with one item, as a schedule. -/
def sched1 : Schedule := .idle 14

/-- One period of the clock with two items, as a schedule. -/
def sched2 : Schedule := .idle 20

/-- One period of the clock with three items, as a schedule. -/
def sched3 : Schedule := .idle 36

/-- From the periods to the run: if every period `j < N` is right, then the level at the start
of period `j ≤ N` is `canon c j`, and in every game tick `n < N * period` `observe` sees
`c.obs (n % period)` and `overflow` is `false`. -/
theorem runs_of_periods (c : Clock) (N : ℕ) (hc0 : canon c 0 = c.base)
    (h : ∀ j, j < N → Period c j) :
    (∀ j, j ≤ N → rules.steps (c.period * j) c.base = canon c j) ∧
      ∀ n, n < N * c.period → observe (rules.steps n c.base) = c.obs (n % c.period) ∧
        (rules.steps n c.base).overflow = false := by
  have hstart : ∀ j, j ≤ N → rules.steps (c.period * j) c.base = canon c j := by
    intro j hj
    induction j with
    | zero => exact hc0.symm
    | succ j ih =>
      rw [Nat.mul_succ, Rules.steps_add, ih (by omega)]
      exact (h j (by omega)).1
  refine ⟨hstart, fun n hn => ?_⟩
  have hp : 0 < c.period := by
    rcases Nat.eq_zero_or_pos c.period with h0 | h0
    · rw [h0] at hn; omega
    · exact h0
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < c.period ∧ n = c.period * q + r :=
    ⟨n / c.period, n % c.period, Nat.mod_lt n hp, (Nat.div_add_mod n c.period).symm⟩
  have hq : q < N := by
    refine Nat.lt_of_mul_lt_mul_left (a := c.period) ?_
    calc c.period * q ≤ c.period * q + r := Nat.le_add_right _ _
      _ < N * c.period := hn
      _ = c.period * N := Nat.mul_comm _ _
  have hm : (c.period * q + r) % c.period = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [Rules.steps_add, hstart q (Nat.le_of_lt hq), hm]
  exact (h q hq).2 r hr

end Redstone.Exhaustive.HopperClock
