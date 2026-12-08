import Mathlib.Tactic.IntervalCases
import RedstoneProps.HopperClockCycles
import RedstoneProps.QuiescentLevelStaysForever.Commands

/-!
# Etho's hopper clock over many periods: the statement, and the levels between the periods

The clock is the one of `formal/RedstoneProps/RedstoneProps/HopperClockCycles.lean` (two hoppers
that point into each other, two comparators, two sticky pistons that move a block of redstone over
the hopper to be locked), with one, two and three items. That file proves two periods game tick
by game tick and a cycle certificate of one period up to the random number generator. Here the
periods are followed further, each one checked by evaluation
(`formal/RedstoneProps/RedstoneProps/HopperClockKeepsPeriodTenThousandTicks/ Periods*/`): 720
periods with one item, 500 with two and 280 with three, some 10 000 game ticks each.

**The levels between the periods** (`canon c j`). After `j` periods the clock `c` is in the
level it is in at the start of the first period (`c.base`: the level after game tick 1 with one
item, after game tick 4 with two and three), moved on in time by `j` periods with `6 j` more
ticks scheduled (`Level.shift`, and the times the hoppers record moved on too,
`HopperClock.later`), with the random number generator advanced four times per period: each
of the four piston strokes of a period draws one number for the pitch of its sound.

**The statement** (`Runs`, in
`formal/RedstoneProps/RedstoneProps/HopperClockKeepsPeriodTenThousandTicks.lean`): for every game
tick `n` of the checked periods, what `HopperClock.observe` sees (is the block of redstone over the
left hopper, over the right hopper, how many items are in each hopper) is what it sees in game tick
`n % period` of the first period (`c.table`), the model has not hit one of its bounds in any of
these game ticks (`overflow = false`), and the whole level at the start of every checked period is
`canon c j` (whose `overflow` is that of `c.base`, `overflow_canon`, which is `false`).

What this is not: the clock for ever. Every period is evaluated for its own `j`; a statement for
every number of periods needs a game tick that commutes with the time shift on levels with
pistons next to hoppers, which no class of `formal/RedstoneProps/RedstoneProps/ShiftInvariance`
gives (`ContainerSignal/Overview.lean`, "Not yet proved").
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

section Commands

open Redstone.Exhaustive.Commands

/-- `hopper_periods k a b`, for the clock with `k` items of `hopperClocks` and a range `[a, b)`
of its periods: for every `j` with `a ≤ j < b` the level `start_k_j := canon clock<k> j`, its
period followed with `checkpoints` (`c<k>p<j>`, which gives `c<k>p<j>_run` and
`c<k>p<j>_run_i`), and `period_k_j : Period clock<k> j`, which reads the level at the end and
what `observe` sees in each game tick off the checkpoints; then
`periods_k_a : ∀ j, a ≤ j → j < b → Period clock<k> j`. The declarations are in
`Redstone.Exhaustive.HopperClock`. -/
elab "hopper_periods " k:num a:num b:num : command => do
  let (k, a, b) := (k.getNat, a.getNat, b.getNat)
  let c ← hopperClock k
  c.pieces.check s!"the hopper clock with {k} items" a b
  inNamespace `Redstone.Exhaustive.HopperClock do
    let sched := ident s!"sched{k}"
    let clock := ident s!"clock{k}"
    let p := lit c.period
    for j in [a:b] do
      let start := ident s!"start_{k}_{j}"
      let ck := s!"c{k}p{j}"
      run (← `(command| def $start : Level := canon $clock $(lit j)))
      addDoc s!"start_{k}_{j}"
        s!"The clock with {k} item{if k > 1 then "s" else ""} at the start of period {j}."
      run (← `(command| checkpoints $(ident ck) := $sched from $start))
      let mut cases : Array (Lean.TSyntax `tactic) := #[← `(tactic| · circuit_decide)]
      for i in [1:c.period] do
        let lv ← `(rules.runSchedule (List.take $(lit i) $sched) $start)
        cases := cases.push (← `(tactic|
          · change observe $lv = _ ∧ ($lv).overflow = false
            rw [$(ident s!"{ck}_run_{i}"):ident]
            circuit_decide))
      let proof ← tacticSeq <| #[
        ← `(tactic| refine ⟨?_, fun i hi => ?_⟩),
        ← `(tactic|
          · change rules.steps $p $start = _
            rw [← Rules.runSchedule_idle, ← show $sched = .idle $p from rfl,
              $(ident s!"{ck}_run"):ident]
            exact Level.eq_of_beqBlocks (by circuit_decide)),
        ← `(tactic| change i < $p at hi),
        ← `(tactic| rw [steps_eq_take' (s := $sched) rfl (Nat.le_of_lt hi)]),
        ← `(tactic| interval_cases i)] ++ cases
      run (← `(command|
        theorem $(ident s!"period_{k}_{j}") : Period $clock $(lit j) := by
          $proof))
    let v := ident "j"
    let periods : Array Lean.Term :=
      (List.range (b - a)).toArray.map fun i => ident s!"period_{k}_{a + i}"
    run (← `(command|
      theorem $(ident s!"periods_{k}_{a}") ($v : ℕ) ($(ident "h1") : $(lit a) ≤ $v)
          ($(ident "h2") : $v < $(lit b)) : Period $clock $v := by
        interval_cases $v
        exacts [$periods,*]))
    run (← `(command| assert_standard_axioms $(ident s!"periods_{k}_{a}")))

/-- `hopper_all_periods k`, for the clock with `k` items of `hopperClocks`: `checked<k>`, the
number of its periods that are checked, and `all_periods_k : ∀ j, j < checked<k> →
Period clock<k> j`, joined from the theorems `periods_k_a` of every range of its periods by case
analysis on the bounds. Each `periods_k_a` comes from the file `HopperClock/Periods<k>/P<a>.lean`;
the command fails, naming the imports, unless all of them are imported. -/
elab "hopper_all_periods " k:num : command => do
  let k := k.getNat
  let c ← hopperClock k
  inNamespace `Redstone.Exhaustive.HopperClock do
    let rs := c.pieces.ranges
    requireParts <| rs.map fun (a, _) =>
      (s!"periods_{k}_{a}", s!"RedstoneProps.HopperClockKeepsPeriodTenThousandTicks.Periods{k}.P{pad a 4}")
    let items := s!"{k} item{if k > 1 then "s" else ""}"
    let total := lit c.checked
    let checked := ident s!"checked{k}"
    run (← `(command| def $checked : ℕ := $total))
    addDoc s!"checked{k}" s!"The number of periods checked with {items}."
    let v := ident "j"
    let hhi := ident "hhi"
    let proof ← tacticSeq <|
      #[← `(tactic| change $v < $total at $hhi:ident)] ++
        (← joinProof v rs (fun a => ident s!"periods_{k}_{a}") (← `((Nat.zero_le $v))))
    run (← `(command|
      theorem $(ident s!"all_periods_{k}") ($v : ℕ) ($hhi : $v < $checked) :
          Period $(ident s!"clock{k}") $v := by
        $proof))
    addDoc s!"all_periods_{k}" s!"Every period `j < {c.checked}` of the clock with {items}."
    run (← `(command| assert_standard_axioms $(ident s!"all_periods_{k}")))

end Commands

end Redstone.Exhaustive.HopperClock
