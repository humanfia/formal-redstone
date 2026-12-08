import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `300 ≤ j < 330` (`periods_1_300`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 300. -/
def start_1_300 : Level := canon clock1 300

checkpoints c1p300 := sched1 from start_1_300

theorem period_1_300 : Period clock1 300 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_300 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p300_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_300) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_300).overflow = false
    rw [c1p300_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_300) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_300).overflow = false
    rw [c1p300_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_300) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_300).overflow = false
    rw [c1p300_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_300) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_300).overflow = false
    rw [c1p300_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_300) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_300).overflow = false
    rw [c1p300_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_300) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_300).overflow = false
    rw [c1p300_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_300) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_300).overflow = false
    rw [c1p300_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_300) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_300).overflow = false
    rw [c1p300_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_300) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_300).overflow = false
    rw [c1p300_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_300) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_300).overflow = false
    rw [c1p300_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_300) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_300).overflow = false
    rw [c1p300_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_300) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_300).overflow = false
    rw [c1p300_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_300) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_300).overflow = false
    rw [c1p300_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 301. -/
def start_1_301 : Level := canon clock1 301

checkpoints c1p301 := sched1 from start_1_301

theorem period_1_301 : Period clock1 301 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_301 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p301_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_301) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_301).overflow = false
    rw [c1p301_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_301) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_301).overflow = false
    rw [c1p301_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_301) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_301).overflow = false
    rw [c1p301_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_301) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_301).overflow = false
    rw [c1p301_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_301) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_301).overflow = false
    rw [c1p301_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_301) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_301).overflow = false
    rw [c1p301_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_301) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_301).overflow = false
    rw [c1p301_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_301) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_301).overflow = false
    rw [c1p301_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_301) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_301).overflow = false
    rw [c1p301_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_301) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_301).overflow = false
    rw [c1p301_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_301) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_301).overflow = false
    rw [c1p301_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_301) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_301).overflow = false
    rw [c1p301_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_301) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_301).overflow = false
    rw [c1p301_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 302. -/
def start_1_302 : Level := canon clock1 302

checkpoints c1p302 := sched1 from start_1_302

theorem period_1_302 : Period clock1 302 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_302 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p302_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_302) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_302).overflow = false
    rw [c1p302_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_302) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_302).overflow = false
    rw [c1p302_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_302) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_302).overflow = false
    rw [c1p302_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_302) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_302).overflow = false
    rw [c1p302_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_302) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_302).overflow = false
    rw [c1p302_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_302) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_302).overflow = false
    rw [c1p302_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_302) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_302).overflow = false
    rw [c1p302_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_302) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_302).overflow = false
    rw [c1p302_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_302) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_302).overflow = false
    rw [c1p302_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_302) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_302).overflow = false
    rw [c1p302_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_302) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_302).overflow = false
    rw [c1p302_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_302) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_302).overflow = false
    rw [c1p302_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_302) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_302).overflow = false
    rw [c1p302_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 303. -/
def start_1_303 : Level := canon clock1 303

checkpoints c1p303 := sched1 from start_1_303

theorem period_1_303 : Period clock1 303 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_303 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p303_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_303) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_303).overflow = false
    rw [c1p303_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_303) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_303).overflow = false
    rw [c1p303_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_303) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_303).overflow = false
    rw [c1p303_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_303) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_303).overflow = false
    rw [c1p303_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_303) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_303).overflow = false
    rw [c1p303_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_303) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_303).overflow = false
    rw [c1p303_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_303) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_303).overflow = false
    rw [c1p303_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_303) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_303).overflow = false
    rw [c1p303_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_303) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_303).overflow = false
    rw [c1p303_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_303) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_303).overflow = false
    rw [c1p303_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_303) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_303).overflow = false
    rw [c1p303_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_303) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_303).overflow = false
    rw [c1p303_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_303) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_303).overflow = false
    rw [c1p303_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 304. -/
def start_1_304 : Level := canon clock1 304

checkpoints c1p304 := sched1 from start_1_304

theorem period_1_304 : Period clock1 304 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_304 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p304_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_304) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_304).overflow = false
    rw [c1p304_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_304) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_304).overflow = false
    rw [c1p304_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_304) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_304).overflow = false
    rw [c1p304_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_304) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_304).overflow = false
    rw [c1p304_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_304) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_304).overflow = false
    rw [c1p304_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_304) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_304).overflow = false
    rw [c1p304_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_304) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_304).overflow = false
    rw [c1p304_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_304) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_304).overflow = false
    rw [c1p304_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_304) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_304).overflow = false
    rw [c1p304_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_304) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_304).overflow = false
    rw [c1p304_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_304) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_304).overflow = false
    rw [c1p304_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_304) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_304).overflow = false
    rw [c1p304_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_304) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_304).overflow = false
    rw [c1p304_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 305. -/
def start_1_305 : Level := canon clock1 305

checkpoints c1p305 := sched1 from start_1_305

theorem period_1_305 : Period clock1 305 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_305 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p305_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_305) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_305).overflow = false
    rw [c1p305_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_305) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_305).overflow = false
    rw [c1p305_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_305) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_305).overflow = false
    rw [c1p305_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_305) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_305).overflow = false
    rw [c1p305_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_305) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_305).overflow = false
    rw [c1p305_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_305) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_305).overflow = false
    rw [c1p305_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_305) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_305).overflow = false
    rw [c1p305_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_305) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_305).overflow = false
    rw [c1p305_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_305) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_305).overflow = false
    rw [c1p305_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_305) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_305).overflow = false
    rw [c1p305_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_305) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_305).overflow = false
    rw [c1p305_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_305) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_305).overflow = false
    rw [c1p305_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_305) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_305).overflow = false
    rw [c1p305_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 306. -/
def start_1_306 : Level := canon clock1 306

checkpoints c1p306 := sched1 from start_1_306

theorem period_1_306 : Period clock1 306 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_306 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p306_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_306) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_306).overflow = false
    rw [c1p306_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_306) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_306).overflow = false
    rw [c1p306_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_306) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_306).overflow = false
    rw [c1p306_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_306) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_306).overflow = false
    rw [c1p306_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_306) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_306).overflow = false
    rw [c1p306_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_306) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_306).overflow = false
    rw [c1p306_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_306) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_306).overflow = false
    rw [c1p306_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_306) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_306).overflow = false
    rw [c1p306_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_306) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_306).overflow = false
    rw [c1p306_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_306) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_306).overflow = false
    rw [c1p306_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_306) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_306).overflow = false
    rw [c1p306_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_306) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_306).overflow = false
    rw [c1p306_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_306) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_306).overflow = false
    rw [c1p306_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 307. -/
def start_1_307 : Level := canon clock1 307

checkpoints c1p307 := sched1 from start_1_307

theorem period_1_307 : Period clock1 307 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_307 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p307_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_307) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_307).overflow = false
    rw [c1p307_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_307) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_307).overflow = false
    rw [c1p307_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_307) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_307).overflow = false
    rw [c1p307_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_307) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_307).overflow = false
    rw [c1p307_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_307) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_307).overflow = false
    rw [c1p307_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_307) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_307).overflow = false
    rw [c1p307_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_307) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_307).overflow = false
    rw [c1p307_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_307) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_307).overflow = false
    rw [c1p307_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_307) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_307).overflow = false
    rw [c1p307_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_307) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_307).overflow = false
    rw [c1p307_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_307) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_307).overflow = false
    rw [c1p307_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_307) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_307).overflow = false
    rw [c1p307_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_307) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_307).overflow = false
    rw [c1p307_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 308. -/
def start_1_308 : Level := canon clock1 308

checkpoints c1p308 := sched1 from start_1_308

theorem period_1_308 : Period clock1 308 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_308 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p308_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_308) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_308).overflow = false
    rw [c1p308_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_308) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_308).overflow = false
    rw [c1p308_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_308) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_308).overflow = false
    rw [c1p308_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_308) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_308).overflow = false
    rw [c1p308_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_308) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_308).overflow = false
    rw [c1p308_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_308) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_308).overflow = false
    rw [c1p308_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_308) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_308).overflow = false
    rw [c1p308_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_308) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_308).overflow = false
    rw [c1p308_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_308) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_308).overflow = false
    rw [c1p308_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_308) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_308).overflow = false
    rw [c1p308_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_308) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_308).overflow = false
    rw [c1p308_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_308) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_308).overflow = false
    rw [c1p308_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_308) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_308).overflow = false
    rw [c1p308_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 309. -/
def start_1_309 : Level := canon clock1 309

checkpoints c1p309 := sched1 from start_1_309

theorem period_1_309 : Period clock1 309 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_309 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p309_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_309) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_309).overflow = false
    rw [c1p309_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_309) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_309).overflow = false
    rw [c1p309_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_309) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_309).overflow = false
    rw [c1p309_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_309) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_309).overflow = false
    rw [c1p309_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_309) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_309).overflow = false
    rw [c1p309_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_309) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_309).overflow = false
    rw [c1p309_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_309) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_309).overflow = false
    rw [c1p309_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_309) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_309).overflow = false
    rw [c1p309_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_309) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_309).overflow = false
    rw [c1p309_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_309) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_309).overflow = false
    rw [c1p309_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_309) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_309).overflow = false
    rw [c1p309_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_309) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_309).overflow = false
    rw [c1p309_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_309) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_309).overflow = false
    rw [c1p309_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 310. -/
def start_1_310 : Level := canon clock1 310

checkpoints c1p310 := sched1 from start_1_310

theorem period_1_310 : Period clock1 310 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_310 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p310_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_310) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_310).overflow = false
    rw [c1p310_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_310) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_310).overflow = false
    rw [c1p310_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_310) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_310).overflow = false
    rw [c1p310_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_310) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_310).overflow = false
    rw [c1p310_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_310) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_310).overflow = false
    rw [c1p310_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_310) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_310).overflow = false
    rw [c1p310_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_310) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_310).overflow = false
    rw [c1p310_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_310) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_310).overflow = false
    rw [c1p310_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_310) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_310).overflow = false
    rw [c1p310_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_310) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_310).overflow = false
    rw [c1p310_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_310) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_310).overflow = false
    rw [c1p310_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_310) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_310).overflow = false
    rw [c1p310_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_310) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_310).overflow = false
    rw [c1p310_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 311. -/
def start_1_311 : Level := canon clock1 311

checkpoints c1p311 := sched1 from start_1_311

theorem period_1_311 : Period clock1 311 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_311 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p311_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_311) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_311).overflow = false
    rw [c1p311_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_311) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_311).overflow = false
    rw [c1p311_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_311) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_311).overflow = false
    rw [c1p311_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_311) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_311).overflow = false
    rw [c1p311_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_311) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_311).overflow = false
    rw [c1p311_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_311) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_311).overflow = false
    rw [c1p311_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_311) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_311).overflow = false
    rw [c1p311_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_311) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_311).overflow = false
    rw [c1p311_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_311) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_311).overflow = false
    rw [c1p311_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_311) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_311).overflow = false
    rw [c1p311_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_311) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_311).overflow = false
    rw [c1p311_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_311) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_311).overflow = false
    rw [c1p311_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_311) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_311).overflow = false
    rw [c1p311_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 312. -/
def start_1_312 : Level := canon clock1 312

checkpoints c1p312 := sched1 from start_1_312

theorem period_1_312 : Period clock1 312 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_312 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p312_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_312) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_312).overflow = false
    rw [c1p312_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_312) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_312).overflow = false
    rw [c1p312_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_312) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_312).overflow = false
    rw [c1p312_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_312) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_312).overflow = false
    rw [c1p312_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_312) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_312).overflow = false
    rw [c1p312_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_312) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_312).overflow = false
    rw [c1p312_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_312) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_312).overflow = false
    rw [c1p312_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_312) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_312).overflow = false
    rw [c1p312_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_312) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_312).overflow = false
    rw [c1p312_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_312) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_312).overflow = false
    rw [c1p312_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_312) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_312).overflow = false
    rw [c1p312_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_312) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_312).overflow = false
    rw [c1p312_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_312) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_312).overflow = false
    rw [c1p312_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 313. -/
def start_1_313 : Level := canon clock1 313

checkpoints c1p313 := sched1 from start_1_313

theorem period_1_313 : Period clock1 313 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_313 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p313_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_313) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_313).overflow = false
    rw [c1p313_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_313) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_313).overflow = false
    rw [c1p313_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_313) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_313).overflow = false
    rw [c1p313_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_313) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_313).overflow = false
    rw [c1p313_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_313) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_313).overflow = false
    rw [c1p313_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_313) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_313).overflow = false
    rw [c1p313_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_313) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_313).overflow = false
    rw [c1p313_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_313) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_313).overflow = false
    rw [c1p313_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_313) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_313).overflow = false
    rw [c1p313_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_313) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_313).overflow = false
    rw [c1p313_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_313) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_313).overflow = false
    rw [c1p313_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_313) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_313).overflow = false
    rw [c1p313_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_313) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_313).overflow = false
    rw [c1p313_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 314. -/
def start_1_314 : Level := canon clock1 314

checkpoints c1p314 := sched1 from start_1_314

theorem period_1_314 : Period clock1 314 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_314 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p314_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_314) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_314).overflow = false
    rw [c1p314_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_314) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_314).overflow = false
    rw [c1p314_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_314) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_314).overflow = false
    rw [c1p314_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_314) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_314).overflow = false
    rw [c1p314_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_314) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_314).overflow = false
    rw [c1p314_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_314) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_314).overflow = false
    rw [c1p314_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_314) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_314).overflow = false
    rw [c1p314_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_314) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_314).overflow = false
    rw [c1p314_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_314) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_314).overflow = false
    rw [c1p314_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_314) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_314).overflow = false
    rw [c1p314_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_314) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_314).overflow = false
    rw [c1p314_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_314) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_314).overflow = false
    rw [c1p314_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_314) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_314).overflow = false
    rw [c1p314_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 315. -/
def start_1_315 : Level := canon clock1 315

checkpoints c1p315 := sched1 from start_1_315

theorem period_1_315 : Period clock1 315 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_315 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p315_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_315) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_315).overflow = false
    rw [c1p315_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_315) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_315).overflow = false
    rw [c1p315_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_315) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_315).overflow = false
    rw [c1p315_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_315) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_315).overflow = false
    rw [c1p315_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_315) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_315).overflow = false
    rw [c1p315_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_315) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_315).overflow = false
    rw [c1p315_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_315) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_315).overflow = false
    rw [c1p315_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_315) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_315).overflow = false
    rw [c1p315_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_315) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_315).overflow = false
    rw [c1p315_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_315) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_315).overflow = false
    rw [c1p315_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_315) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_315).overflow = false
    rw [c1p315_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_315) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_315).overflow = false
    rw [c1p315_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_315) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_315).overflow = false
    rw [c1p315_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 316. -/
def start_1_316 : Level := canon clock1 316

checkpoints c1p316 := sched1 from start_1_316

theorem period_1_316 : Period clock1 316 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_316 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p316_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_316) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_316).overflow = false
    rw [c1p316_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_316) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_316).overflow = false
    rw [c1p316_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_316) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_316).overflow = false
    rw [c1p316_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_316) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_316).overflow = false
    rw [c1p316_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_316) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_316).overflow = false
    rw [c1p316_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_316) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_316).overflow = false
    rw [c1p316_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_316) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_316).overflow = false
    rw [c1p316_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_316) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_316).overflow = false
    rw [c1p316_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_316) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_316).overflow = false
    rw [c1p316_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_316) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_316).overflow = false
    rw [c1p316_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_316) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_316).overflow = false
    rw [c1p316_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_316) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_316).overflow = false
    rw [c1p316_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_316) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_316).overflow = false
    rw [c1p316_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 317. -/
def start_1_317 : Level := canon clock1 317

checkpoints c1p317 := sched1 from start_1_317

theorem period_1_317 : Period clock1 317 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_317 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p317_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_317) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_317).overflow = false
    rw [c1p317_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_317) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_317).overflow = false
    rw [c1p317_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_317) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_317).overflow = false
    rw [c1p317_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_317) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_317).overflow = false
    rw [c1p317_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_317) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_317).overflow = false
    rw [c1p317_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_317) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_317).overflow = false
    rw [c1p317_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_317) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_317).overflow = false
    rw [c1p317_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_317) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_317).overflow = false
    rw [c1p317_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_317) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_317).overflow = false
    rw [c1p317_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_317) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_317).overflow = false
    rw [c1p317_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_317) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_317).overflow = false
    rw [c1p317_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_317) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_317).overflow = false
    rw [c1p317_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_317) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_317).overflow = false
    rw [c1p317_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 318. -/
def start_1_318 : Level := canon clock1 318

checkpoints c1p318 := sched1 from start_1_318

theorem period_1_318 : Period clock1 318 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_318 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p318_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_318) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_318).overflow = false
    rw [c1p318_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_318) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_318).overflow = false
    rw [c1p318_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_318) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_318).overflow = false
    rw [c1p318_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_318) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_318).overflow = false
    rw [c1p318_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_318) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_318).overflow = false
    rw [c1p318_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_318) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_318).overflow = false
    rw [c1p318_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_318) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_318).overflow = false
    rw [c1p318_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_318) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_318).overflow = false
    rw [c1p318_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_318) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_318).overflow = false
    rw [c1p318_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_318) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_318).overflow = false
    rw [c1p318_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_318) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_318).overflow = false
    rw [c1p318_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_318) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_318).overflow = false
    rw [c1p318_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_318) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_318).overflow = false
    rw [c1p318_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 319. -/
def start_1_319 : Level := canon clock1 319

checkpoints c1p319 := sched1 from start_1_319

theorem period_1_319 : Period clock1 319 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_319 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p319_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_319) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_319).overflow = false
    rw [c1p319_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_319) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_319).overflow = false
    rw [c1p319_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_319) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_319).overflow = false
    rw [c1p319_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_319) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_319).overflow = false
    rw [c1p319_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_319) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_319).overflow = false
    rw [c1p319_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_319) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_319).overflow = false
    rw [c1p319_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_319) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_319).overflow = false
    rw [c1p319_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_319) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_319).overflow = false
    rw [c1p319_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_319) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_319).overflow = false
    rw [c1p319_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_319) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_319).overflow = false
    rw [c1p319_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_319) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_319).overflow = false
    rw [c1p319_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_319) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_319).overflow = false
    rw [c1p319_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_319) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_319).overflow = false
    rw [c1p319_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 320. -/
def start_1_320 : Level := canon clock1 320

checkpoints c1p320 := sched1 from start_1_320

theorem period_1_320 : Period clock1 320 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_320 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p320_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_320) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_320).overflow = false
    rw [c1p320_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_320) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_320).overflow = false
    rw [c1p320_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_320) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_320).overflow = false
    rw [c1p320_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_320) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_320).overflow = false
    rw [c1p320_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_320) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_320).overflow = false
    rw [c1p320_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_320) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_320).overflow = false
    rw [c1p320_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_320) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_320).overflow = false
    rw [c1p320_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_320) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_320).overflow = false
    rw [c1p320_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_320) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_320).overflow = false
    rw [c1p320_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_320) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_320).overflow = false
    rw [c1p320_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_320) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_320).overflow = false
    rw [c1p320_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_320) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_320).overflow = false
    rw [c1p320_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_320) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_320).overflow = false
    rw [c1p320_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 321. -/
def start_1_321 : Level := canon clock1 321

checkpoints c1p321 := sched1 from start_1_321

theorem period_1_321 : Period clock1 321 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_321 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p321_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_321) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_321).overflow = false
    rw [c1p321_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_321) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_321).overflow = false
    rw [c1p321_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_321) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_321).overflow = false
    rw [c1p321_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_321) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_321).overflow = false
    rw [c1p321_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_321) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_321).overflow = false
    rw [c1p321_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_321) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_321).overflow = false
    rw [c1p321_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_321) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_321).overflow = false
    rw [c1p321_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_321) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_321).overflow = false
    rw [c1p321_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_321) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_321).overflow = false
    rw [c1p321_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_321) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_321).overflow = false
    rw [c1p321_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_321) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_321).overflow = false
    rw [c1p321_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_321) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_321).overflow = false
    rw [c1p321_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_321) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_321).overflow = false
    rw [c1p321_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 322. -/
def start_1_322 : Level := canon clock1 322

checkpoints c1p322 := sched1 from start_1_322

theorem period_1_322 : Period clock1 322 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_322 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p322_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_322) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_322).overflow = false
    rw [c1p322_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_322) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_322).overflow = false
    rw [c1p322_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_322) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_322).overflow = false
    rw [c1p322_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_322) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_322).overflow = false
    rw [c1p322_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_322) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_322).overflow = false
    rw [c1p322_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_322) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_322).overflow = false
    rw [c1p322_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_322) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_322).overflow = false
    rw [c1p322_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_322) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_322).overflow = false
    rw [c1p322_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_322) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_322).overflow = false
    rw [c1p322_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_322) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_322).overflow = false
    rw [c1p322_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_322) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_322).overflow = false
    rw [c1p322_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_322) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_322).overflow = false
    rw [c1p322_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_322) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_322).overflow = false
    rw [c1p322_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 323. -/
def start_1_323 : Level := canon clock1 323

checkpoints c1p323 := sched1 from start_1_323

theorem period_1_323 : Period clock1 323 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_323 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p323_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_323) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_323).overflow = false
    rw [c1p323_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_323) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_323).overflow = false
    rw [c1p323_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_323) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_323).overflow = false
    rw [c1p323_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_323) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_323).overflow = false
    rw [c1p323_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_323) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_323).overflow = false
    rw [c1p323_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_323) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_323).overflow = false
    rw [c1p323_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_323) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_323).overflow = false
    rw [c1p323_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_323) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_323).overflow = false
    rw [c1p323_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_323) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_323).overflow = false
    rw [c1p323_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_323) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_323).overflow = false
    rw [c1p323_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_323) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_323).overflow = false
    rw [c1p323_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_323) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_323).overflow = false
    rw [c1p323_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_323) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_323).overflow = false
    rw [c1p323_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 324. -/
def start_1_324 : Level := canon clock1 324

checkpoints c1p324 := sched1 from start_1_324

theorem period_1_324 : Period clock1 324 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_324 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p324_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_324) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_324).overflow = false
    rw [c1p324_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_324) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_324).overflow = false
    rw [c1p324_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_324) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_324).overflow = false
    rw [c1p324_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_324) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_324).overflow = false
    rw [c1p324_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_324) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_324).overflow = false
    rw [c1p324_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_324) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_324).overflow = false
    rw [c1p324_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_324) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_324).overflow = false
    rw [c1p324_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_324) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_324).overflow = false
    rw [c1p324_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_324) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_324).overflow = false
    rw [c1p324_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_324) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_324).overflow = false
    rw [c1p324_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_324) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_324).overflow = false
    rw [c1p324_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_324) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_324).overflow = false
    rw [c1p324_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_324) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_324).overflow = false
    rw [c1p324_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 325. -/
def start_1_325 : Level := canon clock1 325

checkpoints c1p325 := sched1 from start_1_325

theorem period_1_325 : Period clock1 325 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_325 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p325_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_325) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_325).overflow = false
    rw [c1p325_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_325) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_325).overflow = false
    rw [c1p325_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_325) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_325).overflow = false
    rw [c1p325_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_325) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_325).overflow = false
    rw [c1p325_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_325) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_325).overflow = false
    rw [c1p325_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_325) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_325).overflow = false
    rw [c1p325_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_325) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_325).overflow = false
    rw [c1p325_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_325) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_325).overflow = false
    rw [c1p325_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_325) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_325).overflow = false
    rw [c1p325_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_325) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_325).overflow = false
    rw [c1p325_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_325) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_325).overflow = false
    rw [c1p325_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_325) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_325).overflow = false
    rw [c1p325_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_325) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_325).overflow = false
    rw [c1p325_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 326. -/
def start_1_326 : Level := canon clock1 326

checkpoints c1p326 := sched1 from start_1_326

theorem period_1_326 : Period clock1 326 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_326 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p326_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_326) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_326).overflow = false
    rw [c1p326_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_326) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_326).overflow = false
    rw [c1p326_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_326) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_326).overflow = false
    rw [c1p326_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_326) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_326).overflow = false
    rw [c1p326_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_326) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_326).overflow = false
    rw [c1p326_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_326) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_326).overflow = false
    rw [c1p326_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_326) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_326).overflow = false
    rw [c1p326_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_326) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_326).overflow = false
    rw [c1p326_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_326) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_326).overflow = false
    rw [c1p326_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_326) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_326).overflow = false
    rw [c1p326_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_326) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_326).overflow = false
    rw [c1p326_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_326) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_326).overflow = false
    rw [c1p326_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_326) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_326).overflow = false
    rw [c1p326_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 327. -/
def start_1_327 : Level := canon clock1 327

checkpoints c1p327 := sched1 from start_1_327

theorem period_1_327 : Period clock1 327 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_327 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p327_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_327) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_327).overflow = false
    rw [c1p327_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_327) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_327).overflow = false
    rw [c1p327_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_327) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_327).overflow = false
    rw [c1p327_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_327) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_327).overflow = false
    rw [c1p327_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_327) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_327).overflow = false
    rw [c1p327_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_327) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_327).overflow = false
    rw [c1p327_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_327) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_327).overflow = false
    rw [c1p327_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_327) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_327).overflow = false
    rw [c1p327_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_327) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_327).overflow = false
    rw [c1p327_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_327) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_327).overflow = false
    rw [c1p327_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_327) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_327).overflow = false
    rw [c1p327_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_327) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_327).overflow = false
    rw [c1p327_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_327) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_327).overflow = false
    rw [c1p327_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 328. -/
def start_1_328 : Level := canon clock1 328

checkpoints c1p328 := sched1 from start_1_328

theorem period_1_328 : Period clock1 328 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_328 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p328_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_328) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_328).overflow = false
    rw [c1p328_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_328) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_328).overflow = false
    rw [c1p328_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_328) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_328).overflow = false
    rw [c1p328_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_328) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_328).overflow = false
    rw [c1p328_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_328) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_328).overflow = false
    rw [c1p328_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_328) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_328).overflow = false
    rw [c1p328_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_328) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_328).overflow = false
    rw [c1p328_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_328) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_328).overflow = false
    rw [c1p328_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_328) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_328).overflow = false
    rw [c1p328_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_328) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_328).overflow = false
    rw [c1p328_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_328) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_328).overflow = false
    rw [c1p328_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_328) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_328).overflow = false
    rw [c1p328_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_328) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_328).overflow = false
    rw [c1p328_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 329. -/
def start_1_329 : Level := canon clock1 329

checkpoints c1p329 := sched1 from start_1_329

theorem period_1_329 : Period clock1 329 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_329 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p329_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_329) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_329).overflow = false
    rw [c1p329_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_329) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_329).overflow = false
    rw [c1p329_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_329) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_329).overflow = false
    rw [c1p329_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_329) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_329).overflow = false
    rw [c1p329_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_329) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_329).overflow = false
    rw [c1p329_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_329) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_329).overflow = false
    rw [c1p329_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_329) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_329).overflow = false
    rw [c1p329_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_329) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_329).overflow = false
    rw [c1p329_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_329) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_329).overflow = false
    rw [c1p329_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_329) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_329).overflow = false
    rw [c1p329_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_329) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_329).overflow = false
    rw [c1p329_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_329) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_329).overflow = false
    rw [c1p329_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_329) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_329).overflow = false
    rw [c1p329_run_13]
    circuit_decide

theorem periods_1_300 (j : ℕ) (h1 : 300 ≤ j) (h2 : j < 330) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_300, period_1_301, period_1_302, period_1_303, period_1_304, period_1_305,
    period_1_306, period_1_307, period_1_308, period_1_309, period_1_310, period_1_311,
    period_1_312, period_1_313, period_1_314, period_1_315, period_1_316, period_1_317,
    period_1_318, period_1_319, period_1_320, period_1_321, period_1_322, period_1_323,
    period_1_324, period_1_325, period_1_326, period_1_327, period_1_328, period_1_329]

assert_standard_axioms periods_1_300

end Redstone.Exhaustive.HopperClock
