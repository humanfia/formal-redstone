import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `330 ≤ j < 360` (`periods_1_330`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 330. -/
def start_1_330 : Level := canon clock1 330

checkpoints c1p330 := sched1 from start_1_330

theorem period_1_330 : Period clock1 330 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_330 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p330_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_330) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_330).overflow = false
    rw [c1p330_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_330) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_330).overflow = false
    rw [c1p330_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_330) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_330).overflow = false
    rw [c1p330_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_330) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_330).overflow = false
    rw [c1p330_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_330) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_330).overflow = false
    rw [c1p330_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_330) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_330).overflow = false
    rw [c1p330_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_330) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_330).overflow = false
    rw [c1p330_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_330) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_330).overflow = false
    rw [c1p330_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_330) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_330).overflow = false
    rw [c1p330_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_330) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_330).overflow = false
    rw [c1p330_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_330) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_330).overflow = false
    rw [c1p330_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_330) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_330).overflow = false
    rw [c1p330_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_330) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_330).overflow = false
    rw [c1p330_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 331. -/
def start_1_331 : Level := canon clock1 331

checkpoints c1p331 := sched1 from start_1_331

theorem period_1_331 : Period clock1 331 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_331 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p331_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_331) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_331).overflow = false
    rw [c1p331_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_331) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_331).overflow = false
    rw [c1p331_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_331) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_331).overflow = false
    rw [c1p331_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_331) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_331).overflow = false
    rw [c1p331_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_331) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_331).overflow = false
    rw [c1p331_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_331) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_331).overflow = false
    rw [c1p331_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_331) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_331).overflow = false
    rw [c1p331_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_331) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_331).overflow = false
    rw [c1p331_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_331) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_331).overflow = false
    rw [c1p331_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_331) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_331).overflow = false
    rw [c1p331_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_331) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_331).overflow = false
    rw [c1p331_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_331) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_331).overflow = false
    rw [c1p331_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_331) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_331).overflow = false
    rw [c1p331_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 332. -/
def start_1_332 : Level := canon clock1 332

checkpoints c1p332 := sched1 from start_1_332

theorem period_1_332 : Period clock1 332 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_332 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p332_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_332) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_332).overflow = false
    rw [c1p332_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_332) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_332).overflow = false
    rw [c1p332_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_332) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_332).overflow = false
    rw [c1p332_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_332) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_332).overflow = false
    rw [c1p332_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_332) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_332).overflow = false
    rw [c1p332_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_332) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_332).overflow = false
    rw [c1p332_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_332) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_332).overflow = false
    rw [c1p332_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_332) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_332).overflow = false
    rw [c1p332_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_332) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_332).overflow = false
    rw [c1p332_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_332) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_332).overflow = false
    rw [c1p332_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_332) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_332).overflow = false
    rw [c1p332_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_332) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_332).overflow = false
    rw [c1p332_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_332) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_332).overflow = false
    rw [c1p332_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 333. -/
def start_1_333 : Level := canon clock1 333

checkpoints c1p333 := sched1 from start_1_333

theorem period_1_333 : Period clock1 333 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_333 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p333_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_333) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_333).overflow = false
    rw [c1p333_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_333) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_333).overflow = false
    rw [c1p333_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_333) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_333).overflow = false
    rw [c1p333_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_333) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_333).overflow = false
    rw [c1p333_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_333) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_333).overflow = false
    rw [c1p333_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_333) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_333).overflow = false
    rw [c1p333_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_333) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_333).overflow = false
    rw [c1p333_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_333) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_333).overflow = false
    rw [c1p333_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_333) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_333).overflow = false
    rw [c1p333_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_333) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_333).overflow = false
    rw [c1p333_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_333) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_333).overflow = false
    rw [c1p333_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_333) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_333).overflow = false
    rw [c1p333_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_333) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_333).overflow = false
    rw [c1p333_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 334. -/
def start_1_334 : Level := canon clock1 334

checkpoints c1p334 := sched1 from start_1_334

theorem period_1_334 : Period clock1 334 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_334 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p334_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_334) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_334).overflow = false
    rw [c1p334_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_334) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_334).overflow = false
    rw [c1p334_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_334) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_334).overflow = false
    rw [c1p334_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_334) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_334).overflow = false
    rw [c1p334_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_334) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_334).overflow = false
    rw [c1p334_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_334) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_334).overflow = false
    rw [c1p334_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_334) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_334).overflow = false
    rw [c1p334_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_334) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_334).overflow = false
    rw [c1p334_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_334) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_334).overflow = false
    rw [c1p334_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_334) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_334).overflow = false
    rw [c1p334_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_334) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_334).overflow = false
    rw [c1p334_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_334) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_334).overflow = false
    rw [c1p334_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_334) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_334).overflow = false
    rw [c1p334_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 335. -/
def start_1_335 : Level := canon clock1 335

checkpoints c1p335 := sched1 from start_1_335

theorem period_1_335 : Period clock1 335 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_335 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p335_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_335) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_335).overflow = false
    rw [c1p335_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_335) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_335).overflow = false
    rw [c1p335_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_335) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_335).overflow = false
    rw [c1p335_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_335) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_335).overflow = false
    rw [c1p335_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_335) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_335).overflow = false
    rw [c1p335_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_335) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_335).overflow = false
    rw [c1p335_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_335) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_335).overflow = false
    rw [c1p335_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_335) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_335).overflow = false
    rw [c1p335_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_335) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_335).overflow = false
    rw [c1p335_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_335) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_335).overflow = false
    rw [c1p335_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_335) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_335).overflow = false
    rw [c1p335_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_335) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_335).overflow = false
    rw [c1p335_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_335) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_335).overflow = false
    rw [c1p335_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 336. -/
def start_1_336 : Level := canon clock1 336

checkpoints c1p336 := sched1 from start_1_336

theorem period_1_336 : Period clock1 336 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_336 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p336_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_336) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_336).overflow = false
    rw [c1p336_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_336) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_336).overflow = false
    rw [c1p336_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_336) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_336).overflow = false
    rw [c1p336_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_336) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_336).overflow = false
    rw [c1p336_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_336) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_336).overflow = false
    rw [c1p336_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_336) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_336).overflow = false
    rw [c1p336_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_336) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_336).overflow = false
    rw [c1p336_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_336) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_336).overflow = false
    rw [c1p336_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_336) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_336).overflow = false
    rw [c1p336_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_336) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_336).overflow = false
    rw [c1p336_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_336) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_336).overflow = false
    rw [c1p336_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_336) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_336).overflow = false
    rw [c1p336_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_336) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_336).overflow = false
    rw [c1p336_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 337. -/
def start_1_337 : Level := canon clock1 337

checkpoints c1p337 := sched1 from start_1_337

theorem period_1_337 : Period clock1 337 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_337 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p337_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_337) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_337).overflow = false
    rw [c1p337_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_337) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_337).overflow = false
    rw [c1p337_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_337) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_337).overflow = false
    rw [c1p337_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_337) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_337).overflow = false
    rw [c1p337_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_337) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_337).overflow = false
    rw [c1p337_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_337) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_337).overflow = false
    rw [c1p337_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_337) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_337).overflow = false
    rw [c1p337_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_337) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_337).overflow = false
    rw [c1p337_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_337) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_337).overflow = false
    rw [c1p337_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_337) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_337).overflow = false
    rw [c1p337_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_337) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_337).overflow = false
    rw [c1p337_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_337) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_337).overflow = false
    rw [c1p337_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_337) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_337).overflow = false
    rw [c1p337_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 338. -/
def start_1_338 : Level := canon clock1 338

checkpoints c1p338 := sched1 from start_1_338

theorem period_1_338 : Period clock1 338 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_338 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p338_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_338) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_338).overflow = false
    rw [c1p338_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_338) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_338).overflow = false
    rw [c1p338_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_338) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_338).overflow = false
    rw [c1p338_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_338) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_338).overflow = false
    rw [c1p338_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_338) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_338).overflow = false
    rw [c1p338_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_338) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_338).overflow = false
    rw [c1p338_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_338) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_338).overflow = false
    rw [c1p338_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_338) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_338).overflow = false
    rw [c1p338_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_338) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_338).overflow = false
    rw [c1p338_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_338) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_338).overflow = false
    rw [c1p338_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_338) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_338).overflow = false
    rw [c1p338_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_338) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_338).overflow = false
    rw [c1p338_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_338) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_338).overflow = false
    rw [c1p338_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 339. -/
def start_1_339 : Level := canon clock1 339

checkpoints c1p339 := sched1 from start_1_339

theorem period_1_339 : Period clock1 339 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_339 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p339_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_339) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_339).overflow = false
    rw [c1p339_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_339) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_339).overflow = false
    rw [c1p339_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_339) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_339).overflow = false
    rw [c1p339_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_339) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_339).overflow = false
    rw [c1p339_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_339) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_339).overflow = false
    rw [c1p339_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_339) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_339).overflow = false
    rw [c1p339_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_339) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_339).overflow = false
    rw [c1p339_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_339) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_339).overflow = false
    rw [c1p339_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_339) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_339).overflow = false
    rw [c1p339_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_339) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_339).overflow = false
    rw [c1p339_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_339) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_339).overflow = false
    rw [c1p339_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_339) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_339).overflow = false
    rw [c1p339_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_339) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_339).overflow = false
    rw [c1p339_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 340. -/
def start_1_340 : Level := canon clock1 340

checkpoints c1p340 := sched1 from start_1_340

theorem period_1_340 : Period clock1 340 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_340 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p340_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_340) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_340).overflow = false
    rw [c1p340_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_340) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_340).overflow = false
    rw [c1p340_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_340) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_340).overflow = false
    rw [c1p340_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_340) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_340).overflow = false
    rw [c1p340_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_340) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_340).overflow = false
    rw [c1p340_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_340) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_340).overflow = false
    rw [c1p340_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_340) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_340).overflow = false
    rw [c1p340_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_340) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_340).overflow = false
    rw [c1p340_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_340) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_340).overflow = false
    rw [c1p340_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_340) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_340).overflow = false
    rw [c1p340_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_340) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_340).overflow = false
    rw [c1p340_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_340) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_340).overflow = false
    rw [c1p340_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_340) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_340).overflow = false
    rw [c1p340_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 341. -/
def start_1_341 : Level := canon clock1 341

checkpoints c1p341 := sched1 from start_1_341

theorem period_1_341 : Period clock1 341 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_341 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p341_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_341) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_341).overflow = false
    rw [c1p341_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_341) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_341).overflow = false
    rw [c1p341_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_341) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_341).overflow = false
    rw [c1p341_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_341) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_341).overflow = false
    rw [c1p341_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_341) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_341).overflow = false
    rw [c1p341_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_341) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_341).overflow = false
    rw [c1p341_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_341) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_341).overflow = false
    rw [c1p341_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_341) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_341).overflow = false
    rw [c1p341_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_341) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_341).overflow = false
    rw [c1p341_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_341) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_341).overflow = false
    rw [c1p341_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_341) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_341).overflow = false
    rw [c1p341_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_341) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_341).overflow = false
    rw [c1p341_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_341) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_341).overflow = false
    rw [c1p341_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 342. -/
def start_1_342 : Level := canon clock1 342

checkpoints c1p342 := sched1 from start_1_342

theorem period_1_342 : Period clock1 342 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_342 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p342_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_342) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_342).overflow = false
    rw [c1p342_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_342) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_342).overflow = false
    rw [c1p342_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_342) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_342).overflow = false
    rw [c1p342_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_342) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_342).overflow = false
    rw [c1p342_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_342) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_342).overflow = false
    rw [c1p342_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_342) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_342).overflow = false
    rw [c1p342_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_342) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_342).overflow = false
    rw [c1p342_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_342) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_342).overflow = false
    rw [c1p342_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_342) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_342).overflow = false
    rw [c1p342_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_342) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_342).overflow = false
    rw [c1p342_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_342) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_342).overflow = false
    rw [c1p342_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_342) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_342).overflow = false
    rw [c1p342_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_342) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_342).overflow = false
    rw [c1p342_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 343. -/
def start_1_343 : Level := canon clock1 343

checkpoints c1p343 := sched1 from start_1_343

theorem period_1_343 : Period clock1 343 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_343 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p343_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_343) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_343).overflow = false
    rw [c1p343_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_343) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_343).overflow = false
    rw [c1p343_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_343) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_343).overflow = false
    rw [c1p343_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_343) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_343).overflow = false
    rw [c1p343_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_343) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_343).overflow = false
    rw [c1p343_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_343) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_343).overflow = false
    rw [c1p343_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_343) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_343).overflow = false
    rw [c1p343_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_343) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_343).overflow = false
    rw [c1p343_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_343) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_343).overflow = false
    rw [c1p343_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_343) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_343).overflow = false
    rw [c1p343_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_343) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_343).overflow = false
    rw [c1p343_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_343) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_343).overflow = false
    rw [c1p343_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_343) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_343).overflow = false
    rw [c1p343_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 344. -/
def start_1_344 : Level := canon clock1 344

checkpoints c1p344 := sched1 from start_1_344

theorem period_1_344 : Period clock1 344 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_344 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p344_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_344) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_344).overflow = false
    rw [c1p344_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_344) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_344).overflow = false
    rw [c1p344_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_344) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_344).overflow = false
    rw [c1p344_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_344) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_344).overflow = false
    rw [c1p344_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_344) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_344).overflow = false
    rw [c1p344_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_344) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_344).overflow = false
    rw [c1p344_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_344) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_344).overflow = false
    rw [c1p344_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_344) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_344).overflow = false
    rw [c1p344_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_344) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_344).overflow = false
    rw [c1p344_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_344) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_344).overflow = false
    rw [c1p344_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_344) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_344).overflow = false
    rw [c1p344_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_344) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_344).overflow = false
    rw [c1p344_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_344) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_344).overflow = false
    rw [c1p344_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 345. -/
def start_1_345 : Level := canon clock1 345

checkpoints c1p345 := sched1 from start_1_345

theorem period_1_345 : Period clock1 345 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_345 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p345_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_345) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_345).overflow = false
    rw [c1p345_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_345) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_345).overflow = false
    rw [c1p345_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_345) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_345).overflow = false
    rw [c1p345_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_345) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_345).overflow = false
    rw [c1p345_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_345) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_345).overflow = false
    rw [c1p345_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_345) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_345).overflow = false
    rw [c1p345_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_345) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_345).overflow = false
    rw [c1p345_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_345) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_345).overflow = false
    rw [c1p345_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_345) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_345).overflow = false
    rw [c1p345_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_345) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_345).overflow = false
    rw [c1p345_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_345) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_345).overflow = false
    rw [c1p345_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_345) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_345).overflow = false
    rw [c1p345_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_345) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_345).overflow = false
    rw [c1p345_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 346. -/
def start_1_346 : Level := canon clock1 346

checkpoints c1p346 := sched1 from start_1_346

theorem period_1_346 : Period clock1 346 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_346 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p346_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_346) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_346).overflow = false
    rw [c1p346_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_346) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_346).overflow = false
    rw [c1p346_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_346) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_346).overflow = false
    rw [c1p346_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_346) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_346).overflow = false
    rw [c1p346_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_346) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_346).overflow = false
    rw [c1p346_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_346) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_346).overflow = false
    rw [c1p346_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_346) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_346).overflow = false
    rw [c1p346_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_346) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_346).overflow = false
    rw [c1p346_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_346) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_346).overflow = false
    rw [c1p346_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_346) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_346).overflow = false
    rw [c1p346_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_346) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_346).overflow = false
    rw [c1p346_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_346) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_346).overflow = false
    rw [c1p346_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_346) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_346).overflow = false
    rw [c1p346_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 347. -/
def start_1_347 : Level := canon clock1 347

checkpoints c1p347 := sched1 from start_1_347

theorem period_1_347 : Period clock1 347 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_347 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p347_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_347) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_347).overflow = false
    rw [c1p347_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_347) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_347).overflow = false
    rw [c1p347_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_347) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_347).overflow = false
    rw [c1p347_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_347) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_347).overflow = false
    rw [c1p347_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_347) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_347).overflow = false
    rw [c1p347_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_347) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_347).overflow = false
    rw [c1p347_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_347) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_347).overflow = false
    rw [c1p347_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_347) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_347).overflow = false
    rw [c1p347_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_347) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_347).overflow = false
    rw [c1p347_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_347) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_347).overflow = false
    rw [c1p347_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_347) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_347).overflow = false
    rw [c1p347_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_347) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_347).overflow = false
    rw [c1p347_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_347) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_347).overflow = false
    rw [c1p347_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 348. -/
def start_1_348 : Level := canon clock1 348

checkpoints c1p348 := sched1 from start_1_348

theorem period_1_348 : Period clock1 348 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_348 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p348_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_348) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_348).overflow = false
    rw [c1p348_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_348) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_348).overflow = false
    rw [c1p348_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_348) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_348).overflow = false
    rw [c1p348_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_348) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_348).overflow = false
    rw [c1p348_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_348) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_348).overflow = false
    rw [c1p348_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_348) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_348).overflow = false
    rw [c1p348_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_348) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_348).overflow = false
    rw [c1p348_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_348) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_348).overflow = false
    rw [c1p348_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_348) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_348).overflow = false
    rw [c1p348_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_348) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_348).overflow = false
    rw [c1p348_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_348) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_348).overflow = false
    rw [c1p348_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_348) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_348).overflow = false
    rw [c1p348_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_348) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_348).overflow = false
    rw [c1p348_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 349. -/
def start_1_349 : Level := canon clock1 349

checkpoints c1p349 := sched1 from start_1_349

theorem period_1_349 : Period clock1 349 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_349 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p349_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_349) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_349).overflow = false
    rw [c1p349_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_349) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_349).overflow = false
    rw [c1p349_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_349) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_349).overflow = false
    rw [c1p349_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_349) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_349).overflow = false
    rw [c1p349_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_349) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_349).overflow = false
    rw [c1p349_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_349) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_349).overflow = false
    rw [c1p349_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_349) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_349).overflow = false
    rw [c1p349_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_349) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_349).overflow = false
    rw [c1p349_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_349) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_349).overflow = false
    rw [c1p349_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_349) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_349).overflow = false
    rw [c1p349_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_349) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_349).overflow = false
    rw [c1p349_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_349) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_349).overflow = false
    rw [c1p349_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_349) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_349).overflow = false
    rw [c1p349_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 350. -/
def start_1_350 : Level := canon clock1 350

checkpoints c1p350 := sched1 from start_1_350

theorem period_1_350 : Period clock1 350 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_350 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p350_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_350) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_350).overflow = false
    rw [c1p350_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_350) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_350).overflow = false
    rw [c1p350_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_350) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_350).overflow = false
    rw [c1p350_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_350) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_350).overflow = false
    rw [c1p350_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_350) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_350).overflow = false
    rw [c1p350_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_350) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_350).overflow = false
    rw [c1p350_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_350) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_350).overflow = false
    rw [c1p350_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_350) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_350).overflow = false
    rw [c1p350_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_350) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_350).overflow = false
    rw [c1p350_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_350) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_350).overflow = false
    rw [c1p350_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_350) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_350).overflow = false
    rw [c1p350_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_350) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_350).overflow = false
    rw [c1p350_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_350) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_350).overflow = false
    rw [c1p350_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 351. -/
def start_1_351 : Level := canon clock1 351

checkpoints c1p351 := sched1 from start_1_351

theorem period_1_351 : Period clock1 351 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_351 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p351_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_351) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_351).overflow = false
    rw [c1p351_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_351) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_351).overflow = false
    rw [c1p351_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_351) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_351).overflow = false
    rw [c1p351_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_351) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_351).overflow = false
    rw [c1p351_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_351) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_351).overflow = false
    rw [c1p351_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_351) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_351).overflow = false
    rw [c1p351_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_351) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_351).overflow = false
    rw [c1p351_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_351) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_351).overflow = false
    rw [c1p351_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_351) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_351).overflow = false
    rw [c1p351_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_351) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_351).overflow = false
    rw [c1p351_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_351) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_351).overflow = false
    rw [c1p351_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_351) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_351).overflow = false
    rw [c1p351_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_351) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_351).overflow = false
    rw [c1p351_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 352. -/
def start_1_352 : Level := canon clock1 352

checkpoints c1p352 := sched1 from start_1_352

theorem period_1_352 : Period clock1 352 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_352 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p352_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_352) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_352).overflow = false
    rw [c1p352_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_352) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_352).overflow = false
    rw [c1p352_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_352) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_352).overflow = false
    rw [c1p352_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_352) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_352).overflow = false
    rw [c1p352_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_352) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_352).overflow = false
    rw [c1p352_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_352) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_352).overflow = false
    rw [c1p352_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_352) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_352).overflow = false
    rw [c1p352_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_352) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_352).overflow = false
    rw [c1p352_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_352) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_352).overflow = false
    rw [c1p352_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_352) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_352).overflow = false
    rw [c1p352_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_352) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_352).overflow = false
    rw [c1p352_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_352) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_352).overflow = false
    rw [c1p352_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_352) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_352).overflow = false
    rw [c1p352_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 353. -/
def start_1_353 : Level := canon clock1 353

checkpoints c1p353 := sched1 from start_1_353

theorem period_1_353 : Period clock1 353 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_353 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p353_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_353) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_353).overflow = false
    rw [c1p353_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_353) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_353).overflow = false
    rw [c1p353_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_353) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_353).overflow = false
    rw [c1p353_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_353) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_353).overflow = false
    rw [c1p353_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_353) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_353).overflow = false
    rw [c1p353_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_353) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_353).overflow = false
    rw [c1p353_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_353) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_353).overflow = false
    rw [c1p353_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_353) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_353).overflow = false
    rw [c1p353_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_353) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_353).overflow = false
    rw [c1p353_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_353) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_353).overflow = false
    rw [c1p353_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_353) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_353).overflow = false
    rw [c1p353_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_353) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_353).overflow = false
    rw [c1p353_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_353) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_353).overflow = false
    rw [c1p353_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 354. -/
def start_1_354 : Level := canon clock1 354

checkpoints c1p354 := sched1 from start_1_354

theorem period_1_354 : Period clock1 354 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_354 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p354_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_354) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_354).overflow = false
    rw [c1p354_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_354) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_354).overflow = false
    rw [c1p354_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_354) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_354).overflow = false
    rw [c1p354_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_354) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_354).overflow = false
    rw [c1p354_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_354) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_354).overflow = false
    rw [c1p354_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_354) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_354).overflow = false
    rw [c1p354_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_354) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_354).overflow = false
    rw [c1p354_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_354) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_354).overflow = false
    rw [c1p354_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_354) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_354).overflow = false
    rw [c1p354_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_354) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_354).overflow = false
    rw [c1p354_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_354) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_354).overflow = false
    rw [c1p354_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_354) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_354).overflow = false
    rw [c1p354_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_354) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_354).overflow = false
    rw [c1p354_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 355. -/
def start_1_355 : Level := canon clock1 355

checkpoints c1p355 := sched1 from start_1_355

theorem period_1_355 : Period clock1 355 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_355 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p355_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_355) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_355).overflow = false
    rw [c1p355_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_355) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_355).overflow = false
    rw [c1p355_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_355) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_355).overflow = false
    rw [c1p355_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_355) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_355).overflow = false
    rw [c1p355_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_355) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_355).overflow = false
    rw [c1p355_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_355) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_355).overflow = false
    rw [c1p355_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_355) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_355).overflow = false
    rw [c1p355_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_355) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_355).overflow = false
    rw [c1p355_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_355) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_355).overflow = false
    rw [c1p355_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_355) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_355).overflow = false
    rw [c1p355_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_355) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_355).overflow = false
    rw [c1p355_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_355) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_355).overflow = false
    rw [c1p355_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_355) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_355).overflow = false
    rw [c1p355_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 356. -/
def start_1_356 : Level := canon clock1 356

checkpoints c1p356 := sched1 from start_1_356

theorem period_1_356 : Period clock1 356 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_356 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p356_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_356) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_356).overflow = false
    rw [c1p356_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_356) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_356).overflow = false
    rw [c1p356_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_356) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_356).overflow = false
    rw [c1p356_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_356) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_356).overflow = false
    rw [c1p356_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_356) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_356).overflow = false
    rw [c1p356_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_356) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_356).overflow = false
    rw [c1p356_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_356) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_356).overflow = false
    rw [c1p356_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_356) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_356).overflow = false
    rw [c1p356_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_356) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_356).overflow = false
    rw [c1p356_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_356) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_356).overflow = false
    rw [c1p356_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_356) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_356).overflow = false
    rw [c1p356_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_356) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_356).overflow = false
    rw [c1p356_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_356) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_356).overflow = false
    rw [c1p356_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 357. -/
def start_1_357 : Level := canon clock1 357

checkpoints c1p357 := sched1 from start_1_357

theorem period_1_357 : Period clock1 357 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_357 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p357_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_357) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_357).overflow = false
    rw [c1p357_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_357) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_357).overflow = false
    rw [c1p357_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_357) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_357).overflow = false
    rw [c1p357_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_357) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_357).overflow = false
    rw [c1p357_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_357) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_357).overflow = false
    rw [c1p357_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_357) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_357).overflow = false
    rw [c1p357_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_357) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_357).overflow = false
    rw [c1p357_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_357) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_357).overflow = false
    rw [c1p357_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_357) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_357).overflow = false
    rw [c1p357_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_357) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_357).overflow = false
    rw [c1p357_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_357) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_357).overflow = false
    rw [c1p357_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_357) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_357).overflow = false
    rw [c1p357_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_357) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_357).overflow = false
    rw [c1p357_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 358. -/
def start_1_358 : Level := canon clock1 358

checkpoints c1p358 := sched1 from start_1_358

theorem period_1_358 : Period clock1 358 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_358 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p358_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_358) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_358).overflow = false
    rw [c1p358_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_358) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_358).overflow = false
    rw [c1p358_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_358) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_358).overflow = false
    rw [c1p358_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_358) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_358).overflow = false
    rw [c1p358_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_358) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_358).overflow = false
    rw [c1p358_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_358) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_358).overflow = false
    rw [c1p358_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_358) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_358).overflow = false
    rw [c1p358_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_358) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_358).overflow = false
    rw [c1p358_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_358) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_358).overflow = false
    rw [c1p358_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_358) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_358).overflow = false
    rw [c1p358_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_358) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_358).overflow = false
    rw [c1p358_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_358) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_358).overflow = false
    rw [c1p358_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_358) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_358).overflow = false
    rw [c1p358_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 359. -/
def start_1_359 : Level := canon clock1 359

checkpoints c1p359 := sched1 from start_1_359

theorem period_1_359 : Period clock1 359 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_359 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p359_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_359) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_359).overflow = false
    rw [c1p359_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_359) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_359).overflow = false
    rw [c1p359_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_359) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_359).overflow = false
    rw [c1p359_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_359) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_359).overflow = false
    rw [c1p359_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_359) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_359).overflow = false
    rw [c1p359_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_359) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_359).overflow = false
    rw [c1p359_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_359) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_359).overflow = false
    rw [c1p359_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_359) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_359).overflow = false
    rw [c1p359_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_359) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_359).overflow = false
    rw [c1p359_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_359) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_359).overflow = false
    rw [c1p359_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_359) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_359).overflow = false
    rw [c1p359_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_359) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_359).overflow = false
    rw [c1p359_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_359) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_359).overflow = false
    rw [c1p359_run_13]
    circuit_decide

theorem periods_1_330 (j : ℕ) (h1 : 330 ≤ j) (h2 : j < 360) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_330, period_1_331, period_1_332, period_1_333, period_1_334, period_1_335,
    period_1_336, period_1_337, period_1_338, period_1_339, period_1_340, period_1_341,
    period_1_342, period_1_343, period_1_344, period_1_345, period_1_346, period_1_347,
    period_1_348, period_1_349, period_1_350, period_1_351, period_1_352, period_1_353,
    period_1_354, period_1_355, period_1_356, period_1_357, period_1_358, period_1_359]

assert_standard_axioms periods_1_330

end Redstone.Exhaustive.HopperClock
