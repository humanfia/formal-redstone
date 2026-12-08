import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `360 ≤ j < 390` (`periods_1_360`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 360. -/
def start_1_360 : Level := canon clock1 360

checkpoints c1p360 := sched1 from start_1_360

theorem period_1_360 : Period clock1 360 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_360 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p360_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_360) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_360).overflow = false
    rw [c1p360_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_360) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_360).overflow = false
    rw [c1p360_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_360) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_360).overflow = false
    rw [c1p360_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_360) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_360).overflow = false
    rw [c1p360_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_360) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_360).overflow = false
    rw [c1p360_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_360) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_360).overflow = false
    rw [c1p360_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_360) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_360).overflow = false
    rw [c1p360_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_360) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_360).overflow = false
    rw [c1p360_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_360) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_360).overflow = false
    rw [c1p360_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_360) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_360).overflow = false
    rw [c1p360_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_360) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_360).overflow = false
    rw [c1p360_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_360) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_360).overflow = false
    rw [c1p360_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_360) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_360).overflow = false
    rw [c1p360_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 361. -/
def start_1_361 : Level := canon clock1 361

checkpoints c1p361 := sched1 from start_1_361

theorem period_1_361 : Period clock1 361 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_361 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p361_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_361) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_361).overflow = false
    rw [c1p361_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_361) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_361).overflow = false
    rw [c1p361_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_361) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_361).overflow = false
    rw [c1p361_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_361) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_361).overflow = false
    rw [c1p361_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_361) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_361).overflow = false
    rw [c1p361_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_361) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_361).overflow = false
    rw [c1p361_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_361) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_361).overflow = false
    rw [c1p361_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_361) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_361).overflow = false
    rw [c1p361_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_361) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_361).overflow = false
    rw [c1p361_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_361) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_361).overflow = false
    rw [c1p361_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_361) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_361).overflow = false
    rw [c1p361_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_361) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_361).overflow = false
    rw [c1p361_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_361) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_361).overflow = false
    rw [c1p361_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 362. -/
def start_1_362 : Level := canon clock1 362

checkpoints c1p362 := sched1 from start_1_362

theorem period_1_362 : Period clock1 362 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_362 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p362_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_362) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_362).overflow = false
    rw [c1p362_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_362) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_362).overflow = false
    rw [c1p362_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_362) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_362).overflow = false
    rw [c1p362_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_362) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_362).overflow = false
    rw [c1p362_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_362) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_362).overflow = false
    rw [c1p362_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_362) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_362).overflow = false
    rw [c1p362_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_362) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_362).overflow = false
    rw [c1p362_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_362) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_362).overflow = false
    rw [c1p362_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_362) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_362).overflow = false
    rw [c1p362_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_362) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_362).overflow = false
    rw [c1p362_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_362) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_362).overflow = false
    rw [c1p362_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_362) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_362).overflow = false
    rw [c1p362_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_362) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_362).overflow = false
    rw [c1p362_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 363. -/
def start_1_363 : Level := canon clock1 363

checkpoints c1p363 := sched1 from start_1_363

theorem period_1_363 : Period clock1 363 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_363 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p363_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_363) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_363).overflow = false
    rw [c1p363_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_363) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_363).overflow = false
    rw [c1p363_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_363) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_363).overflow = false
    rw [c1p363_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_363) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_363).overflow = false
    rw [c1p363_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_363) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_363).overflow = false
    rw [c1p363_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_363) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_363).overflow = false
    rw [c1p363_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_363) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_363).overflow = false
    rw [c1p363_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_363) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_363).overflow = false
    rw [c1p363_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_363) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_363).overflow = false
    rw [c1p363_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_363) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_363).overflow = false
    rw [c1p363_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_363) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_363).overflow = false
    rw [c1p363_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_363) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_363).overflow = false
    rw [c1p363_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_363) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_363).overflow = false
    rw [c1p363_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 364. -/
def start_1_364 : Level := canon clock1 364

checkpoints c1p364 := sched1 from start_1_364

theorem period_1_364 : Period clock1 364 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_364 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p364_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_364) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_364).overflow = false
    rw [c1p364_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_364) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_364).overflow = false
    rw [c1p364_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_364) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_364).overflow = false
    rw [c1p364_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_364) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_364).overflow = false
    rw [c1p364_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_364) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_364).overflow = false
    rw [c1p364_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_364) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_364).overflow = false
    rw [c1p364_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_364) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_364).overflow = false
    rw [c1p364_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_364) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_364).overflow = false
    rw [c1p364_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_364) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_364).overflow = false
    rw [c1p364_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_364) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_364).overflow = false
    rw [c1p364_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_364) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_364).overflow = false
    rw [c1p364_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_364) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_364).overflow = false
    rw [c1p364_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_364) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_364).overflow = false
    rw [c1p364_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 365. -/
def start_1_365 : Level := canon clock1 365

checkpoints c1p365 := sched1 from start_1_365

theorem period_1_365 : Period clock1 365 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_365 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p365_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_365) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_365).overflow = false
    rw [c1p365_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_365) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_365).overflow = false
    rw [c1p365_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_365) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_365).overflow = false
    rw [c1p365_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_365) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_365).overflow = false
    rw [c1p365_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_365) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_365).overflow = false
    rw [c1p365_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_365) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_365).overflow = false
    rw [c1p365_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_365) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_365).overflow = false
    rw [c1p365_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_365) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_365).overflow = false
    rw [c1p365_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_365) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_365).overflow = false
    rw [c1p365_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_365) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_365).overflow = false
    rw [c1p365_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_365) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_365).overflow = false
    rw [c1p365_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_365) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_365).overflow = false
    rw [c1p365_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_365) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_365).overflow = false
    rw [c1p365_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 366. -/
def start_1_366 : Level := canon clock1 366

checkpoints c1p366 := sched1 from start_1_366

theorem period_1_366 : Period clock1 366 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_366 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p366_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_366) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_366).overflow = false
    rw [c1p366_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_366) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_366).overflow = false
    rw [c1p366_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_366) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_366).overflow = false
    rw [c1p366_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_366) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_366).overflow = false
    rw [c1p366_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_366) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_366).overflow = false
    rw [c1p366_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_366) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_366).overflow = false
    rw [c1p366_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_366) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_366).overflow = false
    rw [c1p366_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_366) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_366).overflow = false
    rw [c1p366_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_366) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_366).overflow = false
    rw [c1p366_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_366) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_366).overflow = false
    rw [c1p366_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_366) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_366).overflow = false
    rw [c1p366_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_366) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_366).overflow = false
    rw [c1p366_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_366) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_366).overflow = false
    rw [c1p366_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 367. -/
def start_1_367 : Level := canon clock1 367

checkpoints c1p367 := sched1 from start_1_367

theorem period_1_367 : Period clock1 367 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_367 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p367_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_367) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_367).overflow = false
    rw [c1p367_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_367) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_367).overflow = false
    rw [c1p367_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_367) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_367).overflow = false
    rw [c1p367_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_367) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_367).overflow = false
    rw [c1p367_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_367) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_367).overflow = false
    rw [c1p367_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_367) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_367).overflow = false
    rw [c1p367_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_367) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_367).overflow = false
    rw [c1p367_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_367) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_367).overflow = false
    rw [c1p367_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_367) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_367).overflow = false
    rw [c1p367_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_367) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_367).overflow = false
    rw [c1p367_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_367) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_367).overflow = false
    rw [c1p367_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_367) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_367).overflow = false
    rw [c1p367_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_367) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_367).overflow = false
    rw [c1p367_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 368. -/
def start_1_368 : Level := canon clock1 368

checkpoints c1p368 := sched1 from start_1_368

theorem period_1_368 : Period clock1 368 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_368 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p368_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_368) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_368).overflow = false
    rw [c1p368_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_368) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_368).overflow = false
    rw [c1p368_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_368) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_368).overflow = false
    rw [c1p368_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_368) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_368).overflow = false
    rw [c1p368_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_368) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_368).overflow = false
    rw [c1p368_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_368) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_368).overflow = false
    rw [c1p368_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_368) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_368).overflow = false
    rw [c1p368_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_368) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_368).overflow = false
    rw [c1p368_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_368) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_368).overflow = false
    rw [c1p368_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_368) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_368).overflow = false
    rw [c1p368_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_368) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_368).overflow = false
    rw [c1p368_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_368) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_368).overflow = false
    rw [c1p368_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_368) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_368).overflow = false
    rw [c1p368_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 369. -/
def start_1_369 : Level := canon clock1 369

checkpoints c1p369 := sched1 from start_1_369

theorem period_1_369 : Period clock1 369 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_369 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p369_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_369) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_369).overflow = false
    rw [c1p369_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_369) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_369).overflow = false
    rw [c1p369_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_369) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_369).overflow = false
    rw [c1p369_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_369) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_369).overflow = false
    rw [c1p369_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_369) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_369).overflow = false
    rw [c1p369_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_369) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_369).overflow = false
    rw [c1p369_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_369) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_369).overflow = false
    rw [c1p369_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_369) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_369).overflow = false
    rw [c1p369_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_369) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_369).overflow = false
    rw [c1p369_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_369) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_369).overflow = false
    rw [c1p369_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_369) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_369).overflow = false
    rw [c1p369_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_369) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_369).overflow = false
    rw [c1p369_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_369) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_369).overflow = false
    rw [c1p369_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 370. -/
def start_1_370 : Level := canon clock1 370

checkpoints c1p370 := sched1 from start_1_370

theorem period_1_370 : Period clock1 370 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_370 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p370_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_370) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_370).overflow = false
    rw [c1p370_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_370) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_370).overflow = false
    rw [c1p370_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_370) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_370).overflow = false
    rw [c1p370_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_370) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_370).overflow = false
    rw [c1p370_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_370) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_370).overflow = false
    rw [c1p370_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_370) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_370).overflow = false
    rw [c1p370_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_370) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_370).overflow = false
    rw [c1p370_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_370) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_370).overflow = false
    rw [c1p370_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_370) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_370).overflow = false
    rw [c1p370_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_370) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_370).overflow = false
    rw [c1p370_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_370) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_370).overflow = false
    rw [c1p370_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_370) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_370).overflow = false
    rw [c1p370_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_370) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_370).overflow = false
    rw [c1p370_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 371. -/
def start_1_371 : Level := canon clock1 371

checkpoints c1p371 := sched1 from start_1_371

theorem period_1_371 : Period clock1 371 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_371 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p371_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_371) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_371).overflow = false
    rw [c1p371_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_371) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_371).overflow = false
    rw [c1p371_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_371) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_371).overflow = false
    rw [c1p371_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_371) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_371).overflow = false
    rw [c1p371_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_371) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_371).overflow = false
    rw [c1p371_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_371) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_371).overflow = false
    rw [c1p371_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_371) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_371).overflow = false
    rw [c1p371_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_371) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_371).overflow = false
    rw [c1p371_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_371) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_371).overflow = false
    rw [c1p371_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_371) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_371).overflow = false
    rw [c1p371_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_371) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_371).overflow = false
    rw [c1p371_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_371) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_371).overflow = false
    rw [c1p371_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_371) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_371).overflow = false
    rw [c1p371_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 372. -/
def start_1_372 : Level := canon clock1 372

checkpoints c1p372 := sched1 from start_1_372

theorem period_1_372 : Period clock1 372 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_372 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p372_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_372) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_372).overflow = false
    rw [c1p372_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_372) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_372).overflow = false
    rw [c1p372_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_372) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_372).overflow = false
    rw [c1p372_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_372) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_372).overflow = false
    rw [c1p372_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_372) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_372).overflow = false
    rw [c1p372_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_372) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_372).overflow = false
    rw [c1p372_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_372) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_372).overflow = false
    rw [c1p372_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_372) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_372).overflow = false
    rw [c1p372_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_372) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_372).overflow = false
    rw [c1p372_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_372) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_372).overflow = false
    rw [c1p372_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_372) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_372).overflow = false
    rw [c1p372_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_372) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_372).overflow = false
    rw [c1p372_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_372) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_372).overflow = false
    rw [c1p372_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 373. -/
def start_1_373 : Level := canon clock1 373

checkpoints c1p373 := sched1 from start_1_373

theorem period_1_373 : Period clock1 373 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_373 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p373_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_373) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_373).overflow = false
    rw [c1p373_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_373) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_373).overflow = false
    rw [c1p373_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_373) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_373).overflow = false
    rw [c1p373_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_373) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_373).overflow = false
    rw [c1p373_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_373) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_373).overflow = false
    rw [c1p373_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_373) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_373).overflow = false
    rw [c1p373_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_373) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_373).overflow = false
    rw [c1p373_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_373) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_373).overflow = false
    rw [c1p373_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_373) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_373).overflow = false
    rw [c1p373_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_373) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_373).overflow = false
    rw [c1p373_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_373) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_373).overflow = false
    rw [c1p373_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_373) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_373).overflow = false
    rw [c1p373_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_373) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_373).overflow = false
    rw [c1p373_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 374. -/
def start_1_374 : Level := canon clock1 374

checkpoints c1p374 := sched1 from start_1_374

theorem period_1_374 : Period clock1 374 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_374 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p374_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_374) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_374).overflow = false
    rw [c1p374_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_374) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_374).overflow = false
    rw [c1p374_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_374) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_374).overflow = false
    rw [c1p374_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_374) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_374).overflow = false
    rw [c1p374_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_374) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_374).overflow = false
    rw [c1p374_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_374) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_374).overflow = false
    rw [c1p374_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_374) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_374).overflow = false
    rw [c1p374_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_374) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_374).overflow = false
    rw [c1p374_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_374) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_374).overflow = false
    rw [c1p374_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_374) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_374).overflow = false
    rw [c1p374_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_374) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_374).overflow = false
    rw [c1p374_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_374) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_374).overflow = false
    rw [c1p374_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_374) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_374).overflow = false
    rw [c1p374_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 375. -/
def start_1_375 : Level := canon clock1 375

checkpoints c1p375 := sched1 from start_1_375

theorem period_1_375 : Period clock1 375 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_375 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p375_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_375) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_375).overflow = false
    rw [c1p375_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_375) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_375).overflow = false
    rw [c1p375_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_375) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_375).overflow = false
    rw [c1p375_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_375) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_375).overflow = false
    rw [c1p375_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_375) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_375).overflow = false
    rw [c1p375_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_375) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_375).overflow = false
    rw [c1p375_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_375) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_375).overflow = false
    rw [c1p375_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_375) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_375).overflow = false
    rw [c1p375_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_375) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_375).overflow = false
    rw [c1p375_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_375) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_375).overflow = false
    rw [c1p375_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_375) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_375).overflow = false
    rw [c1p375_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_375) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_375).overflow = false
    rw [c1p375_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_375) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_375).overflow = false
    rw [c1p375_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 376. -/
def start_1_376 : Level := canon clock1 376

checkpoints c1p376 := sched1 from start_1_376

theorem period_1_376 : Period clock1 376 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_376 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p376_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_376) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_376).overflow = false
    rw [c1p376_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_376) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_376).overflow = false
    rw [c1p376_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_376) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_376).overflow = false
    rw [c1p376_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_376) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_376).overflow = false
    rw [c1p376_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_376) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_376).overflow = false
    rw [c1p376_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_376) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_376).overflow = false
    rw [c1p376_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_376) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_376).overflow = false
    rw [c1p376_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_376) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_376).overflow = false
    rw [c1p376_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_376) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_376).overflow = false
    rw [c1p376_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_376) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_376).overflow = false
    rw [c1p376_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_376) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_376).overflow = false
    rw [c1p376_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_376) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_376).overflow = false
    rw [c1p376_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_376) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_376).overflow = false
    rw [c1p376_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 377. -/
def start_1_377 : Level := canon clock1 377

checkpoints c1p377 := sched1 from start_1_377

theorem period_1_377 : Period clock1 377 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_377 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p377_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_377) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_377).overflow = false
    rw [c1p377_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_377) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_377).overflow = false
    rw [c1p377_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_377) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_377).overflow = false
    rw [c1p377_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_377) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_377).overflow = false
    rw [c1p377_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_377) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_377).overflow = false
    rw [c1p377_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_377) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_377).overflow = false
    rw [c1p377_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_377) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_377).overflow = false
    rw [c1p377_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_377) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_377).overflow = false
    rw [c1p377_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_377) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_377).overflow = false
    rw [c1p377_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_377) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_377).overflow = false
    rw [c1p377_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_377) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_377).overflow = false
    rw [c1p377_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_377) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_377).overflow = false
    rw [c1p377_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_377) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_377).overflow = false
    rw [c1p377_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 378. -/
def start_1_378 : Level := canon clock1 378

checkpoints c1p378 := sched1 from start_1_378

theorem period_1_378 : Period clock1 378 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_378 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p378_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_378) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_378).overflow = false
    rw [c1p378_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_378) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_378).overflow = false
    rw [c1p378_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_378) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_378).overflow = false
    rw [c1p378_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_378) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_378).overflow = false
    rw [c1p378_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_378) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_378).overflow = false
    rw [c1p378_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_378) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_378).overflow = false
    rw [c1p378_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_378) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_378).overflow = false
    rw [c1p378_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_378) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_378).overflow = false
    rw [c1p378_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_378) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_378).overflow = false
    rw [c1p378_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_378) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_378).overflow = false
    rw [c1p378_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_378) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_378).overflow = false
    rw [c1p378_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_378) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_378).overflow = false
    rw [c1p378_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_378) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_378).overflow = false
    rw [c1p378_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 379. -/
def start_1_379 : Level := canon clock1 379

checkpoints c1p379 := sched1 from start_1_379

theorem period_1_379 : Period clock1 379 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_379 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p379_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_379) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_379).overflow = false
    rw [c1p379_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_379) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_379).overflow = false
    rw [c1p379_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_379) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_379).overflow = false
    rw [c1p379_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_379) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_379).overflow = false
    rw [c1p379_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_379) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_379).overflow = false
    rw [c1p379_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_379) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_379).overflow = false
    rw [c1p379_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_379) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_379).overflow = false
    rw [c1p379_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_379) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_379).overflow = false
    rw [c1p379_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_379) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_379).overflow = false
    rw [c1p379_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_379) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_379).overflow = false
    rw [c1p379_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_379) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_379).overflow = false
    rw [c1p379_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_379) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_379).overflow = false
    rw [c1p379_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_379) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_379).overflow = false
    rw [c1p379_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 380. -/
def start_1_380 : Level := canon clock1 380

checkpoints c1p380 := sched1 from start_1_380

theorem period_1_380 : Period clock1 380 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_380 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p380_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_380) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_380).overflow = false
    rw [c1p380_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_380) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_380).overflow = false
    rw [c1p380_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_380) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_380).overflow = false
    rw [c1p380_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_380) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_380).overflow = false
    rw [c1p380_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_380) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_380).overflow = false
    rw [c1p380_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_380) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_380).overflow = false
    rw [c1p380_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_380) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_380).overflow = false
    rw [c1p380_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_380) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_380).overflow = false
    rw [c1p380_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_380) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_380).overflow = false
    rw [c1p380_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_380) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_380).overflow = false
    rw [c1p380_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_380) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_380).overflow = false
    rw [c1p380_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_380) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_380).overflow = false
    rw [c1p380_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_380) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_380).overflow = false
    rw [c1p380_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 381. -/
def start_1_381 : Level := canon clock1 381

checkpoints c1p381 := sched1 from start_1_381

theorem period_1_381 : Period clock1 381 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_381 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p381_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_381) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_381).overflow = false
    rw [c1p381_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_381) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_381).overflow = false
    rw [c1p381_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_381) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_381).overflow = false
    rw [c1p381_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_381) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_381).overflow = false
    rw [c1p381_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_381) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_381).overflow = false
    rw [c1p381_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_381) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_381).overflow = false
    rw [c1p381_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_381) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_381).overflow = false
    rw [c1p381_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_381) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_381).overflow = false
    rw [c1p381_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_381) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_381).overflow = false
    rw [c1p381_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_381) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_381).overflow = false
    rw [c1p381_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_381) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_381).overflow = false
    rw [c1p381_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_381) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_381).overflow = false
    rw [c1p381_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_381) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_381).overflow = false
    rw [c1p381_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 382. -/
def start_1_382 : Level := canon clock1 382

checkpoints c1p382 := sched1 from start_1_382

theorem period_1_382 : Period clock1 382 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_382 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p382_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_382) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_382).overflow = false
    rw [c1p382_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_382) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_382).overflow = false
    rw [c1p382_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_382) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_382).overflow = false
    rw [c1p382_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_382) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_382).overflow = false
    rw [c1p382_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_382) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_382).overflow = false
    rw [c1p382_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_382) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_382).overflow = false
    rw [c1p382_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_382) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_382).overflow = false
    rw [c1p382_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_382) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_382).overflow = false
    rw [c1p382_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_382) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_382).overflow = false
    rw [c1p382_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_382) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_382).overflow = false
    rw [c1p382_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_382) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_382).overflow = false
    rw [c1p382_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_382) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_382).overflow = false
    rw [c1p382_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_382) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_382).overflow = false
    rw [c1p382_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 383. -/
def start_1_383 : Level := canon clock1 383

checkpoints c1p383 := sched1 from start_1_383

theorem period_1_383 : Period clock1 383 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_383 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p383_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_383) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_383).overflow = false
    rw [c1p383_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_383) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_383).overflow = false
    rw [c1p383_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_383) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_383).overflow = false
    rw [c1p383_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_383) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_383).overflow = false
    rw [c1p383_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_383) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_383).overflow = false
    rw [c1p383_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_383) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_383).overflow = false
    rw [c1p383_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_383) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_383).overflow = false
    rw [c1p383_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_383) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_383).overflow = false
    rw [c1p383_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_383) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_383).overflow = false
    rw [c1p383_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_383) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_383).overflow = false
    rw [c1p383_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_383) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_383).overflow = false
    rw [c1p383_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_383) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_383).overflow = false
    rw [c1p383_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_383) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_383).overflow = false
    rw [c1p383_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 384. -/
def start_1_384 : Level := canon clock1 384

checkpoints c1p384 := sched1 from start_1_384

theorem period_1_384 : Period clock1 384 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_384 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p384_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_384) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_384).overflow = false
    rw [c1p384_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_384) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_384).overflow = false
    rw [c1p384_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_384) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_384).overflow = false
    rw [c1p384_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_384) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_384).overflow = false
    rw [c1p384_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_384) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_384).overflow = false
    rw [c1p384_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_384) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_384).overflow = false
    rw [c1p384_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_384) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_384).overflow = false
    rw [c1p384_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_384) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_384).overflow = false
    rw [c1p384_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_384) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_384).overflow = false
    rw [c1p384_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_384) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_384).overflow = false
    rw [c1p384_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_384) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_384).overflow = false
    rw [c1p384_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_384) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_384).overflow = false
    rw [c1p384_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_384) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_384).overflow = false
    rw [c1p384_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 385. -/
def start_1_385 : Level := canon clock1 385

checkpoints c1p385 := sched1 from start_1_385

theorem period_1_385 : Period clock1 385 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_385 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p385_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_385) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_385).overflow = false
    rw [c1p385_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_385) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_385).overflow = false
    rw [c1p385_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_385) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_385).overflow = false
    rw [c1p385_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_385) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_385).overflow = false
    rw [c1p385_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_385) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_385).overflow = false
    rw [c1p385_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_385) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_385).overflow = false
    rw [c1p385_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_385) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_385).overflow = false
    rw [c1p385_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_385) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_385).overflow = false
    rw [c1p385_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_385) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_385).overflow = false
    rw [c1p385_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_385) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_385).overflow = false
    rw [c1p385_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_385) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_385).overflow = false
    rw [c1p385_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_385) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_385).overflow = false
    rw [c1p385_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_385) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_385).overflow = false
    rw [c1p385_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 386. -/
def start_1_386 : Level := canon clock1 386

checkpoints c1p386 := sched1 from start_1_386

theorem period_1_386 : Period clock1 386 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_386 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p386_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_386) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_386).overflow = false
    rw [c1p386_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_386) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_386).overflow = false
    rw [c1p386_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_386) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_386).overflow = false
    rw [c1p386_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_386) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_386).overflow = false
    rw [c1p386_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_386) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_386).overflow = false
    rw [c1p386_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_386) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_386).overflow = false
    rw [c1p386_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_386) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_386).overflow = false
    rw [c1p386_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_386) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_386).overflow = false
    rw [c1p386_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_386) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_386).overflow = false
    rw [c1p386_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_386) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_386).overflow = false
    rw [c1p386_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_386) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_386).overflow = false
    rw [c1p386_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_386) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_386).overflow = false
    rw [c1p386_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_386) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_386).overflow = false
    rw [c1p386_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 387. -/
def start_1_387 : Level := canon clock1 387

checkpoints c1p387 := sched1 from start_1_387

theorem period_1_387 : Period clock1 387 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_387 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p387_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_387) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_387).overflow = false
    rw [c1p387_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_387) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_387).overflow = false
    rw [c1p387_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_387) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_387).overflow = false
    rw [c1p387_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_387) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_387).overflow = false
    rw [c1p387_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_387) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_387).overflow = false
    rw [c1p387_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_387) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_387).overflow = false
    rw [c1p387_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_387) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_387).overflow = false
    rw [c1p387_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_387) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_387).overflow = false
    rw [c1p387_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_387) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_387).overflow = false
    rw [c1p387_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_387) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_387).overflow = false
    rw [c1p387_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_387) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_387).overflow = false
    rw [c1p387_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_387) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_387).overflow = false
    rw [c1p387_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_387) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_387).overflow = false
    rw [c1p387_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 388. -/
def start_1_388 : Level := canon clock1 388

checkpoints c1p388 := sched1 from start_1_388

theorem period_1_388 : Period clock1 388 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_388 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p388_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_388) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_388).overflow = false
    rw [c1p388_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_388) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_388).overflow = false
    rw [c1p388_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_388) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_388).overflow = false
    rw [c1p388_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_388) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_388).overflow = false
    rw [c1p388_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_388) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_388).overflow = false
    rw [c1p388_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_388) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_388).overflow = false
    rw [c1p388_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_388) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_388).overflow = false
    rw [c1p388_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_388) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_388).overflow = false
    rw [c1p388_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_388) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_388).overflow = false
    rw [c1p388_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_388) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_388).overflow = false
    rw [c1p388_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_388) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_388).overflow = false
    rw [c1p388_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_388) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_388).overflow = false
    rw [c1p388_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_388) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_388).overflow = false
    rw [c1p388_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 389. -/
def start_1_389 : Level := canon clock1 389

checkpoints c1p389 := sched1 from start_1_389

theorem period_1_389 : Period clock1 389 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_389 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p389_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_389) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_389).overflow = false
    rw [c1p389_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_389) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_389).overflow = false
    rw [c1p389_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_389) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_389).overflow = false
    rw [c1p389_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_389) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_389).overflow = false
    rw [c1p389_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_389) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_389).overflow = false
    rw [c1p389_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_389) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_389).overflow = false
    rw [c1p389_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_389) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_389).overflow = false
    rw [c1p389_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_389) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_389).overflow = false
    rw [c1p389_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_389) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_389).overflow = false
    rw [c1p389_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_389) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_389).overflow = false
    rw [c1p389_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_389) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_389).overflow = false
    rw [c1p389_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_389) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_389).overflow = false
    rw [c1p389_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_389) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_389).overflow = false
    rw [c1p389_run_13]
    circuit_decide

theorem periods_1_360 (j : ℕ) (h1 : 360 ≤ j) (h2 : j < 390) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_360, period_1_361, period_1_362, period_1_363, period_1_364, period_1_365,
    period_1_366, period_1_367, period_1_368, period_1_369, period_1_370, period_1_371,
    period_1_372, period_1_373, period_1_374, period_1_375, period_1_376, period_1_377,
    period_1_378, period_1_379, period_1_380, period_1_381, period_1_382, period_1_383,
    period_1_384, period_1_385, period_1_386, period_1_387, period_1_388, period_1_389]

assert_standard_axioms periods_1_360

end Redstone.Exhaustive.HopperClock
