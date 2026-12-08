import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `360 ≤ j < 380` (`periods_2_360`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 360. -/
def start_2_360 : Level := canon clock2 360

checkpoints c2p360 := sched2 from start_2_360

theorem period_2_360 : Period clock2 360 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_360 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p360_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_360) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_360).overflow = false
    rw [c2p360_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_360) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_360).overflow = false
    rw [c2p360_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_360) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_360).overflow = false
    rw [c2p360_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_360) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_360).overflow = false
    rw [c2p360_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_360) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_360).overflow = false
    rw [c2p360_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_360) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_360).overflow = false
    rw [c2p360_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_360) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_360).overflow = false
    rw [c2p360_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_360) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_360).overflow = false
    rw [c2p360_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_360) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_360).overflow = false
    rw [c2p360_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_360) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_360).overflow = false
    rw [c2p360_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_360) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_360).overflow = false
    rw [c2p360_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_360) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_360).overflow = false
    rw [c2p360_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_360) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_360).overflow = false
    rw [c2p360_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_360) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_360).overflow = false
    rw [c2p360_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_360) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_360).overflow = false
    rw [c2p360_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_360) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_360).overflow = false
    rw [c2p360_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_360) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_360).overflow = false
    rw [c2p360_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_360) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_360).overflow = false
    rw [c2p360_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_360) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_360).overflow = false
    rw [c2p360_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 361. -/
def start_2_361 : Level := canon clock2 361

checkpoints c2p361 := sched2 from start_2_361

theorem period_2_361 : Period clock2 361 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_361 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p361_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_361) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_361).overflow = false
    rw [c2p361_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_361) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_361).overflow = false
    rw [c2p361_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_361) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_361).overflow = false
    rw [c2p361_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_361) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_361).overflow = false
    rw [c2p361_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_361) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_361).overflow = false
    rw [c2p361_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_361) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_361).overflow = false
    rw [c2p361_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_361) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_361).overflow = false
    rw [c2p361_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_361) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_361).overflow = false
    rw [c2p361_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_361) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_361).overflow = false
    rw [c2p361_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_361) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_361).overflow = false
    rw [c2p361_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_361) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_361).overflow = false
    rw [c2p361_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_361) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_361).overflow = false
    rw [c2p361_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_361) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_361).overflow = false
    rw [c2p361_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_361) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_361).overflow = false
    rw [c2p361_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_361) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_361).overflow = false
    rw [c2p361_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_361) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_361).overflow = false
    rw [c2p361_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_361) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_361).overflow = false
    rw [c2p361_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_361) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_361).overflow = false
    rw [c2p361_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_361) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_361).overflow = false
    rw [c2p361_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 362. -/
def start_2_362 : Level := canon clock2 362

checkpoints c2p362 := sched2 from start_2_362

theorem period_2_362 : Period clock2 362 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_362 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p362_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_362) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_362).overflow = false
    rw [c2p362_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_362) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_362).overflow = false
    rw [c2p362_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_362) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_362).overflow = false
    rw [c2p362_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_362) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_362).overflow = false
    rw [c2p362_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_362) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_362).overflow = false
    rw [c2p362_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_362) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_362).overflow = false
    rw [c2p362_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_362) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_362).overflow = false
    rw [c2p362_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_362) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_362).overflow = false
    rw [c2p362_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_362) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_362).overflow = false
    rw [c2p362_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_362) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_362).overflow = false
    rw [c2p362_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_362) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_362).overflow = false
    rw [c2p362_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_362) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_362).overflow = false
    rw [c2p362_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_362) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_362).overflow = false
    rw [c2p362_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_362) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_362).overflow = false
    rw [c2p362_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_362) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_362).overflow = false
    rw [c2p362_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_362) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_362).overflow = false
    rw [c2p362_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_362) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_362).overflow = false
    rw [c2p362_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_362) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_362).overflow = false
    rw [c2p362_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_362) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_362).overflow = false
    rw [c2p362_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 363. -/
def start_2_363 : Level := canon clock2 363

checkpoints c2p363 := sched2 from start_2_363

theorem period_2_363 : Period clock2 363 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_363 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p363_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_363) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_363).overflow = false
    rw [c2p363_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_363) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_363).overflow = false
    rw [c2p363_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_363) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_363).overflow = false
    rw [c2p363_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_363) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_363).overflow = false
    rw [c2p363_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_363) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_363).overflow = false
    rw [c2p363_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_363) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_363).overflow = false
    rw [c2p363_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_363) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_363).overflow = false
    rw [c2p363_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_363) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_363).overflow = false
    rw [c2p363_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_363) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_363).overflow = false
    rw [c2p363_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_363) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_363).overflow = false
    rw [c2p363_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_363) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_363).overflow = false
    rw [c2p363_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_363) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_363).overflow = false
    rw [c2p363_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_363) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_363).overflow = false
    rw [c2p363_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_363) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_363).overflow = false
    rw [c2p363_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_363) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_363).overflow = false
    rw [c2p363_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_363) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_363).overflow = false
    rw [c2p363_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_363) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_363).overflow = false
    rw [c2p363_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_363) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_363).overflow = false
    rw [c2p363_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_363) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_363).overflow = false
    rw [c2p363_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 364. -/
def start_2_364 : Level := canon clock2 364

checkpoints c2p364 := sched2 from start_2_364

theorem period_2_364 : Period clock2 364 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_364 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p364_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_364) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_364).overflow = false
    rw [c2p364_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_364) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_364).overflow = false
    rw [c2p364_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_364) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_364).overflow = false
    rw [c2p364_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_364) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_364).overflow = false
    rw [c2p364_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_364) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_364).overflow = false
    rw [c2p364_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_364) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_364).overflow = false
    rw [c2p364_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_364) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_364).overflow = false
    rw [c2p364_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_364) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_364).overflow = false
    rw [c2p364_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_364) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_364).overflow = false
    rw [c2p364_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_364) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_364).overflow = false
    rw [c2p364_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_364) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_364).overflow = false
    rw [c2p364_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_364) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_364).overflow = false
    rw [c2p364_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_364) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_364).overflow = false
    rw [c2p364_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_364) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_364).overflow = false
    rw [c2p364_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_364) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_364).overflow = false
    rw [c2p364_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_364) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_364).overflow = false
    rw [c2p364_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_364) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_364).overflow = false
    rw [c2p364_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_364) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_364).overflow = false
    rw [c2p364_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_364) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_364).overflow = false
    rw [c2p364_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 365. -/
def start_2_365 : Level := canon clock2 365

checkpoints c2p365 := sched2 from start_2_365

theorem period_2_365 : Period clock2 365 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_365 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p365_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_365) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_365).overflow = false
    rw [c2p365_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_365) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_365).overflow = false
    rw [c2p365_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_365) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_365).overflow = false
    rw [c2p365_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_365) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_365).overflow = false
    rw [c2p365_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_365) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_365).overflow = false
    rw [c2p365_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_365) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_365).overflow = false
    rw [c2p365_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_365) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_365).overflow = false
    rw [c2p365_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_365) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_365).overflow = false
    rw [c2p365_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_365) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_365).overflow = false
    rw [c2p365_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_365) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_365).overflow = false
    rw [c2p365_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_365) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_365).overflow = false
    rw [c2p365_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_365) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_365).overflow = false
    rw [c2p365_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_365) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_365).overflow = false
    rw [c2p365_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_365) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_365).overflow = false
    rw [c2p365_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_365) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_365).overflow = false
    rw [c2p365_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_365) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_365).overflow = false
    rw [c2p365_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_365) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_365).overflow = false
    rw [c2p365_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_365) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_365).overflow = false
    rw [c2p365_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_365) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_365).overflow = false
    rw [c2p365_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 366. -/
def start_2_366 : Level := canon clock2 366

checkpoints c2p366 := sched2 from start_2_366

theorem period_2_366 : Period clock2 366 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_366 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p366_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_366) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_366).overflow = false
    rw [c2p366_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_366) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_366).overflow = false
    rw [c2p366_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_366) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_366).overflow = false
    rw [c2p366_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_366) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_366).overflow = false
    rw [c2p366_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_366) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_366).overflow = false
    rw [c2p366_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_366) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_366).overflow = false
    rw [c2p366_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_366) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_366).overflow = false
    rw [c2p366_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_366) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_366).overflow = false
    rw [c2p366_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_366) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_366).overflow = false
    rw [c2p366_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_366) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_366).overflow = false
    rw [c2p366_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_366) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_366).overflow = false
    rw [c2p366_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_366) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_366).overflow = false
    rw [c2p366_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_366) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_366).overflow = false
    rw [c2p366_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_366) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_366).overflow = false
    rw [c2p366_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_366) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_366).overflow = false
    rw [c2p366_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_366) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_366).overflow = false
    rw [c2p366_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_366) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_366).overflow = false
    rw [c2p366_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_366) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_366).overflow = false
    rw [c2p366_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_366) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_366).overflow = false
    rw [c2p366_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 367. -/
def start_2_367 : Level := canon clock2 367

checkpoints c2p367 := sched2 from start_2_367

theorem period_2_367 : Period clock2 367 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_367 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p367_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_367) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_367).overflow = false
    rw [c2p367_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_367) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_367).overflow = false
    rw [c2p367_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_367) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_367).overflow = false
    rw [c2p367_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_367) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_367).overflow = false
    rw [c2p367_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_367) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_367).overflow = false
    rw [c2p367_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_367) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_367).overflow = false
    rw [c2p367_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_367) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_367).overflow = false
    rw [c2p367_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_367) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_367).overflow = false
    rw [c2p367_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_367) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_367).overflow = false
    rw [c2p367_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_367) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_367).overflow = false
    rw [c2p367_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_367) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_367).overflow = false
    rw [c2p367_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_367) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_367).overflow = false
    rw [c2p367_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_367) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_367).overflow = false
    rw [c2p367_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_367) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_367).overflow = false
    rw [c2p367_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_367) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_367).overflow = false
    rw [c2p367_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_367) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_367).overflow = false
    rw [c2p367_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_367) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_367).overflow = false
    rw [c2p367_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_367) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_367).overflow = false
    rw [c2p367_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_367) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_367).overflow = false
    rw [c2p367_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 368. -/
def start_2_368 : Level := canon clock2 368

checkpoints c2p368 := sched2 from start_2_368

theorem period_2_368 : Period clock2 368 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_368 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p368_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_368) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_368).overflow = false
    rw [c2p368_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_368) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_368).overflow = false
    rw [c2p368_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_368) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_368).overflow = false
    rw [c2p368_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_368) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_368).overflow = false
    rw [c2p368_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_368) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_368).overflow = false
    rw [c2p368_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_368) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_368).overflow = false
    rw [c2p368_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_368) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_368).overflow = false
    rw [c2p368_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_368) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_368).overflow = false
    rw [c2p368_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_368) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_368).overflow = false
    rw [c2p368_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_368) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_368).overflow = false
    rw [c2p368_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_368) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_368).overflow = false
    rw [c2p368_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_368) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_368).overflow = false
    rw [c2p368_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_368) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_368).overflow = false
    rw [c2p368_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_368) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_368).overflow = false
    rw [c2p368_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_368) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_368).overflow = false
    rw [c2p368_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_368) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_368).overflow = false
    rw [c2p368_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_368) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_368).overflow = false
    rw [c2p368_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_368) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_368).overflow = false
    rw [c2p368_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_368) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_368).overflow = false
    rw [c2p368_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 369. -/
def start_2_369 : Level := canon clock2 369

checkpoints c2p369 := sched2 from start_2_369

theorem period_2_369 : Period clock2 369 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_369 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p369_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_369) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_369).overflow = false
    rw [c2p369_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_369) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_369).overflow = false
    rw [c2p369_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_369) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_369).overflow = false
    rw [c2p369_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_369) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_369).overflow = false
    rw [c2p369_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_369) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_369).overflow = false
    rw [c2p369_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_369) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_369).overflow = false
    rw [c2p369_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_369) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_369).overflow = false
    rw [c2p369_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_369) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_369).overflow = false
    rw [c2p369_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_369) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_369).overflow = false
    rw [c2p369_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_369) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_369).overflow = false
    rw [c2p369_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_369) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_369).overflow = false
    rw [c2p369_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_369) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_369).overflow = false
    rw [c2p369_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_369) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_369).overflow = false
    rw [c2p369_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_369) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_369).overflow = false
    rw [c2p369_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_369) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_369).overflow = false
    rw [c2p369_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_369) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_369).overflow = false
    rw [c2p369_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_369) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_369).overflow = false
    rw [c2p369_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_369) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_369).overflow = false
    rw [c2p369_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_369) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_369).overflow = false
    rw [c2p369_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 370. -/
def start_2_370 : Level := canon clock2 370

checkpoints c2p370 := sched2 from start_2_370

theorem period_2_370 : Period clock2 370 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_370 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p370_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_370) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_370).overflow = false
    rw [c2p370_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_370) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_370).overflow = false
    rw [c2p370_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_370) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_370).overflow = false
    rw [c2p370_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_370) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_370).overflow = false
    rw [c2p370_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_370) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_370).overflow = false
    rw [c2p370_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_370) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_370).overflow = false
    rw [c2p370_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_370) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_370).overflow = false
    rw [c2p370_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_370) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_370).overflow = false
    rw [c2p370_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_370) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_370).overflow = false
    rw [c2p370_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_370) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_370).overflow = false
    rw [c2p370_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_370) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_370).overflow = false
    rw [c2p370_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_370) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_370).overflow = false
    rw [c2p370_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_370) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_370).overflow = false
    rw [c2p370_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_370) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_370).overflow = false
    rw [c2p370_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_370) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_370).overflow = false
    rw [c2p370_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_370) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_370).overflow = false
    rw [c2p370_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_370) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_370).overflow = false
    rw [c2p370_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_370) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_370).overflow = false
    rw [c2p370_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_370) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_370).overflow = false
    rw [c2p370_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 371. -/
def start_2_371 : Level := canon clock2 371

checkpoints c2p371 := sched2 from start_2_371

theorem period_2_371 : Period clock2 371 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_371 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p371_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_371) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_371).overflow = false
    rw [c2p371_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_371) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_371).overflow = false
    rw [c2p371_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_371) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_371).overflow = false
    rw [c2p371_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_371) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_371).overflow = false
    rw [c2p371_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_371) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_371).overflow = false
    rw [c2p371_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_371) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_371).overflow = false
    rw [c2p371_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_371) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_371).overflow = false
    rw [c2p371_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_371) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_371).overflow = false
    rw [c2p371_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_371) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_371).overflow = false
    rw [c2p371_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_371) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_371).overflow = false
    rw [c2p371_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_371) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_371).overflow = false
    rw [c2p371_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_371) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_371).overflow = false
    rw [c2p371_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_371) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_371).overflow = false
    rw [c2p371_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_371) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_371).overflow = false
    rw [c2p371_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_371) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_371).overflow = false
    rw [c2p371_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_371) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_371).overflow = false
    rw [c2p371_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_371) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_371).overflow = false
    rw [c2p371_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_371) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_371).overflow = false
    rw [c2p371_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_371) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_371).overflow = false
    rw [c2p371_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 372. -/
def start_2_372 : Level := canon clock2 372

checkpoints c2p372 := sched2 from start_2_372

theorem period_2_372 : Period clock2 372 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_372 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p372_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_372) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_372).overflow = false
    rw [c2p372_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_372) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_372).overflow = false
    rw [c2p372_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_372) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_372).overflow = false
    rw [c2p372_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_372) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_372).overflow = false
    rw [c2p372_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_372) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_372).overflow = false
    rw [c2p372_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_372) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_372).overflow = false
    rw [c2p372_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_372) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_372).overflow = false
    rw [c2p372_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_372) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_372).overflow = false
    rw [c2p372_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_372) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_372).overflow = false
    rw [c2p372_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_372) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_372).overflow = false
    rw [c2p372_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_372) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_372).overflow = false
    rw [c2p372_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_372) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_372).overflow = false
    rw [c2p372_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_372) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_372).overflow = false
    rw [c2p372_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_372) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_372).overflow = false
    rw [c2p372_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_372) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_372).overflow = false
    rw [c2p372_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_372) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_372).overflow = false
    rw [c2p372_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_372) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_372).overflow = false
    rw [c2p372_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_372) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_372).overflow = false
    rw [c2p372_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_372) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_372).overflow = false
    rw [c2p372_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 373. -/
def start_2_373 : Level := canon clock2 373

checkpoints c2p373 := sched2 from start_2_373

theorem period_2_373 : Period clock2 373 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_373 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p373_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_373) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_373).overflow = false
    rw [c2p373_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_373) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_373).overflow = false
    rw [c2p373_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_373) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_373).overflow = false
    rw [c2p373_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_373) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_373).overflow = false
    rw [c2p373_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_373) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_373).overflow = false
    rw [c2p373_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_373) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_373).overflow = false
    rw [c2p373_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_373) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_373).overflow = false
    rw [c2p373_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_373) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_373).overflow = false
    rw [c2p373_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_373) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_373).overflow = false
    rw [c2p373_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_373) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_373).overflow = false
    rw [c2p373_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_373) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_373).overflow = false
    rw [c2p373_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_373) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_373).overflow = false
    rw [c2p373_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_373) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_373).overflow = false
    rw [c2p373_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_373) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_373).overflow = false
    rw [c2p373_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_373) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_373).overflow = false
    rw [c2p373_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_373) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_373).overflow = false
    rw [c2p373_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_373) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_373).overflow = false
    rw [c2p373_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_373) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_373).overflow = false
    rw [c2p373_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_373) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_373).overflow = false
    rw [c2p373_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 374. -/
def start_2_374 : Level := canon clock2 374

checkpoints c2p374 := sched2 from start_2_374

theorem period_2_374 : Period clock2 374 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_374 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p374_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_374) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_374).overflow = false
    rw [c2p374_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_374) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_374).overflow = false
    rw [c2p374_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_374) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_374).overflow = false
    rw [c2p374_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_374) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_374).overflow = false
    rw [c2p374_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_374) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_374).overflow = false
    rw [c2p374_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_374) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_374).overflow = false
    rw [c2p374_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_374) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_374).overflow = false
    rw [c2p374_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_374) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_374).overflow = false
    rw [c2p374_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_374) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_374).overflow = false
    rw [c2p374_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_374) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_374).overflow = false
    rw [c2p374_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_374) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_374).overflow = false
    rw [c2p374_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_374) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_374).overflow = false
    rw [c2p374_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_374) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_374).overflow = false
    rw [c2p374_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_374) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_374).overflow = false
    rw [c2p374_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_374) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_374).overflow = false
    rw [c2p374_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_374) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_374).overflow = false
    rw [c2p374_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_374) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_374).overflow = false
    rw [c2p374_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_374) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_374).overflow = false
    rw [c2p374_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_374) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_374).overflow = false
    rw [c2p374_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 375. -/
def start_2_375 : Level := canon clock2 375

checkpoints c2p375 := sched2 from start_2_375

theorem period_2_375 : Period clock2 375 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_375 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p375_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_375) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_375).overflow = false
    rw [c2p375_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_375) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_375).overflow = false
    rw [c2p375_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_375) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_375).overflow = false
    rw [c2p375_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_375) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_375).overflow = false
    rw [c2p375_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_375) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_375).overflow = false
    rw [c2p375_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_375) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_375).overflow = false
    rw [c2p375_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_375) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_375).overflow = false
    rw [c2p375_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_375) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_375).overflow = false
    rw [c2p375_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_375) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_375).overflow = false
    rw [c2p375_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_375) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_375).overflow = false
    rw [c2p375_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_375) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_375).overflow = false
    rw [c2p375_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_375) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_375).overflow = false
    rw [c2p375_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_375) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_375).overflow = false
    rw [c2p375_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_375) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_375).overflow = false
    rw [c2p375_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_375) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_375).overflow = false
    rw [c2p375_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_375) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_375).overflow = false
    rw [c2p375_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_375) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_375).overflow = false
    rw [c2p375_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_375) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_375).overflow = false
    rw [c2p375_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_375) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_375).overflow = false
    rw [c2p375_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 376. -/
def start_2_376 : Level := canon clock2 376

checkpoints c2p376 := sched2 from start_2_376

theorem period_2_376 : Period clock2 376 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_376 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p376_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_376) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_376).overflow = false
    rw [c2p376_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_376) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_376).overflow = false
    rw [c2p376_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_376) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_376).overflow = false
    rw [c2p376_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_376) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_376).overflow = false
    rw [c2p376_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_376) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_376).overflow = false
    rw [c2p376_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_376) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_376).overflow = false
    rw [c2p376_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_376) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_376).overflow = false
    rw [c2p376_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_376) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_376).overflow = false
    rw [c2p376_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_376) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_376).overflow = false
    rw [c2p376_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_376) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_376).overflow = false
    rw [c2p376_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_376) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_376).overflow = false
    rw [c2p376_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_376) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_376).overflow = false
    rw [c2p376_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_376) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_376).overflow = false
    rw [c2p376_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_376) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_376).overflow = false
    rw [c2p376_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_376) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_376).overflow = false
    rw [c2p376_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_376) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_376).overflow = false
    rw [c2p376_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_376) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_376).overflow = false
    rw [c2p376_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_376) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_376).overflow = false
    rw [c2p376_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_376) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_376).overflow = false
    rw [c2p376_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 377. -/
def start_2_377 : Level := canon clock2 377

checkpoints c2p377 := sched2 from start_2_377

theorem period_2_377 : Period clock2 377 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_377 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p377_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_377) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_377).overflow = false
    rw [c2p377_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_377) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_377).overflow = false
    rw [c2p377_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_377) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_377).overflow = false
    rw [c2p377_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_377) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_377).overflow = false
    rw [c2p377_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_377) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_377).overflow = false
    rw [c2p377_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_377) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_377).overflow = false
    rw [c2p377_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_377) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_377).overflow = false
    rw [c2p377_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_377) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_377).overflow = false
    rw [c2p377_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_377) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_377).overflow = false
    rw [c2p377_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_377) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_377).overflow = false
    rw [c2p377_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_377) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_377).overflow = false
    rw [c2p377_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_377) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_377).overflow = false
    rw [c2p377_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_377) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_377).overflow = false
    rw [c2p377_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_377) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_377).overflow = false
    rw [c2p377_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_377) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_377).overflow = false
    rw [c2p377_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_377) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_377).overflow = false
    rw [c2p377_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_377) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_377).overflow = false
    rw [c2p377_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_377) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_377).overflow = false
    rw [c2p377_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_377) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_377).overflow = false
    rw [c2p377_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 378. -/
def start_2_378 : Level := canon clock2 378

checkpoints c2p378 := sched2 from start_2_378

theorem period_2_378 : Period clock2 378 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_378 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p378_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_378) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_378).overflow = false
    rw [c2p378_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_378) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_378).overflow = false
    rw [c2p378_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_378) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_378).overflow = false
    rw [c2p378_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_378) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_378).overflow = false
    rw [c2p378_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_378) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_378).overflow = false
    rw [c2p378_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_378) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_378).overflow = false
    rw [c2p378_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_378) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_378).overflow = false
    rw [c2p378_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_378) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_378).overflow = false
    rw [c2p378_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_378) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_378).overflow = false
    rw [c2p378_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_378) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_378).overflow = false
    rw [c2p378_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_378) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_378).overflow = false
    rw [c2p378_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_378) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_378).overflow = false
    rw [c2p378_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_378) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_378).overflow = false
    rw [c2p378_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_378) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_378).overflow = false
    rw [c2p378_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_378) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_378).overflow = false
    rw [c2p378_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_378) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_378).overflow = false
    rw [c2p378_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_378) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_378).overflow = false
    rw [c2p378_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_378) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_378).overflow = false
    rw [c2p378_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_378) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_378).overflow = false
    rw [c2p378_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 379. -/
def start_2_379 : Level := canon clock2 379

checkpoints c2p379 := sched2 from start_2_379

theorem period_2_379 : Period clock2 379 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_379 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p379_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_379) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_379).overflow = false
    rw [c2p379_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_379) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_379).overflow = false
    rw [c2p379_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_379) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_379).overflow = false
    rw [c2p379_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_379) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_379).overflow = false
    rw [c2p379_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_379) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_379).overflow = false
    rw [c2p379_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_379) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_379).overflow = false
    rw [c2p379_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_379) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_379).overflow = false
    rw [c2p379_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_379) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_379).overflow = false
    rw [c2p379_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_379) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_379).overflow = false
    rw [c2p379_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_379) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_379).overflow = false
    rw [c2p379_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_379) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_379).overflow = false
    rw [c2p379_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_379) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_379).overflow = false
    rw [c2p379_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_379) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_379).overflow = false
    rw [c2p379_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_379) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_379).overflow = false
    rw [c2p379_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_379) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_379).overflow = false
    rw [c2p379_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_379) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_379).overflow = false
    rw [c2p379_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_379) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_379).overflow = false
    rw [c2p379_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_379) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_379).overflow = false
    rw [c2p379_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_379) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_379).overflow = false
    rw [c2p379_run_19]
    circuit_decide

theorem periods_2_360 (j : ℕ) (h1 : 360 ≤ j) (h2 : j < 380) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_360, period_2_361, period_2_362, period_2_363, period_2_364, period_2_365,
    period_2_366, period_2_367, period_2_368, period_2_369, period_2_370, period_2_371,
    period_2_372, period_2_373, period_2_374, period_2_375, period_2_376, period_2_377,
    period_2_378, period_2_379]

assert_standard_axioms periods_2_360

end Redstone.Exhaustive.HopperClock
