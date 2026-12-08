import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `540 ≤ j < 570` (`periods_1_540`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 540. -/
def start_1_540 : Level := canon clock1 540

checkpoints c1p540 := sched1 from start_1_540

theorem period_1_540 : Period clock1 540 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_540 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p540_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_540) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_540).overflow = false
    rw [c1p540_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_540) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_540).overflow = false
    rw [c1p540_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_540) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_540).overflow = false
    rw [c1p540_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_540) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_540).overflow = false
    rw [c1p540_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_540) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_540).overflow = false
    rw [c1p540_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_540) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_540).overflow = false
    rw [c1p540_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_540) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_540).overflow = false
    rw [c1p540_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_540) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_540).overflow = false
    rw [c1p540_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_540) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_540).overflow = false
    rw [c1p540_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_540) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_540).overflow = false
    rw [c1p540_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_540) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_540).overflow = false
    rw [c1p540_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_540) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_540).overflow = false
    rw [c1p540_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_540) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_540).overflow = false
    rw [c1p540_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 541. -/
def start_1_541 : Level := canon clock1 541

checkpoints c1p541 := sched1 from start_1_541

theorem period_1_541 : Period clock1 541 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_541 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p541_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_541) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_541).overflow = false
    rw [c1p541_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_541) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_541).overflow = false
    rw [c1p541_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_541) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_541).overflow = false
    rw [c1p541_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_541) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_541).overflow = false
    rw [c1p541_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_541) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_541).overflow = false
    rw [c1p541_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_541) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_541).overflow = false
    rw [c1p541_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_541) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_541).overflow = false
    rw [c1p541_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_541) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_541).overflow = false
    rw [c1p541_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_541) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_541).overflow = false
    rw [c1p541_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_541) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_541).overflow = false
    rw [c1p541_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_541) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_541).overflow = false
    rw [c1p541_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_541) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_541).overflow = false
    rw [c1p541_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_541) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_541).overflow = false
    rw [c1p541_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 542. -/
def start_1_542 : Level := canon clock1 542

checkpoints c1p542 := sched1 from start_1_542

theorem period_1_542 : Period clock1 542 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_542 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p542_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_542) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_542).overflow = false
    rw [c1p542_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_542) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_542).overflow = false
    rw [c1p542_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_542) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_542).overflow = false
    rw [c1p542_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_542) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_542).overflow = false
    rw [c1p542_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_542) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_542).overflow = false
    rw [c1p542_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_542) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_542).overflow = false
    rw [c1p542_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_542) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_542).overflow = false
    rw [c1p542_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_542) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_542).overflow = false
    rw [c1p542_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_542) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_542).overflow = false
    rw [c1p542_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_542) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_542).overflow = false
    rw [c1p542_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_542) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_542).overflow = false
    rw [c1p542_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_542) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_542).overflow = false
    rw [c1p542_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_542) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_542).overflow = false
    rw [c1p542_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 543. -/
def start_1_543 : Level := canon clock1 543

checkpoints c1p543 := sched1 from start_1_543

theorem period_1_543 : Period clock1 543 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_543 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p543_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_543) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_543).overflow = false
    rw [c1p543_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_543) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_543).overflow = false
    rw [c1p543_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_543) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_543).overflow = false
    rw [c1p543_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_543) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_543).overflow = false
    rw [c1p543_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_543) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_543).overflow = false
    rw [c1p543_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_543) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_543).overflow = false
    rw [c1p543_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_543) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_543).overflow = false
    rw [c1p543_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_543) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_543).overflow = false
    rw [c1p543_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_543) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_543).overflow = false
    rw [c1p543_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_543) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_543).overflow = false
    rw [c1p543_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_543) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_543).overflow = false
    rw [c1p543_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_543) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_543).overflow = false
    rw [c1p543_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_543) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_543).overflow = false
    rw [c1p543_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 544. -/
def start_1_544 : Level := canon clock1 544

checkpoints c1p544 := sched1 from start_1_544

theorem period_1_544 : Period clock1 544 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_544 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p544_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_544) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_544).overflow = false
    rw [c1p544_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_544) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_544).overflow = false
    rw [c1p544_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_544) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_544).overflow = false
    rw [c1p544_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_544) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_544).overflow = false
    rw [c1p544_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_544) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_544).overflow = false
    rw [c1p544_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_544) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_544).overflow = false
    rw [c1p544_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_544) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_544).overflow = false
    rw [c1p544_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_544) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_544).overflow = false
    rw [c1p544_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_544) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_544).overflow = false
    rw [c1p544_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_544) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_544).overflow = false
    rw [c1p544_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_544) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_544).overflow = false
    rw [c1p544_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_544) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_544).overflow = false
    rw [c1p544_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_544) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_544).overflow = false
    rw [c1p544_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 545. -/
def start_1_545 : Level := canon clock1 545

checkpoints c1p545 := sched1 from start_1_545

theorem period_1_545 : Period clock1 545 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_545 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p545_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_545) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_545).overflow = false
    rw [c1p545_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_545) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_545).overflow = false
    rw [c1p545_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_545) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_545).overflow = false
    rw [c1p545_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_545) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_545).overflow = false
    rw [c1p545_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_545) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_545).overflow = false
    rw [c1p545_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_545) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_545).overflow = false
    rw [c1p545_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_545) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_545).overflow = false
    rw [c1p545_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_545) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_545).overflow = false
    rw [c1p545_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_545) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_545).overflow = false
    rw [c1p545_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_545) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_545).overflow = false
    rw [c1p545_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_545) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_545).overflow = false
    rw [c1p545_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_545) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_545).overflow = false
    rw [c1p545_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_545) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_545).overflow = false
    rw [c1p545_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 546. -/
def start_1_546 : Level := canon clock1 546

checkpoints c1p546 := sched1 from start_1_546

theorem period_1_546 : Period clock1 546 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_546 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p546_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_546) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_546).overflow = false
    rw [c1p546_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_546) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_546).overflow = false
    rw [c1p546_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_546) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_546).overflow = false
    rw [c1p546_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_546) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_546).overflow = false
    rw [c1p546_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_546) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_546).overflow = false
    rw [c1p546_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_546) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_546).overflow = false
    rw [c1p546_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_546) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_546).overflow = false
    rw [c1p546_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_546) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_546).overflow = false
    rw [c1p546_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_546) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_546).overflow = false
    rw [c1p546_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_546) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_546).overflow = false
    rw [c1p546_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_546) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_546).overflow = false
    rw [c1p546_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_546) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_546).overflow = false
    rw [c1p546_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_546) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_546).overflow = false
    rw [c1p546_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 547. -/
def start_1_547 : Level := canon clock1 547

checkpoints c1p547 := sched1 from start_1_547

theorem period_1_547 : Period clock1 547 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_547 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p547_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_547) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_547).overflow = false
    rw [c1p547_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_547) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_547).overflow = false
    rw [c1p547_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_547) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_547).overflow = false
    rw [c1p547_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_547) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_547).overflow = false
    rw [c1p547_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_547) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_547).overflow = false
    rw [c1p547_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_547) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_547).overflow = false
    rw [c1p547_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_547) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_547).overflow = false
    rw [c1p547_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_547) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_547).overflow = false
    rw [c1p547_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_547) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_547).overflow = false
    rw [c1p547_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_547) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_547).overflow = false
    rw [c1p547_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_547) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_547).overflow = false
    rw [c1p547_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_547) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_547).overflow = false
    rw [c1p547_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_547) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_547).overflow = false
    rw [c1p547_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 548. -/
def start_1_548 : Level := canon clock1 548

checkpoints c1p548 := sched1 from start_1_548

theorem period_1_548 : Period clock1 548 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_548 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p548_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_548) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_548).overflow = false
    rw [c1p548_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_548) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_548).overflow = false
    rw [c1p548_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_548) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_548).overflow = false
    rw [c1p548_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_548) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_548).overflow = false
    rw [c1p548_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_548) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_548).overflow = false
    rw [c1p548_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_548) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_548).overflow = false
    rw [c1p548_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_548) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_548).overflow = false
    rw [c1p548_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_548) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_548).overflow = false
    rw [c1p548_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_548) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_548).overflow = false
    rw [c1p548_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_548) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_548).overflow = false
    rw [c1p548_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_548) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_548).overflow = false
    rw [c1p548_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_548) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_548).overflow = false
    rw [c1p548_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_548) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_548).overflow = false
    rw [c1p548_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 549. -/
def start_1_549 : Level := canon clock1 549

checkpoints c1p549 := sched1 from start_1_549

theorem period_1_549 : Period clock1 549 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_549 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p549_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_549) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_549).overflow = false
    rw [c1p549_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_549) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_549).overflow = false
    rw [c1p549_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_549) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_549).overflow = false
    rw [c1p549_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_549) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_549).overflow = false
    rw [c1p549_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_549) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_549).overflow = false
    rw [c1p549_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_549) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_549).overflow = false
    rw [c1p549_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_549) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_549).overflow = false
    rw [c1p549_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_549) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_549).overflow = false
    rw [c1p549_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_549) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_549).overflow = false
    rw [c1p549_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_549) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_549).overflow = false
    rw [c1p549_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_549) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_549).overflow = false
    rw [c1p549_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_549) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_549).overflow = false
    rw [c1p549_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_549) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_549).overflow = false
    rw [c1p549_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 550. -/
def start_1_550 : Level := canon clock1 550

checkpoints c1p550 := sched1 from start_1_550

theorem period_1_550 : Period clock1 550 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_550 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p550_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_550) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_550).overflow = false
    rw [c1p550_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_550) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_550).overflow = false
    rw [c1p550_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_550) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_550).overflow = false
    rw [c1p550_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_550) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_550).overflow = false
    rw [c1p550_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_550) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_550).overflow = false
    rw [c1p550_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_550) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_550).overflow = false
    rw [c1p550_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_550) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_550).overflow = false
    rw [c1p550_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_550) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_550).overflow = false
    rw [c1p550_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_550) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_550).overflow = false
    rw [c1p550_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_550) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_550).overflow = false
    rw [c1p550_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_550) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_550).overflow = false
    rw [c1p550_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_550) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_550).overflow = false
    rw [c1p550_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_550) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_550).overflow = false
    rw [c1p550_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 551. -/
def start_1_551 : Level := canon clock1 551

checkpoints c1p551 := sched1 from start_1_551

theorem period_1_551 : Period clock1 551 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_551 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p551_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_551) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_551).overflow = false
    rw [c1p551_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_551) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_551).overflow = false
    rw [c1p551_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_551) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_551).overflow = false
    rw [c1p551_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_551) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_551).overflow = false
    rw [c1p551_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_551) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_551).overflow = false
    rw [c1p551_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_551) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_551).overflow = false
    rw [c1p551_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_551) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_551).overflow = false
    rw [c1p551_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_551) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_551).overflow = false
    rw [c1p551_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_551) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_551).overflow = false
    rw [c1p551_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_551) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_551).overflow = false
    rw [c1p551_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_551) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_551).overflow = false
    rw [c1p551_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_551) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_551).overflow = false
    rw [c1p551_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_551) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_551).overflow = false
    rw [c1p551_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 552. -/
def start_1_552 : Level := canon clock1 552

checkpoints c1p552 := sched1 from start_1_552

theorem period_1_552 : Period clock1 552 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_552 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p552_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_552) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_552).overflow = false
    rw [c1p552_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_552) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_552).overflow = false
    rw [c1p552_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_552) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_552).overflow = false
    rw [c1p552_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_552) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_552).overflow = false
    rw [c1p552_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_552) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_552).overflow = false
    rw [c1p552_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_552) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_552).overflow = false
    rw [c1p552_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_552) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_552).overflow = false
    rw [c1p552_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_552) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_552).overflow = false
    rw [c1p552_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_552) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_552).overflow = false
    rw [c1p552_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_552) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_552).overflow = false
    rw [c1p552_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_552) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_552).overflow = false
    rw [c1p552_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_552) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_552).overflow = false
    rw [c1p552_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_552) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_552).overflow = false
    rw [c1p552_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 553. -/
def start_1_553 : Level := canon clock1 553

checkpoints c1p553 := sched1 from start_1_553

theorem period_1_553 : Period clock1 553 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_553 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p553_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_553) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_553).overflow = false
    rw [c1p553_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_553) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_553).overflow = false
    rw [c1p553_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_553) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_553).overflow = false
    rw [c1p553_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_553) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_553).overflow = false
    rw [c1p553_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_553) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_553).overflow = false
    rw [c1p553_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_553) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_553).overflow = false
    rw [c1p553_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_553) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_553).overflow = false
    rw [c1p553_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_553) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_553).overflow = false
    rw [c1p553_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_553) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_553).overflow = false
    rw [c1p553_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_553) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_553).overflow = false
    rw [c1p553_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_553) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_553).overflow = false
    rw [c1p553_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_553) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_553).overflow = false
    rw [c1p553_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_553) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_553).overflow = false
    rw [c1p553_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 554. -/
def start_1_554 : Level := canon clock1 554

checkpoints c1p554 := sched1 from start_1_554

theorem period_1_554 : Period clock1 554 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_554 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p554_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_554) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_554).overflow = false
    rw [c1p554_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_554) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_554).overflow = false
    rw [c1p554_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_554) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_554).overflow = false
    rw [c1p554_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_554) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_554).overflow = false
    rw [c1p554_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_554) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_554).overflow = false
    rw [c1p554_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_554) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_554).overflow = false
    rw [c1p554_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_554) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_554).overflow = false
    rw [c1p554_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_554) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_554).overflow = false
    rw [c1p554_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_554) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_554).overflow = false
    rw [c1p554_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_554) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_554).overflow = false
    rw [c1p554_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_554) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_554).overflow = false
    rw [c1p554_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_554) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_554).overflow = false
    rw [c1p554_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_554) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_554).overflow = false
    rw [c1p554_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 555. -/
def start_1_555 : Level := canon clock1 555

checkpoints c1p555 := sched1 from start_1_555

theorem period_1_555 : Period clock1 555 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_555 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p555_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_555) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_555).overflow = false
    rw [c1p555_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_555) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_555).overflow = false
    rw [c1p555_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_555) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_555).overflow = false
    rw [c1p555_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_555) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_555).overflow = false
    rw [c1p555_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_555) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_555).overflow = false
    rw [c1p555_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_555) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_555).overflow = false
    rw [c1p555_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_555) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_555).overflow = false
    rw [c1p555_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_555) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_555).overflow = false
    rw [c1p555_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_555) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_555).overflow = false
    rw [c1p555_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_555) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_555).overflow = false
    rw [c1p555_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_555) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_555).overflow = false
    rw [c1p555_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_555) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_555).overflow = false
    rw [c1p555_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_555) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_555).overflow = false
    rw [c1p555_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 556. -/
def start_1_556 : Level := canon clock1 556

checkpoints c1p556 := sched1 from start_1_556

theorem period_1_556 : Period clock1 556 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_556 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p556_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_556) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_556).overflow = false
    rw [c1p556_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_556) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_556).overflow = false
    rw [c1p556_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_556) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_556).overflow = false
    rw [c1p556_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_556) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_556).overflow = false
    rw [c1p556_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_556) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_556).overflow = false
    rw [c1p556_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_556) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_556).overflow = false
    rw [c1p556_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_556) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_556).overflow = false
    rw [c1p556_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_556) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_556).overflow = false
    rw [c1p556_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_556) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_556).overflow = false
    rw [c1p556_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_556) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_556).overflow = false
    rw [c1p556_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_556) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_556).overflow = false
    rw [c1p556_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_556) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_556).overflow = false
    rw [c1p556_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_556) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_556).overflow = false
    rw [c1p556_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 557. -/
def start_1_557 : Level := canon clock1 557

checkpoints c1p557 := sched1 from start_1_557

theorem period_1_557 : Period clock1 557 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_557 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p557_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_557) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_557).overflow = false
    rw [c1p557_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_557) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_557).overflow = false
    rw [c1p557_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_557) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_557).overflow = false
    rw [c1p557_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_557) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_557).overflow = false
    rw [c1p557_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_557) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_557).overflow = false
    rw [c1p557_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_557) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_557).overflow = false
    rw [c1p557_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_557) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_557).overflow = false
    rw [c1p557_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_557) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_557).overflow = false
    rw [c1p557_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_557) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_557).overflow = false
    rw [c1p557_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_557) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_557).overflow = false
    rw [c1p557_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_557) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_557).overflow = false
    rw [c1p557_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_557) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_557).overflow = false
    rw [c1p557_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_557) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_557).overflow = false
    rw [c1p557_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 558. -/
def start_1_558 : Level := canon clock1 558

checkpoints c1p558 := sched1 from start_1_558

theorem period_1_558 : Period clock1 558 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_558 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p558_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_558) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_558).overflow = false
    rw [c1p558_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_558) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_558).overflow = false
    rw [c1p558_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_558) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_558).overflow = false
    rw [c1p558_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_558) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_558).overflow = false
    rw [c1p558_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_558) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_558).overflow = false
    rw [c1p558_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_558) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_558).overflow = false
    rw [c1p558_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_558) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_558).overflow = false
    rw [c1p558_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_558) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_558).overflow = false
    rw [c1p558_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_558) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_558).overflow = false
    rw [c1p558_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_558) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_558).overflow = false
    rw [c1p558_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_558) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_558).overflow = false
    rw [c1p558_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_558) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_558).overflow = false
    rw [c1p558_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_558) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_558).overflow = false
    rw [c1p558_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 559. -/
def start_1_559 : Level := canon clock1 559

checkpoints c1p559 := sched1 from start_1_559

theorem period_1_559 : Period clock1 559 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_559 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p559_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_559) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_559).overflow = false
    rw [c1p559_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_559) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_559).overflow = false
    rw [c1p559_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_559) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_559).overflow = false
    rw [c1p559_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_559) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_559).overflow = false
    rw [c1p559_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_559) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_559).overflow = false
    rw [c1p559_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_559) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_559).overflow = false
    rw [c1p559_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_559) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_559).overflow = false
    rw [c1p559_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_559) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_559).overflow = false
    rw [c1p559_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_559) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_559).overflow = false
    rw [c1p559_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_559) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_559).overflow = false
    rw [c1p559_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_559) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_559).overflow = false
    rw [c1p559_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_559) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_559).overflow = false
    rw [c1p559_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_559) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_559).overflow = false
    rw [c1p559_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 560. -/
def start_1_560 : Level := canon clock1 560

checkpoints c1p560 := sched1 from start_1_560

theorem period_1_560 : Period clock1 560 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_560 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p560_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_560) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_560).overflow = false
    rw [c1p560_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_560) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_560).overflow = false
    rw [c1p560_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_560) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_560).overflow = false
    rw [c1p560_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_560) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_560).overflow = false
    rw [c1p560_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_560) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_560).overflow = false
    rw [c1p560_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_560) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_560).overflow = false
    rw [c1p560_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_560) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_560).overflow = false
    rw [c1p560_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_560) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_560).overflow = false
    rw [c1p560_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_560) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_560).overflow = false
    rw [c1p560_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_560) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_560).overflow = false
    rw [c1p560_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_560) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_560).overflow = false
    rw [c1p560_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_560) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_560).overflow = false
    rw [c1p560_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_560) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_560).overflow = false
    rw [c1p560_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 561. -/
def start_1_561 : Level := canon clock1 561

checkpoints c1p561 := sched1 from start_1_561

theorem period_1_561 : Period clock1 561 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_561 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p561_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_561) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_561).overflow = false
    rw [c1p561_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_561) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_561).overflow = false
    rw [c1p561_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_561) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_561).overflow = false
    rw [c1p561_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_561) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_561).overflow = false
    rw [c1p561_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_561) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_561).overflow = false
    rw [c1p561_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_561) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_561).overflow = false
    rw [c1p561_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_561) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_561).overflow = false
    rw [c1p561_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_561) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_561).overflow = false
    rw [c1p561_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_561) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_561).overflow = false
    rw [c1p561_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_561) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_561).overflow = false
    rw [c1p561_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_561) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_561).overflow = false
    rw [c1p561_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_561) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_561).overflow = false
    rw [c1p561_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_561) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_561).overflow = false
    rw [c1p561_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 562. -/
def start_1_562 : Level := canon clock1 562

checkpoints c1p562 := sched1 from start_1_562

theorem period_1_562 : Period clock1 562 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_562 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p562_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_562) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_562).overflow = false
    rw [c1p562_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_562) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_562).overflow = false
    rw [c1p562_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_562) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_562).overflow = false
    rw [c1p562_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_562) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_562).overflow = false
    rw [c1p562_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_562) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_562).overflow = false
    rw [c1p562_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_562) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_562).overflow = false
    rw [c1p562_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_562) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_562).overflow = false
    rw [c1p562_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_562) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_562).overflow = false
    rw [c1p562_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_562) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_562).overflow = false
    rw [c1p562_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_562) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_562).overflow = false
    rw [c1p562_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_562) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_562).overflow = false
    rw [c1p562_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_562) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_562).overflow = false
    rw [c1p562_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_562) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_562).overflow = false
    rw [c1p562_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 563. -/
def start_1_563 : Level := canon clock1 563

checkpoints c1p563 := sched1 from start_1_563

theorem period_1_563 : Period clock1 563 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_563 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p563_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_563) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_563).overflow = false
    rw [c1p563_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_563) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_563).overflow = false
    rw [c1p563_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_563) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_563).overflow = false
    rw [c1p563_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_563) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_563).overflow = false
    rw [c1p563_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_563) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_563).overflow = false
    rw [c1p563_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_563) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_563).overflow = false
    rw [c1p563_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_563) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_563).overflow = false
    rw [c1p563_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_563) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_563).overflow = false
    rw [c1p563_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_563) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_563).overflow = false
    rw [c1p563_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_563) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_563).overflow = false
    rw [c1p563_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_563) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_563).overflow = false
    rw [c1p563_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_563) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_563).overflow = false
    rw [c1p563_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_563) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_563).overflow = false
    rw [c1p563_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 564. -/
def start_1_564 : Level := canon clock1 564

checkpoints c1p564 := sched1 from start_1_564

theorem period_1_564 : Period clock1 564 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_564 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p564_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_564) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_564).overflow = false
    rw [c1p564_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_564) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_564).overflow = false
    rw [c1p564_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_564) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_564).overflow = false
    rw [c1p564_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_564) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_564).overflow = false
    rw [c1p564_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_564) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_564).overflow = false
    rw [c1p564_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_564) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_564).overflow = false
    rw [c1p564_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_564) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_564).overflow = false
    rw [c1p564_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_564) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_564).overflow = false
    rw [c1p564_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_564) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_564).overflow = false
    rw [c1p564_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_564) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_564).overflow = false
    rw [c1p564_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_564) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_564).overflow = false
    rw [c1p564_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_564) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_564).overflow = false
    rw [c1p564_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_564) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_564).overflow = false
    rw [c1p564_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 565. -/
def start_1_565 : Level := canon clock1 565

checkpoints c1p565 := sched1 from start_1_565

theorem period_1_565 : Period clock1 565 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_565 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p565_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_565) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_565).overflow = false
    rw [c1p565_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_565) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_565).overflow = false
    rw [c1p565_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_565) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_565).overflow = false
    rw [c1p565_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_565) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_565).overflow = false
    rw [c1p565_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_565) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_565).overflow = false
    rw [c1p565_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_565) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_565).overflow = false
    rw [c1p565_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_565) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_565).overflow = false
    rw [c1p565_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_565) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_565).overflow = false
    rw [c1p565_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_565) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_565).overflow = false
    rw [c1p565_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_565) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_565).overflow = false
    rw [c1p565_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_565) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_565).overflow = false
    rw [c1p565_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_565) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_565).overflow = false
    rw [c1p565_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_565) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_565).overflow = false
    rw [c1p565_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 566. -/
def start_1_566 : Level := canon clock1 566

checkpoints c1p566 := sched1 from start_1_566

theorem period_1_566 : Period clock1 566 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_566 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p566_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_566) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_566).overflow = false
    rw [c1p566_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_566) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_566).overflow = false
    rw [c1p566_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_566) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_566).overflow = false
    rw [c1p566_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_566) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_566).overflow = false
    rw [c1p566_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_566) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_566).overflow = false
    rw [c1p566_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_566) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_566).overflow = false
    rw [c1p566_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_566) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_566).overflow = false
    rw [c1p566_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_566) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_566).overflow = false
    rw [c1p566_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_566) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_566).overflow = false
    rw [c1p566_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_566) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_566).overflow = false
    rw [c1p566_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_566) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_566).overflow = false
    rw [c1p566_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_566) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_566).overflow = false
    rw [c1p566_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_566) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_566).overflow = false
    rw [c1p566_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 567. -/
def start_1_567 : Level := canon clock1 567

checkpoints c1p567 := sched1 from start_1_567

theorem period_1_567 : Period clock1 567 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_567 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p567_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_567) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_567).overflow = false
    rw [c1p567_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_567) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_567).overflow = false
    rw [c1p567_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_567) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_567).overflow = false
    rw [c1p567_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_567) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_567).overflow = false
    rw [c1p567_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_567) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_567).overflow = false
    rw [c1p567_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_567) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_567).overflow = false
    rw [c1p567_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_567) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_567).overflow = false
    rw [c1p567_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_567) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_567).overflow = false
    rw [c1p567_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_567) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_567).overflow = false
    rw [c1p567_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_567) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_567).overflow = false
    rw [c1p567_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_567) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_567).overflow = false
    rw [c1p567_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_567) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_567).overflow = false
    rw [c1p567_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_567) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_567).overflow = false
    rw [c1p567_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 568. -/
def start_1_568 : Level := canon clock1 568

checkpoints c1p568 := sched1 from start_1_568

theorem period_1_568 : Period clock1 568 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_568 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p568_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_568) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_568).overflow = false
    rw [c1p568_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_568) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_568).overflow = false
    rw [c1p568_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_568) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_568).overflow = false
    rw [c1p568_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_568) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_568).overflow = false
    rw [c1p568_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_568) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_568).overflow = false
    rw [c1p568_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_568) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_568).overflow = false
    rw [c1p568_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_568) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_568).overflow = false
    rw [c1p568_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_568) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_568).overflow = false
    rw [c1p568_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_568) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_568).overflow = false
    rw [c1p568_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_568) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_568).overflow = false
    rw [c1p568_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_568) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_568).overflow = false
    rw [c1p568_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_568) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_568).overflow = false
    rw [c1p568_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_568) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_568).overflow = false
    rw [c1p568_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 569. -/
def start_1_569 : Level := canon clock1 569

checkpoints c1p569 := sched1 from start_1_569

theorem period_1_569 : Period clock1 569 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_569 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p569_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_569) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_569).overflow = false
    rw [c1p569_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_569) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_569).overflow = false
    rw [c1p569_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_569) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_569).overflow = false
    rw [c1p569_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_569) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_569).overflow = false
    rw [c1p569_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_569) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_569).overflow = false
    rw [c1p569_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_569) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_569).overflow = false
    rw [c1p569_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_569) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_569).overflow = false
    rw [c1p569_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_569) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_569).overflow = false
    rw [c1p569_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_569) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_569).overflow = false
    rw [c1p569_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_569) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_569).overflow = false
    rw [c1p569_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_569) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_569).overflow = false
    rw [c1p569_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_569) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_569).overflow = false
    rw [c1p569_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_569) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_569).overflow = false
    rw [c1p569_run_13]
    circuit_decide

theorem periods_1_540 (j : ℕ) (h1 : 540 ≤ j) (h2 : j < 570) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_540, period_1_541, period_1_542, period_1_543, period_1_544, period_1_545,
    period_1_546, period_1_547, period_1_548, period_1_549, period_1_550, period_1_551,
    period_1_552, period_1_553, period_1_554, period_1_555, period_1_556, period_1_557,
    period_1_558, period_1_559, period_1_560, period_1_561, period_1_562, period_1_563,
    period_1_564, period_1_565, period_1_566, period_1_567, period_1_568, period_1_569]

assert_standard_axioms periods_1_540

end Redstone.Exhaustive.HopperClock
