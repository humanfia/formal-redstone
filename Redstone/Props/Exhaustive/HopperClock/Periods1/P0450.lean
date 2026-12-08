import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `450 ≤ j < 480` (`periods_1_450`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 450. -/
def start_1_450 : Level := canon clock1 450

checkpoints c1p450 := sched1 from start_1_450

theorem period_1_450 : Period clock1 450 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_450 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p450_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_450) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_450).overflow = false
    rw [c1p450_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_450) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_450).overflow = false
    rw [c1p450_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_450) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_450).overflow = false
    rw [c1p450_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_450) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_450).overflow = false
    rw [c1p450_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_450) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_450).overflow = false
    rw [c1p450_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_450) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_450).overflow = false
    rw [c1p450_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_450) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_450).overflow = false
    rw [c1p450_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_450) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_450).overflow = false
    rw [c1p450_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_450) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_450).overflow = false
    rw [c1p450_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_450) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_450).overflow = false
    rw [c1p450_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_450) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_450).overflow = false
    rw [c1p450_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_450) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_450).overflow = false
    rw [c1p450_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_450) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_450).overflow = false
    rw [c1p450_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 451. -/
def start_1_451 : Level := canon clock1 451

checkpoints c1p451 := sched1 from start_1_451

theorem period_1_451 : Period clock1 451 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_451 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p451_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_451) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_451).overflow = false
    rw [c1p451_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_451) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_451).overflow = false
    rw [c1p451_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_451) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_451).overflow = false
    rw [c1p451_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_451) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_451).overflow = false
    rw [c1p451_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_451) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_451).overflow = false
    rw [c1p451_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_451) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_451).overflow = false
    rw [c1p451_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_451) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_451).overflow = false
    rw [c1p451_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_451) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_451).overflow = false
    rw [c1p451_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_451) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_451).overflow = false
    rw [c1p451_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_451) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_451).overflow = false
    rw [c1p451_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_451) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_451).overflow = false
    rw [c1p451_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_451) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_451).overflow = false
    rw [c1p451_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_451) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_451).overflow = false
    rw [c1p451_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 452. -/
def start_1_452 : Level := canon clock1 452

checkpoints c1p452 := sched1 from start_1_452

theorem period_1_452 : Period clock1 452 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_452 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p452_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_452) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_452).overflow = false
    rw [c1p452_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_452) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_452).overflow = false
    rw [c1p452_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_452) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_452).overflow = false
    rw [c1p452_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_452) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_452).overflow = false
    rw [c1p452_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_452) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_452).overflow = false
    rw [c1p452_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_452) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_452).overflow = false
    rw [c1p452_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_452) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_452).overflow = false
    rw [c1p452_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_452) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_452).overflow = false
    rw [c1p452_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_452) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_452).overflow = false
    rw [c1p452_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_452) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_452).overflow = false
    rw [c1p452_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_452) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_452).overflow = false
    rw [c1p452_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_452) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_452).overflow = false
    rw [c1p452_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_452) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_452).overflow = false
    rw [c1p452_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 453. -/
def start_1_453 : Level := canon clock1 453

checkpoints c1p453 := sched1 from start_1_453

theorem period_1_453 : Period clock1 453 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_453 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p453_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_453) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_453).overflow = false
    rw [c1p453_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_453) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_453).overflow = false
    rw [c1p453_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_453) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_453).overflow = false
    rw [c1p453_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_453) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_453).overflow = false
    rw [c1p453_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_453) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_453).overflow = false
    rw [c1p453_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_453) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_453).overflow = false
    rw [c1p453_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_453) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_453).overflow = false
    rw [c1p453_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_453) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_453).overflow = false
    rw [c1p453_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_453) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_453).overflow = false
    rw [c1p453_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_453) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_453).overflow = false
    rw [c1p453_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_453) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_453).overflow = false
    rw [c1p453_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_453) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_453).overflow = false
    rw [c1p453_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_453) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_453).overflow = false
    rw [c1p453_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 454. -/
def start_1_454 : Level := canon clock1 454

checkpoints c1p454 := sched1 from start_1_454

theorem period_1_454 : Period clock1 454 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_454 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p454_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_454) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_454).overflow = false
    rw [c1p454_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_454) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_454).overflow = false
    rw [c1p454_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_454) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_454).overflow = false
    rw [c1p454_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_454) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_454).overflow = false
    rw [c1p454_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_454) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_454).overflow = false
    rw [c1p454_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_454) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_454).overflow = false
    rw [c1p454_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_454) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_454).overflow = false
    rw [c1p454_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_454) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_454).overflow = false
    rw [c1p454_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_454) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_454).overflow = false
    rw [c1p454_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_454) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_454).overflow = false
    rw [c1p454_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_454) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_454).overflow = false
    rw [c1p454_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_454) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_454).overflow = false
    rw [c1p454_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_454) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_454).overflow = false
    rw [c1p454_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 455. -/
def start_1_455 : Level := canon clock1 455

checkpoints c1p455 := sched1 from start_1_455

theorem period_1_455 : Period clock1 455 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_455 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p455_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_455) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_455).overflow = false
    rw [c1p455_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_455) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_455).overflow = false
    rw [c1p455_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_455) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_455).overflow = false
    rw [c1p455_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_455) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_455).overflow = false
    rw [c1p455_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_455) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_455).overflow = false
    rw [c1p455_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_455) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_455).overflow = false
    rw [c1p455_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_455) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_455).overflow = false
    rw [c1p455_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_455) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_455).overflow = false
    rw [c1p455_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_455) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_455).overflow = false
    rw [c1p455_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_455) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_455).overflow = false
    rw [c1p455_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_455) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_455).overflow = false
    rw [c1p455_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_455) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_455).overflow = false
    rw [c1p455_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_455) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_455).overflow = false
    rw [c1p455_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 456. -/
def start_1_456 : Level := canon clock1 456

checkpoints c1p456 := sched1 from start_1_456

theorem period_1_456 : Period clock1 456 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_456 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p456_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_456) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_456).overflow = false
    rw [c1p456_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_456) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_456).overflow = false
    rw [c1p456_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_456) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_456).overflow = false
    rw [c1p456_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_456) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_456).overflow = false
    rw [c1p456_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_456) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_456).overflow = false
    rw [c1p456_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_456) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_456).overflow = false
    rw [c1p456_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_456) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_456).overflow = false
    rw [c1p456_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_456) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_456).overflow = false
    rw [c1p456_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_456) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_456).overflow = false
    rw [c1p456_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_456) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_456).overflow = false
    rw [c1p456_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_456) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_456).overflow = false
    rw [c1p456_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_456) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_456).overflow = false
    rw [c1p456_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_456) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_456).overflow = false
    rw [c1p456_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 457. -/
def start_1_457 : Level := canon clock1 457

checkpoints c1p457 := sched1 from start_1_457

theorem period_1_457 : Period clock1 457 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_457 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p457_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_457) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_457).overflow = false
    rw [c1p457_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_457) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_457).overflow = false
    rw [c1p457_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_457) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_457).overflow = false
    rw [c1p457_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_457) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_457).overflow = false
    rw [c1p457_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_457) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_457).overflow = false
    rw [c1p457_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_457) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_457).overflow = false
    rw [c1p457_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_457) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_457).overflow = false
    rw [c1p457_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_457) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_457).overflow = false
    rw [c1p457_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_457) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_457).overflow = false
    rw [c1p457_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_457) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_457).overflow = false
    rw [c1p457_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_457) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_457).overflow = false
    rw [c1p457_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_457) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_457).overflow = false
    rw [c1p457_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_457) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_457).overflow = false
    rw [c1p457_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 458. -/
def start_1_458 : Level := canon clock1 458

checkpoints c1p458 := sched1 from start_1_458

theorem period_1_458 : Period clock1 458 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_458 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p458_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_458) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_458).overflow = false
    rw [c1p458_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_458) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_458).overflow = false
    rw [c1p458_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_458) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_458).overflow = false
    rw [c1p458_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_458) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_458).overflow = false
    rw [c1p458_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_458) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_458).overflow = false
    rw [c1p458_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_458) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_458).overflow = false
    rw [c1p458_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_458) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_458).overflow = false
    rw [c1p458_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_458) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_458).overflow = false
    rw [c1p458_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_458) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_458).overflow = false
    rw [c1p458_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_458) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_458).overflow = false
    rw [c1p458_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_458) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_458).overflow = false
    rw [c1p458_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_458) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_458).overflow = false
    rw [c1p458_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_458) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_458).overflow = false
    rw [c1p458_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 459. -/
def start_1_459 : Level := canon clock1 459

checkpoints c1p459 := sched1 from start_1_459

theorem period_1_459 : Period clock1 459 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_459 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p459_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_459) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_459).overflow = false
    rw [c1p459_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_459) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_459).overflow = false
    rw [c1p459_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_459) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_459).overflow = false
    rw [c1p459_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_459) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_459).overflow = false
    rw [c1p459_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_459) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_459).overflow = false
    rw [c1p459_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_459) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_459).overflow = false
    rw [c1p459_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_459) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_459).overflow = false
    rw [c1p459_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_459) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_459).overflow = false
    rw [c1p459_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_459) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_459).overflow = false
    rw [c1p459_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_459) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_459).overflow = false
    rw [c1p459_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_459) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_459).overflow = false
    rw [c1p459_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_459) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_459).overflow = false
    rw [c1p459_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_459) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_459).overflow = false
    rw [c1p459_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 460. -/
def start_1_460 : Level := canon clock1 460

checkpoints c1p460 := sched1 from start_1_460

theorem period_1_460 : Period clock1 460 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_460 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p460_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_460) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_460).overflow = false
    rw [c1p460_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_460) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_460).overflow = false
    rw [c1p460_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_460) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_460).overflow = false
    rw [c1p460_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_460) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_460).overflow = false
    rw [c1p460_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_460) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_460).overflow = false
    rw [c1p460_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_460) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_460).overflow = false
    rw [c1p460_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_460) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_460).overflow = false
    rw [c1p460_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_460) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_460).overflow = false
    rw [c1p460_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_460) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_460).overflow = false
    rw [c1p460_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_460) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_460).overflow = false
    rw [c1p460_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_460) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_460).overflow = false
    rw [c1p460_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_460) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_460).overflow = false
    rw [c1p460_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_460) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_460).overflow = false
    rw [c1p460_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 461. -/
def start_1_461 : Level := canon clock1 461

checkpoints c1p461 := sched1 from start_1_461

theorem period_1_461 : Period clock1 461 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_461 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p461_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_461) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_461).overflow = false
    rw [c1p461_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_461) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_461).overflow = false
    rw [c1p461_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_461) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_461).overflow = false
    rw [c1p461_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_461) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_461).overflow = false
    rw [c1p461_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_461) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_461).overflow = false
    rw [c1p461_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_461) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_461).overflow = false
    rw [c1p461_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_461) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_461).overflow = false
    rw [c1p461_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_461) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_461).overflow = false
    rw [c1p461_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_461) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_461).overflow = false
    rw [c1p461_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_461) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_461).overflow = false
    rw [c1p461_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_461) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_461).overflow = false
    rw [c1p461_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_461) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_461).overflow = false
    rw [c1p461_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_461) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_461).overflow = false
    rw [c1p461_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 462. -/
def start_1_462 : Level := canon clock1 462

checkpoints c1p462 := sched1 from start_1_462

theorem period_1_462 : Period clock1 462 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_462 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p462_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_462) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_462).overflow = false
    rw [c1p462_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_462) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_462).overflow = false
    rw [c1p462_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_462) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_462).overflow = false
    rw [c1p462_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_462) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_462).overflow = false
    rw [c1p462_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_462) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_462).overflow = false
    rw [c1p462_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_462) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_462).overflow = false
    rw [c1p462_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_462) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_462).overflow = false
    rw [c1p462_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_462) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_462).overflow = false
    rw [c1p462_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_462) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_462).overflow = false
    rw [c1p462_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_462) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_462).overflow = false
    rw [c1p462_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_462) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_462).overflow = false
    rw [c1p462_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_462) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_462).overflow = false
    rw [c1p462_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_462) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_462).overflow = false
    rw [c1p462_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 463. -/
def start_1_463 : Level := canon clock1 463

checkpoints c1p463 := sched1 from start_1_463

theorem period_1_463 : Period clock1 463 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_463 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p463_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_463) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_463).overflow = false
    rw [c1p463_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_463) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_463).overflow = false
    rw [c1p463_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_463) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_463).overflow = false
    rw [c1p463_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_463) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_463).overflow = false
    rw [c1p463_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_463) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_463).overflow = false
    rw [c1p463_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_463) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_463).overflow = false
    rw [c1p463_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_463) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_463).overflow = false
    rw [c1p463_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_463) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_463).overflow = false
    rw [c1p463_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_463) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_463).overflow = false
    rw [c1p463_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_463) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_463).overflow = false
    rw [c1p463_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_463) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_463).overflow = false
    rw [c1p463_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_463) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_463).overflow = false
    rw [c1p463_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_463) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_463).overflow = false
    rw [c1p463_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 464. -/
def start_1_464 : Level := canon clock1 464

checkpoints c1p464 := sched1 from start_1_464

theorem period_1_464 : Period clock1 464 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_464 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p464_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_464) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_464).overflow = false
    rw [c1p464_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_464) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_464).overflow = false
    rw [c1p464_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_464) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_464).overflow = false
    rw [c1p464_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_464) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_464).overflow = false
    rw [c1p464_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_464) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_464).overflow = false
    rw [c1p464_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_464) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_464).overflow = false
    rw [c1p464_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_464) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_464).overflow = false
    rw [c1p464_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_464) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_464).overflow = false
    rw [c1p464_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_464) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_464).overflow = false
    rw [c1p464_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_464) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_464).overflow = false
    rw [c1p464_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_464) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_464).overflow = false
    rw [c1p464_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_464) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_464).overflow = false
    rw [c1p464_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_464) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_464).overflow = false
    rw [c1p464_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 465. -/
def start_1_465 : Level := canon clock1 465

checkpoints c1p465 := sched1 from start_1_465

theorem period_1_465 : Period clock1 465 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_465 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p465_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_465) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_465).overflow = false
    rw [c1p465_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_465) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_465).overflow = false
    rw [c1p465_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_465) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_465).overflow = false
    rw [c1p465_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_465) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_465).overflow = false
    rw [c1p465_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_465) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_465).overflow = false
    rw [c1p465_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_465) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_465).overflow = false
    rw [c1p465_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_465) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_465).overflow = false
    rw [c1p465_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_465) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_465).overflow = false
    rw [c1p465_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_465) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_465).overflow = false
    rw [c1p465_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_465) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_465).overflow = false
    rw [c1p465_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_465) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_465).overflow = false
    rw [c1p465_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_465) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_465).overflow = false
    rw [c1p465_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_465) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_465).overflow = false
    rw [c1p465_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 466. -/
def start_1_466 : Level := canon clock1 466

checkpoints c1p466 := sched1 from start_1_466

theorem period_1_466 : Period clock1 466 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_466 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p466_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_466) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_466).overflow = false
    rw [c1p466_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_466) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_466).overflow = false
    rw [c1p466_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_466) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_466).overflow = false
    rw [c1p466_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_466) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_466).overflow = false
    rw [c1p466_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_466) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_466).overflow = false
    rw [c1p466_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_466) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_466).overflow = false
    rw [c1p466_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_466) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_466).overflow = false
    rw [c1p466_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_466) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_466).overflow = false
    rw [c1p466_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_466) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_466).overflow = false
    rw [c1p466_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_466) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_466).overflow = false
    rw [c1p466_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_466) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_466).overflow = false
    rw [c1p466_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_466) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_466).overflow = false
    rw [c1p466_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_466) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_466).overflow = false
    rw [c1p466_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 467. -/
def start_1_467 : Level := canon clock1 467

checkpoints c1p467 := sched1 from start_1_467

theorem period_1_467 : Period clock1 467 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_467 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p467_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_467) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_467).overflow = false
    rw [c1p467_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_467) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_467).overflow = false
    rw [c1p467_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_467) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_467).overflow = false
    rw [c1p467_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_467) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_467).overflow = false
    rw [c1p467_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_467) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_467).overflow = false
    rw [c1p467_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_467) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_467).overflow = false
    rw [c1p467_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_467) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_467).overflow = false
    rw [c1p467_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_467) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_467).overflow = false
    rw [c1p467_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_467) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_467).overflow = false
    rw [c1p467_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_467) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_467).overflow = false
    rw [c1p467_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_467) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_467).overflow = false
    rw [c1p467_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_467) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_467).overflow = false
    rw [c1p467_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_467) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_467).overflow = false
    rw [c1p467_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 468. -/
def start_1_468 : Level := canon clock1 468

checkpoints c1p468 := sched1 from start_1_468

theorem period_1_468 : Period clock1 468 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_468 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p468_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_468) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_468).overflow = false
    rw [c1p468_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_468) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_468).overflow = false
    rw [c1p468_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_468) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_468).overflow = false
    rw [c1p468_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_468) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_468).overflow = false
    rw [c1p468_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_468) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_468).overflow = false
    rw [c1p468_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_468) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_468).overflow = false
    rw [c1p468_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_468) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_468).overflow = false
    rw [c1p468_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_468) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_468).overflow = false
    rw [c1p468_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_468) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_468).overflow = false
    rw [c1p468_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_468) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_468).overflow = false
    rw [c1p468_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_468) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_468).overflow = false
    rw [c1p468_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_468) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_468).overflow = false
    rw [c1p468_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_468) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_468).overflow = false
    rw [c1p468_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 469. -/
def start_1_469 : Level := canon clock1 469

checkpoints c1p469 := sched1 from start_1_469

theorem period_1_469 : Period clock1 469 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_469 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p469_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_469) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_469).overflow = false
    rw [c1p469_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_469) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_469).overflow = false
    rw [c1p469_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_469) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_469).overflow = false
    rw [c1p469_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_469) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_469).overflow = false
    rw [c1p469_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_469) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_469).overflow = false
    rw [c1p469_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_469) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_469).overflow = false
    rw [c1p469_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_469) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_469).overflow = false
    rw [c1p469_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_469) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_469).overflow = false
    rw [c1p469_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_469) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_469).overflow = false
    rw [c1p469_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_469) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_469).overflow = false
    rw [c1p469_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_469) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_469).overflow = false
    rw [c1p469_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_469) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_469).overflow = false
    rw [c1p469_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_469) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_469).overflow = false
    rw [c1p469_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 470. -/
def start_1_470 : Level := canon clock1 470

checkpoints c1p470 := sched1 from start_1_470

theorem period_1_470 : Period clock1 470 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_470 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p470_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_470) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_470).overflow = false
    rw [c1p470_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_470) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_470).overflow = false
    rw [c1p470_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_470) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_470).overflow = false
    rw [c1p470_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_470) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_470).overflow = false
    rw [c1p470_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_470) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_470).overflow = false
    rw [c1p470_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_470) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_470).overflow = false
    rw [c1p470_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_470) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_470).overflow = false
    rw [c1p470_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_470) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_470).overflow = false
    rw [c1p470_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_470) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_470).overflow = false
    rw [c1p470_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_470) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_470).overflow = false
    rw [c1p470_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_470) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_470).overflow = false
    rw [c1p470_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_470) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_470).overflow = false
    rw [c1p470_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_470) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_470).overflow = false
    rw [c1p470_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 471. -/
def start_1_471 : Level := canon clock1 471

checkpoints c1p471 := sched1 from start_1_471

theorem period_1_471 : Period clock1 471 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_471 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p471_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_471) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_471).overflow = false
    rw [c1p471_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_471) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_471).overflow = false
    rw [c1p471_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_471) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_471).overflow = false
    rw [c1p471_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_471) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_471).overflow = false
    rw [c1p471_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_471) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_471).overflow = false
    rw [c1p471_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_471) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_471).overflow = false
    rw [c1p471_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_471) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_471).overflow = false
    rw [c1p471_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_471) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_471).overflow = false
    rw [c1p471_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_471) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_471).overflow = false
    rw [c1p471_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_471) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_471).overflow = false
    rw [c1p471_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_471) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_471).overflow = false
    rw [c1p471_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_471) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_471).overflow = false
    rw [c1p471_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_471) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_471).overflow = false
    rw [c1p471_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 472. -/
def start_1_472 : Level := canon clock1 472

checkpoints c1p472 := sched1 from start_1_472

theorem period_1_472 : Period clock1 472 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_472 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p472_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_472) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_472).overflow = false
    rw [c1p472_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_472) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_472).overflow = false
    rw [c1p472_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_472) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_472).overflow = false
    rw [c1p472_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_472) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_472).overflow = false
    rw [c1p472_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_472) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_472).overflow = false
    rw [c1p472_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_472) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_472).overflow = false
    rw [c1p472_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_472) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_472).overflow = false
    rw [c1p472_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_472) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_472).overflow = false
    rw [c1p472_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_472) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_472).overflow = false
    rw [c1p472_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_472) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_472).overflow = false
    rw [c1p472_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_472) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_472).overflow = false
    rw [c1p472_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_472) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_472).overflow = false
    rw [c1p472_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_472) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_472).overflow = false
    rw [c1p472_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 473. -/
def start_1_473 : Level := canon clock1 473

checkpoints c1p473 := sched1 from start_1_473

theorem period_1_473 : Period clock1 473 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_473 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p473_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_473) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_473).overflow = false
    rw [c1p473_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_473) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_473).overflow = false
    rw [c1p473_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_473) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_473).overflow = false
    rw [c1p473_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_473) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_473).overflow = false
    rw [c1p473_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_473) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_473).overflow = false
    rw [c1p473_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_473) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_473).overflow = false
    rw [c1p473_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_473) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_473).overflow = false
    rw [c1p473_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_473) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_473).overflow = false
    rw [c1p473_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_473) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_473).overflow = false
    rw [c1p473_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_473) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_473).overflow = false
    rw [c1p473_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_473) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_473).overflow = false
    rw [c1p473_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_473) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_473).overflow = false
    rw [c1p473_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_473) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_473).overflow = false
    rw [c1p473_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 474. -/
def start_1_474 : Level := canon clock1 474

checkpoints c1p474 := sched1 from start_1_474

theorem period_1_474 : Period clock1 474 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_474 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p474_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_474) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_474).overflow = false
    rw [c1p474_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_474) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_474).overflow = false
    rw [c1p474_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_474) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_474).overflow = false
    rw [c1p474_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_474) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_474).overflow = false
    rw [c1p474_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_474) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_474).overflow = false
    rw [c1p474_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_474) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_474).overflow = false
    rw [c1p474_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_474) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_474).overflow = false
    rw [c1p474_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_474) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_474).overflow = false
    rw [c1p474_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_474) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_474).overflow = false
    rw [c1p474_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_474) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_474).overflow = false
    rw [c1p474_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_474) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_474).overflow = false
    rw [c1p474_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_474) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_474).overflow = false
    rw [c1p474_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_474) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_474).overflow = false
    rw [c1p474_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 475. -/
def start_1_475 : Level := canon clock1 475

checkpoints c1p475 := sched1 from start_1_475

theorem period_1_475 : Period clock1 475 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_475 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p475_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_475) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_475).overflow = false
    rw [c1p475_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_475) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_475).overflow = false
    rw [c1p475_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_475) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_475).overflow = false
    rw [c1p475_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_475) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_475).overflow = false
    rw [c1p475_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_475) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_475).overflow = false
    rw [c1p475_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_475) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_475).overflow = false
    rw [c1p475_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_475) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_475).overflow = false
    rw [c1p475_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_475) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_475).overflow = false
    rw [c1p475_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_475) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_475).overflow = false
    rw [c1p475_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_475) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_475).overflow = false
    rw [c1p475_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_475) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_475).overflow = false
    rw [c1p475_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_475) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_475).overflow = false
    rw [c1p475_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_475) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_475).overflow = false
    rw [c1p475_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 476. -/
def start_1_476 : Level := canon clock1 476

checkpoints c1p476 := sched1 from start_1_476

theorem period_1_476 : Period clock1 476 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_476 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p476_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_476) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_476).overflow = false
    rw [c1p476_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_476) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_476).overflow = false
    rw [c1p476_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_476) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_476).overflow = false
    rw [c1p476_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_476) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_476).overflow = false
    rw [c1p476_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_476) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_476).overflow = false
    rw [c1p476_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_476) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_476).overflow = false
    rw [c1p476_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_476) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_476).overflow = false
    rw [c1p476_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_476) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_476).overflow = false
    rw [c1p476_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_476) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_476).overflow = false
    rw [c1p476_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_476) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_476).overflow = false
    rw [c1p476_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_476) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_476).overflow = false
    rw [c1p476_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_476) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_476).overflow = false
    rw [c1p476_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_476) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_476).overflow = false
    rw [c1p476_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 477. -/
def start_1_477 : Level := canon clock1 477

checkpoints c1p477 := sched1 from start_1_477

theorem period_1_477 : Period clock1 477 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_477 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p477_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_477) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_477).overflow = false
    rw [c1p477_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_477) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_477).overflow = false
    rw [c1p477_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_477) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_477).overflow = false
    rw [c1p477_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_477) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_477).overflow = false
    rw [c1p477_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_477) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_477).overflow = false
    rw [c1p477_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_477) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_477).overflow = false
    rw [c1p477_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_477) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_477).overflow = false
    rw [c1p477_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_477) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_477).overflow = false
    rw [c1p477_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_477) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_477).overflow = false
    rw [c1p477_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_477) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_477).overflow = false
    rw [c1p477_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_477) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_477).overflow = false
    rw [c1p477_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_477) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_477).overflow = false
    rw [c1p477_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_477) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_477).overflow = false
    rw [c1p477_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 478. -/
def start_1_478 : Level := canon clock1 478

checkpoints c1p478 := sched1 from start_1_478

theorem period_1_478 : Period clock1 478 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_478 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p478_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_478) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_478).overflow = false
    rw [c1p478_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_478) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_478).overflow = false
    rw [c1p478_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_478) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_478).overflow = false
    rw [c1p478_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_478) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_478).overflow = false
    rw [c1p478_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_478) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_478).overflow = false
    rw [c1p478_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_478) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_478).overflow = false
    rw [c1p478_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_478) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_478).overflow = false
    rw [c1p478_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_478) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_478).overflow = false
    rw [c1p478_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_478) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_478).overflow = false
    rw [c1p478_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_478) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_478).overflow = false
    rw [c1p478_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_478) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_478).overflow = false
    rw [c1p478_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_478) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_478).overflow = false
    rw [c1p478_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_478) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_478).overflow = false
    rw [c1p478_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 479. -/
def start_1_479 : Level := canon clock1 479

checkpoints c1p479 := sched1 from start_1_479

theorem period_1_479 : Period clock1 479 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_479 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p479_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_479) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_479).overflow = false
    rw [c1p479_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_479) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_479).overflow = false
    rw [c1p479_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_479) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_479).overflow = false
    rw [c1p479_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_479) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_479).overflow = false
    rw [c1p479_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_479) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_479).overflow = false
    rw [c1p479_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_479) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_479).overflow = false
    rw [c1p479_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_479) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_479).overflow = false
    rw [c1p479_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_479) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_479).overflow = false
    rw [c1p479_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_479) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_479).overflow = false
    rw [c1p479_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_479) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_479).overflow = false
    rw [c1p479_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_479) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_479).overflow = false
    rw [c1p479_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_479) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_479).overflow = false
    rw [c1p479_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_479) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_479).overflow = false
    rw [c1p479_run_13]
    circuit_decide

theorem periods_1_450 (j : ℕ) (h1 : 450 ≤ j) (h2 : j < 480) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_450, period_1_451, period_1_452, period_1_453, period_1_454, period_1_455,
    period_1_456, period_1_457, period_1_458, period_1_459, period_1_460, period_1_461,
    period_1_462, period_1_463, period_1_464, period_1_465, period_1_466, period_1_467,
    period_1_468, period_1_469, period_1_470, period_1_471, period_1_472, period_1_473,
    period_1_474, period_1_475, period_1_476, period_1_477, period_1_478, period_1_479]

assert_standard_axioms periods_1_450

end Redstone.Exhaustive.HopperClock
