import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `660 ≤ j < 690` (`periods_1_660`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 660. -/
def start_1_660 : Level := canon clock1 660

checkpoints c1p660 := sched1 from start_1_660

theorem period_1_660 : Period clock1 660 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_660 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p660_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_660) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_660).overflow = false
    rw [c1p660_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_660) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_660).overflow = false
    rw [c1p660_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_660) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_660).overflow = false
    rw [c1p660_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_660) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_660).overflow = false
    rw [c1p660_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_660) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_660).overflow = false
    rw [c1p660_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_660) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_660).overflow = false
    rw [c1p660_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_660) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_660).overflow = false
    rw [c1p660_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_660) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_660).overflow = false
    rw [c1p660_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_660) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_660).overflow = false
    rw [c1p660_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_660) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_660).overflow = false
    rw [c1p660_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_660) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_660).overflow = false
    rw [c1p660_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_660) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_660).overflow = false
    rw [c1p660_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_660) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_660).overflow = false
    rw [c1p660_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 661. -/
def start_1_661 : Level := canon clock1 661

checkpoints c1p661 := sched1 from start_1_661

theorem period_1_661 : Period clock1 661 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_661 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p661_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_661) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_661).overflow = false
    rw [c1p661_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_661) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_661).overflow = false
    rw [c1p661_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_661) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_661).overflow = false
    rw [c1p661_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_661) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_661).overflow = false
    rw [c1p661_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_661) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_661).overflow = false
    rw [c1p661_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_661) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_661).overflow = false
    rw [c1p661_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_661) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_661).overflow = false
    rw [c1p661_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_661) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_661).overflow = false
    rw [c1p661_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_661) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_661).overflow = false
    rw [c1p661_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_661) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_661).overflow = false
    rw [c1p661_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_661) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_661).overflow = false
    rw [c1p661_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_661) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_661).overflow = false
    rw [c1p661_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_661) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_661).overflow = false
    rw [c1p661_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 662. -/
def start_1_662 : Level := canon clock1 662

checkpoints c1p662 := sched1 from start_1_662

theorem period_1_662 : Period clock1 662 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_662 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p662_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_662) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_662).overflow = false
    rw [c1p662_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_662) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_662).overflow = false
    rw [c1p662_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_662) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_662).overflow = false
    rw [c1p662_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_662) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_662).overflow = false
    rw [c1p662_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_662) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_662).overflow = false
    rw [c1p662_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_662) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_662).overflow = false
    rw [c1p662_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_662) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_662).overflow = false
    rw [c1p662_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_662) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_662).overflow = false
    rw [c1p662_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_662) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_662).overflow = false
    rw [c1p662_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_662) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_662).overflow = false
    rw [c1p662_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_662) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_662).overflow = false
    rw [c1p662_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_662) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_662).overflow = false
    rw [c1p662_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_662) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_662).overflow = false
    rw [c1p662_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 663. -/
def start_1_663 : Level := canon clock1 663

checkpoints c1p663 := sched1 from start_1_663

theorem period_1_663 : Period clock1 663 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_663 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p663_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_663) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_663).overflow = false
    rw [c1p663_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_663) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_663).overflow = false
    rw [c1p663_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_663) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_663).overflow = false
    rw [c1p663_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_663) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_663).overflow = false
    rw [c1p663_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_663) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_663).overflow = false
    rw [c1p663_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_663) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_663).overflow = false
    rw [c1p663_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_663) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_663).overflow = false
    rw [c1p663_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_663) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_663).overflow = false
    rw [c1p663_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_663) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_663).overflow = false
    rw [c1p663_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_663) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_663).overflow = false
    rw [c1p663_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_663) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_663).overflow = false
    rw [c1p663_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_663) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_663).overflow = false
    rw [c1p663_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_663) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_663).overflow = false
    rw [c1p663_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 664. -/
def start_1_664 : Level := canon clock1 664

checkpoints c1p664 := sched1 from start_1_664

theorem period_1_664 : Period clock1 664 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_664 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p664_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_664) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_664).overflow = false
    rw [c1p664_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_664) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_664).overflow = false
    rw [c1p664_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_664) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_664).overflow = false
    rw [c1p664_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_664) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_664).overflow = false
    rw [c1p664_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_664) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_664).overflow = false
    rw [c1p664_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_664) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_664).overflow = false
    rw [c1p664_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_664) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_664).overflow = false
    rw [c1p664_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_664) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_664).overflow = false
    rw [c1p664_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_664) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_664).overflow = false
    rw [c1p664_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_664) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_664).overflow = false
    rw [c1p664_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_664) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_664).overflow = false
    rw [c1p664_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_664) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_664).overflow = false
    rw [c1p664_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_664) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_664).overflow = false
    rw [c1p664_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 665. -/
def start_1_665 : Level := canon clock1 665

checkpoints c1p665 := sched1 from start_1_665

theorem period_1_665 : Period clock1 665 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_665 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p665_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_665) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_665).overflow = false
    rw [c1p665_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_665) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_665).overflow = false
    rw [c1p665_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_665) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_665).overflow = false
    rw [c1p665_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_665) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_665).overflow = false
    rw [c1p665_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_665) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_665).overflow = false
    rw [c1p665_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_665) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_665).overflow = false
    rw [c1p665_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_665) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_665).overflow = false
    rw [c1p665_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_665) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_665).overflow = false
    rw [c1p665_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_665) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_665).overflow = false
    rw [c1p665_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_665) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_665).overflow = false
    rw [c1p665_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_665) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_665).overflow = false
    rw [c1p665_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_665) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_665).overflow = false
    rw [c1p665_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_665) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_665).overflow = false
    rw [c1p665_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 666. -/
def start_1_666 : Level := canon clock1 666

checkpoints c1p666 := sched1 from start_1_666

theorem period_1_666 : Period clock1 666 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_666 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p666_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_666) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_666).overflow = false
    rw [c1p666_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_666) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_666).overflow = false
    rw [c1p666_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_666) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_666).overflow = false
    rw [c1p666_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_666) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_666).overflow = false
    rw [c1p666_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_666) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_666).overflow = false
    rw [c1p666_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_666) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_666).overflow = false
    rw [c1p666_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_666) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_666).overflow = false
    rw [c1p666_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_666) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_666).overflow = false
    rw [c1p666_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_666) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_666).overflow = false
    rw [c1p666_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_666) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_666).overflow = false
    rw [c1p666_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_666) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_666).overflow = false
    rw [c1p666_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_666) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_666).overflow = false
    rw [c1p666_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_666) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_666).overflow = false
    rw [c1p666_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 667. -/
def start_1_667 : Level := canon clock1 667

checkpoints c1p667 := sched1 from start_1_667

theorem period_1_667 : Period clock1 667 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_667 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p667_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_667) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_667).overflow = false
    rw [c1p667_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_667) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_667).overflow = false
    rw [c1p667_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_667) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_667).overflow = false
    rw [c1p667_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_667) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_667).overflow = false
    rw [c1p667_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_667) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_667).overflow = false
    rw [c1p667_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_667) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_667).overflow = false
    rw [c1p667_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_667) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_667).overflow = false
    rw [c1p667_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_667) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_667).overflow = false
    rw [c1p667_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_667) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_667).overflow = false
    rw [c1p667_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_667) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_667).overflow = false
    rw [c1p667_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_667) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_667).overflow = false
    rw [c1p667_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_667) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_667).overflow = false
    rw [c1p667_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_667) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_667).overflow = false
    rw [c1p667_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 668. -/
def start_1_668 : Level := canon clock1 668

checkpoints c1p668 := sched1 from start_1_668

theorem period_1_668 : Period clock1 668 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_668 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p668_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_668) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_668).overflow = false
    rw [c1p668_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_668) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_668).overflow = false
    rw [c1p668_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_668) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_668).overflow = false
    rw [c1p668_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_668) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_668).overflow = false
    rw [c1p668_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_668) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_668).overflow = false
    rw [c1p668_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_668) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_668).overflow = false
    rw [c1p668_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_668) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_668).overflow = false
    rw [c1p668_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_668) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_668).overflow = false
    rw [c1p668_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_668) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_668).overflow = false
    rw [c1p668_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_668) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_668).overflow = false
    rw [c1p668_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_668) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_668).overflow = false
    rw [c1p668_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_668) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_668).overflow = false
    rw [c1p668_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_668) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_668).overflow = false
    rw [c1p668_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 669. -/
def start_1_669 : Level := canon clock1 669

checkpoints c1p669 := sched1 from start_1_669

theorem period_1_669 : Period clock1 669 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_669 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p669_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_669) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_669).overflow = false
    rw [c1p669_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_669) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_669).overflow = false
    rw [c1p669_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_669) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_669).overflow = false
    rw [c1p669_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_669) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_669).overflow = false
    rw [c1p669_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_669) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_669).overflow = false
    rw [c1p669_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_669) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_669).overflow = false
    rw [c1p669_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_669) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_669).overflow = false
    rw [c1p669_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_669) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_669).overflow = false
    rw [c1p669_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_669) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_669).overflow = false
    rw [c1p669_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_669) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_669).overflow = false
    rw [c1p669_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_669) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_669).overflow = false
    rw [c1p669_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_669) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_669).overflow = false
    rw [c1p669_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_669) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_669).overflow = false
    rw [c1p669_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 670. -/
def start_1_670 : Level := canon clock1 670

checkpoints c1p670 := sched1 from start_1_670

theorem period_1_670 : Period clock1 670 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_670 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p670_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_670) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_670).overflow = false
    rw [c1p670_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_670) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_670).overflow = false
    rw [c1p670_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_670) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_670).overflow = false
    rw [c1p670_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_670) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_670).overflow = false
    rw [c1p670_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_670) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_670).overflow = false
    rw [c1p670_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_670) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_670).overflow = false
    rw [c1p670_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_670) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_670).overflow = false
    rw [c1p670_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_670) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_670).overflow = false
    rw [c1p670_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_670) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_670).overflow = false
    rw [c1p670_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_670) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_670).overflow = false
    rw [c1p670_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_670) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_670).overflow = false
    rw [c1p670_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_670) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_670).overflow = false
    rw [c1p670_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_670) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_670).overflow = false
    rw [c1p670_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 671. -/
def start_1_671 : Level := canon clock1 671

checkpoints c1p671 := sched1 from start_1_671

theorem period_1_671 : Period clock1 671 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_671 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p671_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_671) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_671).overflow = false
    rw [c1p671_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_671) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_671).overflow = false
    rw [c1p671_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_671) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_671).overflow = false
    rw [c1p671_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_671) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_671).overflow = false
    rw [c1p671_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_671) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_671).overflow = false
    rw [c1p671_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_671) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_671).overflow = false
    rw [c1p671_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_671) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_671).overflow = false
    rw [c1p671_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_671) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_671).overflow = false
    rw [c1p671_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_671) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_671).overflow = false
    rw [c1p671_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_671) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_671).overflow = false
    rw [c1p671_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_671) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_671).overflow = false
    rw [c1p671_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_671) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_671).overflow = false
    rw [c1p671_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_671) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_671).overflow = false
    rw [c1p671_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 672. -/
def start_1_672 : Level := canon clock1 672

checkpoints c1p672 := sched1 from start_1_672

theorem period_1_672 : Period clock1 672 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_672 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p672_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_672) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_672).overflow = false
    rw [c1p672_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_672) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_672).overflow = false
    rw [c1p672_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_672) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_672).overflow = false
    rw [c1p672_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_672) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_672).overflow = false
    rw [c1p672_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_672) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_672).overflow = false
    rw [c1p672_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_672) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_672).overflow = false
    rw [c1p672_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_672) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_672).overflow = false
    rw [c1p672_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_672) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_672).overflow = false
    rw [c1p672_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_672) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_672).overflow = false
    rw [c1p672_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_672) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_672).overflow = false
    rw [c1p672_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_672) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_672).overflow = false
    rw [c1p672_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_672) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_672).overflow = false
    rw [c1p672_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_672) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_672).overflow = false
    rw [c1p672_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 673. -/
def start_1_673 : Level := canon clock1 673

checkpoints c1p673 := sched1 from start_1_673

theorem period_1_673 : Period clock1 673 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_673 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p673_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_673) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_673).overflow = false
    rw [c1p673_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_673) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_673).overflow = false
    rw [c1p673_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_673) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_673).overflow = false
    rw [c1p673_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_673) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_673).overflow = false
    rw [c1p673_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_673) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_673).overflow = false
    rw [c1p673_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_673) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_673).overflow = false
    rw [c1p673_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_673) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_673).overflow = false
    rw [c1p673_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_673) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_673).overflow = false
    rw [c1p673_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_673) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_673).overflow = false
    rw [c1p673_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_673) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_673).overflow = false
    rw [c1p673_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_673) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_673).overflow = false
    rw [c1p673_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_673) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_673).overflow = false
    rw [c1p673_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_673) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_673).overflow = false
    rw [c1p673_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 674. -/
def start_1_674 : Level := canon clock1 674

checkpoints c1p674 := sched1 from start_1_674

theorem period_1_674 : Period clock1 674 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_674 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p674_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_674) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_674).overflow = false
    rw [c1p674_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_674) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_674).overflow = false
    rw [c1p674_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_674) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_674).overflow = false
    rw [c1p674_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_674) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_674).overflow = false
    rw [c1p674_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_674) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_674).overflow = false
    rw [c1p674_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_674) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_674).overflow = false
    rw [c1p674_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_674) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_674).overflow = false
    rw [c1p674_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_674) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_674).overflow = false
    rw [c1p674_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_674) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_674).overflow = false
    rw [c1p674_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_674) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_674).overflow = false
    rw [c1p674_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_674) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_674).overflow = false
    rw [c1p674_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_674) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_674).overflow = false
    rw [c1p674_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_674) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_674).overflow = false
    rw [c1p674_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 675. -/
def start_1_675 : Level := canon clock1 675

checkpoints c1p675 := sched1 from start_1_675

theorem period_1_675 : Period clock1 675 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_675 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p675_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_675) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_675).overflow = false
    rw [c1p675_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_675) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_675).overflow = false
    rw [c1p675_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_675) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_675).overflow = false
    rw [c1p675_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_675) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_675).overflow = false
    rw [c1p675_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_675) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_675).overflow = false
    rw [c1p675_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_675) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_675).overflow = false
    rw [c1p675_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_675) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_675).overflow = false
    rw [c1p675_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_675) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_675).overflow = false
    rw [c1p675_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_675) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_675).overflow = false
    rw [c1p675_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_675) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_675).overflow = false
    rw [c1p675_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_675) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_675).overflow = false
    rw [c1p675_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_675) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_675).overflow = false
    rw [c1p675_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_675) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_675).overflow = false
    rw [c1p675_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 676. -/
def start_1_676 : Level := canon clock1 676

checkpoints c1p676 := sched1 from start_1_676

theorem period_1_676 : Period clock1 676 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_676 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p676_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_676) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_676).overflow = false
    rw [c1p676_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_676) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_676).overflow = false
    rw [c1p676_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_676) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_676).overflow = false
    rw [c1p676_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_676) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_676).overflow = false
    rw [c1p676_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_676) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_676).overflow = false
    rw [c1p676_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_676) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_676).overflow = false
    rw [c1p676_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_676) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_676).overflow = false
    rw [c1p676_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_676) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_676).overflow = false
    rw [c1p676_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_676) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_676).overflow = false
    rw [c1p676_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_676) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_676).overflow = false
    rw [c1p676_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_676) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_676).overflow = false
    rw [c1p676_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_676) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_676).overflow = false
    rw [c1p676_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_676) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_676).overflow = false
    rw [c1p676_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 677. -/
def start_1_677 : Level := canon clock1 677

checkpoints c1p677 := sched1 from start_1_677

theorem period_1_677 : Period clock1 677 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_677 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p677_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_677) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_677).overflow = false
    rw [c1p677_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_677) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_677).overflow = false
    rw [c1p677_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_677) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_677).overflow = false
    rw [c1p677_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_677) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_677).overflow = false
    rw [c1p677_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_677) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_677).overflow = false
    rw [c1p677_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_677) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_677).overflow = false
    rw [c1p677_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_677) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_677).overflow = false
    rw [c1p677_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_677) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_677).overflow = false
    rw [c1p677_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_677) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_677).overflow = false
    rw [c1p677_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_677) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_677).overflow = false
    rw [c1p677_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_677) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_677).overflow = false
    rw [c1p677_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_677) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_677).overflow = false
    rw [c1p677_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_677) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_677).overflow = false
    rw [c1p677_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 678. -/
def start_1_678 : Level := canon clock1 678

checkpoints c1p678 := sched1 from start_1_678

theorem period_1_678 : Period clock1 678 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_678 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p678_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_678) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_678).overflow = false
    rw [c1p678_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_678) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_678).overflow = false
    rw [c1p678_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_678) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_678).overflow = false
    rw [c1p678_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_678) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_678).overflow = false
    rw [c1p678_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_678) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_678).overflow = false
    rw [c1p678_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_678) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_678).overflow = false
    rw [c1p678_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_678) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_678).overflow = false
    rw [c1p678_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_678) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_678).overflow = false
    rw [c1p678_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_678) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_678).overflow = false
    rw [c1p678_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_678) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_678).overflow = false
    rw [c1p678_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_678) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_678).overflow = false
    rw [c1p678_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_678) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_678).overflow = false
    rw [c1p678_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_678) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_678).overflow = false
    rw [c1p678_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 679. -/
def start_1_679 : Level := canon clock1 679

checkpoints c1p679 := sched1 from start_1_679

theorem period_1_679 : Period clock1 679 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_679 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p679_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_679) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_679).overflow = false
    rw [c1p679_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_679) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_679).overflow = false
    rw [c1p679_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_679) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_679).overflow = false
    rw [c1p679_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_679) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_679).overflow = false
    rw [c1p679_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_679) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_679).overflow = false
    rw [c1p679_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_679) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_679).overflow = false
    rw [c1p679_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_679) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_679).overflow = false
    rw [c1p679_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_679) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_679).overflow = false
    rw [c1p679_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_679) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_679).overflow = false
    rw [c1p679_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_679) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_679).overflow = false
    rw [c1p679_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_679) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_679).overflow = false
    rw [c1p679_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_679) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_679).overflow = false
    rw [c1p679_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_679) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_679).overflow = false
    rw [c1p679_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 680. -/
def start_1_680 : Level := canon clock1 680

checkpoints c1p680 := sched1 from start_1_680

theorem period_1_680 : Period clock1 680 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_680 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p680_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_680) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_680).overflow = false
    rw [c1p680_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_680) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_680).overflow = false
    rw [c1p680_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_680) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_680).overflow = false
    rw [c1p680_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_680) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_680).overflow = false
    rw [c1p680_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_680) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_680).overflow = false
    rw [c1p680_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_680) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_680).overflow = false
    rw [c1p680_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_680) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_680).overflow = false
    rw [c1p680_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_680) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_680).overflow = false
    rw [c1p680_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_680) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_680).overflow = false
    rw [c1p680_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_680) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_680).overflow = false
    rw [c1p680_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_680) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_680).overflow = false
    rw [c1p680_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_680) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_680).overflow = false
    rw [c1p680_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_680) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_680).overflow = false
    rw [c1p680_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 681. -/
def start_1_681 : Level := canon clock1 681

checkpoints c1p681 := sched1 from start_1_681

theorem period_1_681 : Period clock1 681 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_681 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p681_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_681) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_681).overflow = false
    rw [c1p681_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_681) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_681).overflow = false
    rw [c1p681_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_681) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_681).overflow = false
    rw [c1p681_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_681) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_681).overflow = false
    rw [c1p681_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_681) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_681).overflow = false
    rw [c1p681_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_681) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_681).overflow = false
    rw [c1p681_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_681) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_681).overflow = false
    rw [c1p681_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_681) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_681).overflow = false
    rw [c1p681_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_681) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_681).overflow = false
    rw [c1p681_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_681) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_681).overflow = false
    rw [c1p681_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_681) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_681).overflow = false
    rw [c1p681_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_681) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_681).overflow = false
    rw [c1p681_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_681) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_681).overflow = false
    rw [c1p681_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 682. -/
def start_1_682 : Level := canon clock1 682

checkpoints c1p682 := sched1 from start_1_682

theorem period_1_682 : Period clock1 682 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_682 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p682_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_682) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_682).overflow = false
    rw [c1p682_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_682) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_682).overflow = false
    rw [c1p682_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_682) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_682).overflow = false
    rw [c1p682_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_682) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_682).overflow = false
    rw [c1p682_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_682) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_682).overflow = false
    rw [c1p682_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_682) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_682).overflow = false
    rw [c1p682_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_682) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_682).overflow = false
    rw [c1p682_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_682) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_682).overflow = false
    rw [c1p682_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_682) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_682).overflow = false
    rw [c1p682_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_682) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_682).overflow = false
    rw [c1p682_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_682) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_682).overflow = false
    rw [c1p682_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_682) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_682).overflow = false
    rw [c1p682_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_682) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_682).overflow = false
    rw [c1p682_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 683. -/
def start_1_683 : Level := canon clock1 683

checkpoints c1p683 := sched1 from start_1_683

theorem period_1_683 : Period clock1 683 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_683 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p683_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_683) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_683).overflow = false
    rw [c1p683_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_683) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_683).overflow = false
    rw [c1p683_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_683) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_683).overflow = false
    rw [c1p683_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_683) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_683).overflow = false
    rw [c1p683_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_683) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_683).overflow = false
    rw [c1p683_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_683) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_683).overflow = false
    rw [c1p683_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_683) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_683).overflow = false
    rw [c1p683_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_683) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_683).overflow = false
    rw [c1p683_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_683) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_683).overflow = false
    rw [c1p683_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_683) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_683).overflow = false
    rw [c1p683_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_683) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_683).overflow = false
    rw [c1p683_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_683) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_683).overflow = false
    rw [c1p683_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_683) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_683).overflow = false
    rw [c1p683_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 684. -/
def start_1_684 : Level := canon clock1 684

checkpoints c1p684 := sched1 from start_1_684

theorem period_1_684 : Period clock1 684 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_684 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p684_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_684) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_684).overflow = false
    rw [c1p684_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_684) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_684).overflow = false
    rw [c1p684_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_684) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_684).overflow = false
    rw [c1p684_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_684) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_684).overflow = false
    rw [c1p684_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_684) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_684).overflow = false
    rw [c1p684_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_684) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_684).overflow = false
    rw [c1p684_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_684) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_684).overflow = false
    rw [c1p684_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_684) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_684).overflow = false
    rw [c1p684_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_684) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_684).overflow = false
    rw [c1p684_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_684) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_684).overflow = false
    rw [c1p684_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_684) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_684).overflow = false
    rw [c1p684_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_684) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_684).overflow = false
    rw [c1p684_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_684) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_684).overflow = false
    rw [c1p684_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 685. -/
def start_1_685 : Level := canon clock1 685

checkpoints c1p685 := sched1 from start_1_685

theorem period_1_685 : Period clock1 685 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_685 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p685_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_685) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_685).overflow = false
    rw [c1p685_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_685) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_685).overflow = false
    rw [c1p685_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_685) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_685).overflow = false
    rw [c1p685_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_685) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_685).overflow = false
    rw [c1p685_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_685) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_685).overflow = false
    rw [c1p685_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_685) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_685).overflow = false
    rw [c1p685_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_685) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_685).overflow = false
    rw [c1p685_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_685) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_685).overflow = false
    rw [c1p685_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_685) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_685).overflow = false
    rw [c1p685_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_685) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_685).overflow = false
    rw [c1p685_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_685) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_685).overflow = false
    rw [c1p685_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_685) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_685).overflow = false
    rw [c1p685_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_685) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_685).overflow = false
    rw [c1p685_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 686. -/
def start_1_686 : Level := canon clock1 686

checkpoints c1p686 := sched1 from start_1_686

theorem period_1_686 : Period clock1 686 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_686 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p686_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_686) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_686).overflow = false
    rw [c1p686_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_686) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_686).overflow = false
    rw [c1p686_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_686) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_686).overflow = false
    rw [c1p686_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_686) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_686).overflow = false
    rw [c1p686_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_686) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_686).overflow = false
    rw [c1p686_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_686) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_686).overflow = false
    rw [c1p686_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_686) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_686).overflow = false
    rw [c1p686_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_686) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_686).overflow = false
    rw [c1p686_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_686) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_686).overflow = false
    rw [c1p686_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_686) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_686).overflow = false
    rw [c1p686_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_686) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_686).overflow = false
    rw [c1p686_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_686) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_686).overflow = false
    rw [c1p686_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_686) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_686).overflow = false
    rw [c1p686_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 687. -/
def start_1_687 : Level := canon clock1 687

checkpoints c1p687 := sched1 from start_1_687

theorem period_1_687 : Period clock1 687 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_687 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p687_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_687) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_687).overflow = false
    rw [c1p687_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_687) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_687).overflow = false
    rw [c1p687_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_687) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_687).overflow = false
    rw [c1p687_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_687) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_687).overflow = false
    rw [c1p687_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_687) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_687).overflow = false
    rw [c1p687_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_687) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_687).overflow = false
    rw [c1p687_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_687) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_687).overflow = false
    rw [c1p687_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_687) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_687).overflow = false
    rw [c1p687_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_687) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_687).overflow = false
    rw [c1p687_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_687) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_687).overflow = false
    rw [c1p687_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_687) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_687).overflow = false
    rw [c1p687_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_687) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_687).overflow = false
    rw [c1p687_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_687) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_687).overflow = false
    rw [c1p687_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 688. -/
def start_1_688 : Level := canon clock1 688

checkpoints c1p688 := sched1 from start_1_688

theorem period_1_688 : Period clock1 688 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_688 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p688_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_688) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_688).overflow = false
    rw [c1p688_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_688) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_688).overflow = false
    rw [c1p688_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_688) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_688).overflow = false
    rw [c1p688_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_688) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_688).overflow = false
    rw [c1p688_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_688) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_688).overflow = false
    rw [c1p688_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_688) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_688).overflow = false
    rw [c1p688_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_688) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_688).overflow = false
    rw [c1p688_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_688) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_688).overflow = false
    rw [c1p688_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_688) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_688).overflow = false
    rw [c1p688_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_688) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_688).overflow = false
    rw [c1p688_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_688) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_688).overflow = false
    rw [c1p688_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_688) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_688).overflow = false
    rw [c1p688_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_688) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_688).overflow = false
    rw [c1p688_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 689. -/
def start_1_689 : Level := canon clock1 689

checkpoints c1p689 := sched1 from start_1_689

theorem period_1_689 : Period clock1 689 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_689 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p689_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_689) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_689).overflow = false
    rw [c1p689_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_689) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_689).overflow = false
    rw [c1p689_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_689) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_689).overflow = false
    rw [c1p689_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_689) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_689).overflow = false
    rw [c1p689_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_689) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_689).overflow = false
    rw [c1p689_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_689) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_689).overflow = false
    rw [c1p689_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_689) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_689).overflow = false
    rw [c1p689_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_689) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_689).overflow = false
    rw [c1p689_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_689) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_689).overflow = false
    rw [c1p689_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_689) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_689).overflow = false
    rw [c1p689_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_689) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_689).overflow = false
    rw [c1p689_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_689) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_689).overflow = false
    rw [c1p689_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_689) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_689).overflow = false
    rw [c1p689_run_13]
    circuit_decide

theorem periods_1_660 (j : ℕ) (h1 : 660 ≤ j) (h2 : j < 690) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_660, period_1_661, period_1_662, period_1_663, period_1_664, period_1_665,
    period_1_666, period_1_667, period_1_668, period_1_669, period_1_670, period_1_671,
    period_1_672, period_1_673, period_1_674, period_1_675, period_1_676, period_1_677,
    period_1_678, period_1_679, period_1_680, period_1_681, period_1_682, period_1_683,
    period_1_684, period_1_685, period_1_686, period_1_687, period_1_688, period_1_689]

assert_standard_axioms periods_1_660

end Redstone.Exhaustive.HopperClock
