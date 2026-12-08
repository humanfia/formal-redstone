import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `0 ≤ j < 30` (`periods_1_0`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 0. -/
def start_1_0 : Level := canon clock1 0

checkpoints c1p0 := sched1 from start_1_0

theorem period_1_0 : Period clock1 0 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_0 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p0_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_0) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_0).overflow = false
    rw [c1p0_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_0) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_0).overflow = false
    rw [c1p0_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_0) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_0).overflow = false
    rw [c1p0_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_0) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_0).overflow = false
    rw [c1p0_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_0) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_0).overflow = false
    rw [c1p0_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_0) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_0).overflow = false
    rw [c1p0_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_0) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_0).overflow = false
    rw [c1p0_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_0) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_0).overflow = false
    rw [c1p0_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_0) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_0).overflow = false
    rw [c1p0_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_0) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_0).overflow = false
    rw [c1p0_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_0) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_0).overflow = false
    rw [c1p0_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_0) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_0).overflow = false
    rw [c1p0_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_0) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_0).overflow = false
    rw [c1p0_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 1. -/
def start_1_1 : Level := canon clock1 1

checkpoints c1p1 := sched1 from start_1_1

theorem period_1_1 : Period clock1 1 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_1 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p1_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_1) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_1).overflow = false
    rw [c1p1_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_1) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_1).overflow = false
    rw [c1p1_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_1) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_1).overflow = false
    rw [c1p1_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_1) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_1).overflow = false
    rw [c1p1_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_1) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_1).overflow = false
    rw [c1p1_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_1) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_1).overflow = false
    rw [c1p1_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_1) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_1).overflow = false
    rw [c1p1_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_1) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_1).overflow = false
    rw [c1p1_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_1) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_1).overflow = false
    rw [c1p1_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_1) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_1).overflow = false
    rw [c1p1_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_1) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_1).overflow = false
    rw [c1p1_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_1) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_1).overflow = false
    rw [c1p1_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_1) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_1).overflow = false
    rw [c1p1_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 2. -/
def start_1_2 : Level := canon clock1 2

checkpoints c1p2 := sched1 from start_1_2

theorem period_1_2 : Period clock1 2 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_2 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p2_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_2) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_2).overflow = false
    rw [c1p2_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_2) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_2).overflow = false
    rw [c1p2_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_2) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_2).overflow = false
    rw [c1p2_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_2) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_2).overflow = false
    rw [c1p2_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_2) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_2).overflow = false
    rw [c1p2_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_2) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_2).overflow = false
    rw [c1p2_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_2) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_2).overflow = false
    rw [c1p2_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_2) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_2).overflow = false
    rw [c1p2_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_2) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_2).overflow = false
    rw [c1p2_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_2) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_2).overflow = false
    rw [c1p2_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_2) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_2).overflow = false
    rw [c1p2_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_2) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_2).overflow = false
    rw [c1p2_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_2) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_2).overflow = false
    rw [c1p2_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 3. -/
def start_1_3 : Level := canon clock1 3

checkpoints c1p3 := sched1 from start_1_3

theorem period_1_3 : Period clock1 3 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_3 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p3_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_3) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_3).overflow = false
    rw [c1p3_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_3) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_3).overflow = false
    rw [c1p3_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_3) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_3).overflow = false
    rw [c1p3_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_3) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_3).overflow = false
    rw [c1p3_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_3) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_3).overflow = false
    rw [c1p3_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_3) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_3).overflow = false
    rw [c1p3_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_3) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_3).overflow = false
    rw [c1p3_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_3) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_3).overflow = false
    rw [c1p3_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_3) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_3).overflow = false
    rw [c1p3_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_3) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_3).overflow = false
    rw [c1p3_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_3) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_3).overflow = false
    rw [c1p3_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_3) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_3).overflow = false
    rw [c1p3_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_3) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_3).overflow = false
    rw [c1p3_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 4. -/
def start_1_4 : Level := canon clock1 4

checkpoints c1p4 := sched1 from start_1_4

theorem period_1_4 : Period clock1 4 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_4 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p4_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_4) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_4).overflow = false
    rw [c1p4_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_4) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_4).overflow = false
    rw [c1p4_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_4) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_4).overflow = false
    rw [c1p4_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_4) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_4).overflow = false
    rw [c1p4_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_4) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_4).overflow = false
    rw [c1p4_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_4) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_4).overflow = false
    rw [c1p4_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_4) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_4).overflow = false
    rw [c1p4_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_4) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_4).overflow = false
    rw [c1p4_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_4) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_4).overflow = false
    rw [c1p4_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_4) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_4).overflow = false
    rw [c1p4_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_4) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_4).overflow = false
    rw [c1p4_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_4) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_4).overflow = false
    rw [c1p4_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_4) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_4).overflow = false
    rw [c1p4_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 5. -/
def start_1_5 : Level := canon clock1 5

checkpoints c1p5 := sched1 from start_1_5

theorem period_1_5 : Period clock1 5 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_5 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p5_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_5) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_5).overflow = false
    rw [c1p5_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_5) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_5).overflow = false
    rw [c1p5_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_5) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_5).overflow = false
    rw [c1p5_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_5) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_5).overflow = false
    rw [c1p5_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_5) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_5).overflow = false
    rw [c1p5_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_5) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_5).overflow = false
    rw [c1p5_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_5) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_5).overflow = false
    rw [c1p5_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_5) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_5).overflow = false
    rw [c1p5_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_5) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_5).overflow = false
    rw [c1p5_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_5) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_5).overflow = false
    rw [c1p5_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_5) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_5).overflow = false
    rw [c1p5_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_5) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_5).overflow = false
    rw [c1p5_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_5) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_5).overflow = false
    rw [c1p5_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 6. -/
def start_1_6 : Level := canon clock1 6

checkpoints c1p6 := sched1 from start_1_6

theorem period_1_6 : Period clock1 6 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_6 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p6_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_6) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_6).overflow = false
    rw [c1p6_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_6) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_6).overflow = false
    rw [c1p6_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_6) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_6).overflow = false
    rw [c1p6_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_6) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_6).overflow = false
    rw [c1p6_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_6) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_6).overflow = false
    rw [c1p6_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_6) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_6).overflow = false
    rw [c1p6_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_6) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_6).overflow = false
    rw [c1p6_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_6) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_6).overflow = false
    rw [c1p6_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_6) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_6).overflow = false
    rw [c1p6_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_6) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_6).overflow = false
    rw [c1p6_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_6) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_6).overflow = false
    rw [c1p6_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_6) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_6).overflow = false
    rw [c1p6_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_6) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_6).overflow = false
    rw [c1p6_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 7. -/
def start_1_7 : Level := canon clock1 7

checkpoints c1p7 := sched1 from start_1_7

theorem period_1_7 : Period clock1 7 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_7 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p7_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_7) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_7).overflow = false
    rw [c1p7_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_7) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_7).overflow = false
    rw [c1p7_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_7) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_7).overflow = false
    rw [c1p7_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_7) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_7).overflow = false
    rw [c1p7_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_7) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_7).overflow = false
    rw [c1p7_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_7) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_7).overflow = false
    rw [c1p7_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_7) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_7).overflow = false
    rw [c1p7_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_7) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_7).overflow = false
    rw [c1p7_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_7) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_7).overflow = false
    rw [c1p7_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_7) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_7).overflow = false
    rw [c1p7_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_7) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_7).overflow = false
    rw [c1p7_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_7) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_7).overflow = false
    rw [c1p7_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_7) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_7).overflow = false
    rw [c1p7_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 8. -/
def start_1_8 : Level := canon clock1 8

checkpoints c1p8 := sched1 from start_1_8

theorem period_1_8 : Period clock1 8 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_8 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p8_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_8) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_8).overflow = false
    rw [c1p8_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_8) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_8).overflow = false
    rw [c1p8_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_8) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_8).overflow = false
    rw [c1p8_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_8) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_8).overflow = false
    rw [c1p8_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_8) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_8).overflow = false
    rw [c1p8_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_8) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_8).overflow = false
    rw [c1p8_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_8) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_8).overflow = false
    rw [c1p8_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_8) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_8).overflow = false
    rw [c1p8_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_8) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_8).overflow = false
    rw [c1p8_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_8) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_8).overflow = false
    rw [c1p8_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_8) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_8).overflow = false
    rw [c1p8_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_8) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_8).overflow = false
    rw [c1p8_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_8) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_8).overflow = false
    rw [c1p8_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 9. -/
def start_1_9 : Level := canon clock1 9

checkpoints c1p9 := sched1 from start_1_9

theorem period_1_9 : Period clock1 9 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_9 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p9_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_9) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_9).overflow = false
    rw [c1p9_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_9) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_9).overflow = false
    rw [c1p9_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_9) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_9).overflow = false
    rw [c1p9_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_9) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_9).overflow = false
    rw [c1p9_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_9) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_9).overflow = false
    rw [c1p9_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_9) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_9).overflow = false
    rw [c1p9_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_9) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_9).overflow = false
    rw [c1p9_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_9) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_9).overflow = false
    rw [c1p9_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_9) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_9).overflow = false
    rw [c1p9_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_9) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_9).overflow = false
    rw [c1p9_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_9) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_9).overflow = false
    rw [c1p9_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_9) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_9).overflow = false
    rw [c1p9_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_9) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_9).overflow = false
    rw [c1p9_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 10. -/
def start_1_10 : Level := canon clock1 10

checkpoints c1p10 := sched1 from start_1_10

theorem period_1_10 : Period clock1 10 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_10 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p10_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_10) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_10).overflow = false
    rw [c1p10_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_10) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_10).overflow = false
    rw [c1p10_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_10) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_10).overflow = false
    rw [c1p10_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_10) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_10).overflow = false
    rw [c1p10_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_10) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_10).overflow = false
    rw [c1p10_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_10) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_10).overflow = false
    rw [c1p10_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_10) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_10).overflow = false
    rw [c1p10_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_10) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_10).overflow = false
    rw [c1p10_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_10) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_10).overflow = false
    rw [c1p10_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_10) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_10).overflow = false
    rw [c1p10_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_10) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_10).overflow = false
    rw [c1p10_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_10) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_10).overflow = false
    rw [c1p10_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_10) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_10).overflow = false
    rw [c1p10_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 11. -/
def start_1_11 : Level := canon clock1 11

checkpoints c1p11 := sched1 from start_1_11

theorem period_1_11 : Period clock1 11 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_11 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p11_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_11) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_11).overflow = false
    rw [c1p11_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_11) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_11).overflow = false
    rw [c1p11_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_11) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_11).overflow = false
    rw [c1p11_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_11) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_11).overflow = false
    rw [c1p11_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_11) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_11).overflow = false
    rw [c1p11_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_11) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_11).overflow = false
    rw [c1p11_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_11) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_11).overflow = false
    rw [c1p11_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_11) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_11).overflow = false
    rw [c1p11_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_11) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_11).overflow = false
    rw [c1p11_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_11) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_11).overflow = false
    rw [c1p11_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_11) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_11).overflow = false
    rw [c1p11_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_11) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_11).overflow = false
    rw [c1p11_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_11) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_11).overflow = false
    rw [c1p11_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 12. -/
def start_1_12 : Level := canon clock1 12

checkpoints c1p12 := sched1 from start_1_12

theorem period_1_12 : Period clock1 12 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_12 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p12_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_12) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_12).overflow = false
    rw [c1p12_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_12) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_12).overflow = false
    rw [c1p12_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_12) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_12).overflow = false
    rw [c1p12_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_12) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_12).overflow = false
    rw [c1p12_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_12) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_12).overflow = false
    rw [c1p12_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_12) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_12).overflow = false
    rw [c1p12_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_12) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_12).overflow = false
    rw [c1p12_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_12) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_12).overflow = false
    rw [c1p12_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_12) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_12).overflow = false
    rw [c1p12_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_12) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_12).overflow = false
    rw [c1p12_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_12) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_12).overflow = false
    rw [c1p12_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_12) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_12).overflow = false
    rw [c1p12_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_12) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_12).overflow = false
    rw [c1p12_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 13. -/
def start_1_13 : Level := canon clock1 13

checkpoints c1p13 := sched1 from start_1_13

theorem period_1_13 : Period clock1 13 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_13 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p13_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_13) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_13).overflow = false
    rw [c1p13_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_13) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_13).overflow = false
    rw [c1p13_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_13) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_13).overflow = false
    rw [c1p13_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_13) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_13).overflow = false
    rw [c1p13_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_13) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_13).overflow = false
    rw [c1p13_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_13) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_13).overflow = false
    rw [c1p13_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_13) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_13).overflow = false
    rw [c1p13_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_13) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_13).overflow = false
    rw [c1p13_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_13) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_13).overflow = false
    rw [c1p13_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_13) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_13).overflow = false
    rw [c1p13_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_13) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_13).overflow = false
    rw [c1p13_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_13) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_13).overflow = false
    rw [c1p13_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_13) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_13).overflow = false
    rw [c1p13_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 14. -/
def start_1_14 : Level := canon clock1 14

checkpoints c1p14 := sched1 from start_1_14

theorem period_1_14 : Period clock1 14 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_14 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p14_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_14) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_14).overflow = false
    rw [c1p14_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_14) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_14).overflow = false
    rw [c1p14_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_14) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_14).overflow = false
    rw [c1p14_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_14) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_14).overflow = false
    rw [c1p14_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_14) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_14).overflow = false
    rw [c1p14_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_14) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_14).overflow = false
    rw [c1p14_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_14) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_14).overflow = false
    rw [c1p14_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_14) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_14).overflow = false
    rw [c1p14_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_14) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_14).overflow = false
    rw [c1p14_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_14) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_14).overflow = false
    rw [c1p14_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_14) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_14).overflow = false
    rw [c1p14_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_14) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_14).overflow = false
    rw [c1p14_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_14) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_14).overflow = false
    rw [c1p14_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 15. -/
def start_1_15 : Level := canon clock1 15

checkpoints c1p15 := sched1 from start_1_15

theorem period_1_15 : Period clock1 15 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_15 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p15_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_15) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_15).overflow = false
    rw [c1p15_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_15) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_15).overflow = false
    rw [c1p15_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_15) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_15).overflow = false
    rw [c1p15_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_15) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_15).overflow = false
    rw [c1p15_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_15) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_15).overflow = false
    rw [c1p15_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_15) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_15).overflow = false
    rw [c1p15_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_15) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_15).overflow = false
    rw [c1p15_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_15) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_15).overflow = false
    rw [c1p15_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_15) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_15).overflow = false
    rw [c1p15_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_15) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_15).overflow = false
    rw [c1p15_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_15) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_15).overflow = false
    rw [c1p15_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_15) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_15).overflow = false
    rw [c1p15_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_15) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_15).overflow = false
    rw [c1p15_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 16. -/
def start_1_16 : Level := canon clock1 16

checkpoints c1p16 := sched1 from start_1_16

theorem period_1_16 : Period clock1 16 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_16 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p16_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_16) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_16).overflow = false
    rw [c1p16_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_16) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_16).overflow = false
    rw [c1p16_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_16) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_16).overflow = false
    rw [c1p16_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_16) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_16).overflow = false
    rw [c1p16_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_16) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_16).overflow = false
    rw [c1p16_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_16) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_16).overflow = false
    rw [c1p16_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_16) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_16).overflow = false
    rw [c1p16_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_16) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_16).overflow = false
    rw [c1p16_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_16) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_16).overflow = false
    rw [c1p16_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_16) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_16).overflow = false
    rw [c1p16_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_16) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_16).overflow = false
    rw [c1p16_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_16) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_16).overflow = false
    rw [c1p16_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_16) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_16).overflow = false
    rw [c1p16_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 17. -/
def start_1_17 : Level := canon clock1 17

checkpoints c1p17 := sched1 from start_1_17

theorem period_1_17 : Period clock1 17 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_17 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p17_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_17) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_17).overflow = false
    rw [c1p17_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_17) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_17).overflow = false
    rw [c1p17_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_17) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_17).overflow = false
    rw [c1p17_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_17) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_17).overflow = false
    rw [c1p17_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_17) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_17).overflow = false
    rw [c1p17_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_17) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_17).overflow = false
    rw [c1p17_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_17) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_17).overflow = false
    rw [c1p17_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_17) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_17).overflow = false
    rw [c1p17_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_17) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_17).overflow = false
    rw [c1p17_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_17) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_17).overflow = false
    rw [c1p17_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_17) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_17).overflow = false
    rw [c1p17_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_17) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_17).overflow = false
    rw [c1p17_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_17) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_17).overflow = false
    rw [c1p17_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 18. -/
def start_1_18 : Level := canon clock1 18

checkpoints c1p18 := sched1 from start_1_18

theorem period_1_18 : Period clock1 18 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_18 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p18_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_18) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_18).overflow = false
    rw [c1p18_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_18) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_18).overflow = false
    rw [c1p18_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_18) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_18).overflow = false
    rw [c1p18_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_18) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_18).overflow = false
    rw [c1p18_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_18) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_18).overflow = false
    rw [c1p18_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_18) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_18).overflow = false
    rw [c1p18_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_18) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_18).overflow = false
    rw [c1p18_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_18) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_18).overflow = false
    rw [c1p18_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_18) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_18).overflow = false
    rw [c1p18_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_18) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_18).overflow = false
    rw [c1p18_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_18) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_18).overflow = false
    rw [c1p18_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_18) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_18).overflow = false
    rw [c1p18_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_18) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_18).overflow = false
    rw [c1p18_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 19. -/
def start_1_19 : Level := canon clock1 19

checkpoints c1p19 := sched1 from start_1_19

theorem period_1_19 : Period clock1 19 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_19 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p19_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_19) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_19).overflow = false
    rw [c1p19_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_19) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_19).overflow = false
    rw [c1p19_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_19) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_19).overflow = false
    rw [c1p19_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_19) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_19).overflow = false
    rw [c1p19_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_19) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_19).overflow = false
    rw [c1p19_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_19) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_19).overflow = false
    rw [c1p19_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_19) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_19).overflow = false
    rw [c1p19_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_19) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_19).overflow = false
    rw [c1p19_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_19) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_19).overflow = false
    rw [c1p19_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_19) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_19).overflow = false
    rw [c1p19_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_19) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_19).overflow = false
    rw [c1p19_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_19) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_19).overflow = false
    rw [c1p19_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_19) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_19).overflow = false
    rw [c1p19_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 20. -/
def start_1_20 : Level := canon clock1 20

checkpoints c1p20 := sched1 from start_1_20

theorem period_1_20 : Period clock1 20 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_20 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p20_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_20) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_20).overflow = false
    rw [c1p20_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_20) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_20).overflow = false
    rw [c1p20_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_20) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_20).overflow = false
    rw [c1p20_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_20) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_20).overflow = false
    rw [c1p20_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_20) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_20).overflow = false
    rw [c1p20_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_20) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_20).overflow = false
    rw [c1p20_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_20) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_20).overflow = false
    rw [c1p20_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_20) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_20).overflow = false
    rw [c1p20_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_20) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_20).overflow = false
    rw [c1p20_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_20) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_20).overflow = false
    rw [c1p20_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_20) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_20).overflow = false
    rw [c1p20_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_20) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_20).overflow = false
    rw [c1p20_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_20) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_20).overflow = false
    rw [c1p20_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 21. -/
def start_1_21 : Level := canon clock1 21

checkpoints c1p21 := sched1 from start_1_21

theorem period_1_21 : Period clock1 21 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_21 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p21_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_21) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_21).overflow = false
    rw [c1p21_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_21) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_21).overflow = false
    rw [c1p21_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_21) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_21).overflow = false
    rw [c1p21_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_21) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_21).overflow = false
    rw [c1p21_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_21) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_21).overflow = false
    rw [c1p21_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_21) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_21).overflow = false
    rw [c1p21_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_21) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_21).overflow = false
    rw [c1p21_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_21) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_21).overflow = false
    rw [c1p21_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_21) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_21).overflow = false
    rw [c1p21_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_21) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_21).overflow = false
    rw [c1p21_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_21) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_21).overflow = false
    rw [c1p21_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_21) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_21).overflow = false
    rw [c1p21_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_21) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_21).overflow = false
    rw [c1p21_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 22. -/
def start_1_22 : Level := canon clock1 22

checkpoints c1p22 := sched1 from start_1_22

theorem period_1_22 : Period clock1 22 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_22 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p22_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_22) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_22).overflow = false
    rw [c1p22_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_22) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_22).overflow = false
    rw [c1p22_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_22) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_22).overflow = false
    rw [c1p22_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_22) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_22).overflow = false
    rw [c1p22_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_22) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_22).overflow = false
    rw [c1p22_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_22) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_22).overflow = false
    rw [c1p22_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_22) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_22).overflow = false
    rw [c1p22_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_22) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_22).overflow = false
    rw [c1p22_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_22) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_22).overflow = false
    rw [c1p22_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_22) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_22).overflow = false
    rw [c1p22_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_22) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_22).overflow = false
    rw [c1p22_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_22) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_22).overflow = false
    rw [c1p22_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_22) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_22).overflow = false
    rw [c1p22_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 23. -/
def start_1_23 : Level := canon clock1 23

checkpoints c1p23 := sched1 from start_1_23

theorem period_1_23 : Period clock1 23 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_23 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p23_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_23) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_23).overflow = false
    rw [c1p23_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_23) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_23).overflow = false
    rw [c1p23_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_23) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_23).overflow = false
    rw [c1p23_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_23) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_23).overflow = false
    rw [c1p23_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_23) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_23).overflow = false
    rw [c1p23_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_23) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_23).overflow = false
    rw [c1p23_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_23) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_23).overflow = false
    rw [c1p23_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_23) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_23).overflow = false
    rw [c1p23_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_23) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_23).overflow = false
    rw [c1p23_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_23) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_23).overflow = false
    rw [c1p23_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_23) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_23).overflow = false
    rw [c1p23_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_23) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_23).overflow = false
    rw [c1p23_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_23) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_23).overflow = false
    rw [c1p23_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 24. -/
def start_1_24 : Level := canon clock1 24

checkpoints c1p24 := sched1 from start_1_24

theorem period_1_24 : Period clock1 24 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_24 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p24_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_24) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_24).overflow = false
    rw [c1p24_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_24) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_24).overflow = false
    rw [c1p24_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_24) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_24).overflow = false
    rw [c1p24_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_24) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_24).overflow = false
    rw [c1p24_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_24) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_24).overflow = false
    rw [c1p24_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_24) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_24).overflow = false
    rw [c1p24_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_24) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_24).overflow = false
    rw [c1p24_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_24) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_24).overflow = false
    rw [c1p24_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_24) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_24).overflow = false
    rw [c1p24_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_24) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_24).overflow = false
    rw [c1p24_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_24) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_24).overflow = false
    rw [c1p24_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_24) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_24).overflow = false
    rw [c1p24_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_24) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_24).overflow = false
    rw [c1p24_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 25. -/
def start_1_25 : Level := canon clock1 25

checkpoints c1p25 := sched1 from start_1_25

theorem period_1_25 : Period clock1 25 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_25 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p25_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_25) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_25).overflow = false
    rw [c1p25_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_25) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_25).overflow = false
    rw [c1p25_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_25) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_25).overflow = false
    rw [c1p25_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_25) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_25).overflow = false
    rw [c1p25_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_25) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_25).overflow = false
    rw [c1p25_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_25) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_25).overflow = false
    rw [c1p25_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_25) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_25).overflow = false
    rw [c1p25_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_25) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_25).overflow = false
    rw [c1p25_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_25) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_25).overflow = false
    rw [c1p25_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_25) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_25).overflow = false
    rw [c1p25_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_25) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_25).overflow = false
    rw [c1p25_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_25) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_25).overflow = false
    rw [c1p25_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_25) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_25).overflow = false
    rw [c1p25_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 26. -/
def start_1_26 : Level := canon clock1 26

checkpoints c1p26 := sched1 from start_1_26

theorem period_1_26 : Period clock1 26 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_26 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p26_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_26) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_26).overflow = false
    rw [c1p26_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_26) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_26).overflow = false
    rw [c1p26_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_26) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_26).overflow = false
    rw [c1p26_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_26) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_26).overflow = false
    rw [c1p26_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_26) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_26).overflow = false
    rw [c1p26_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_26) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_26).overflow = false
    rw [c1p26_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_26) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_26).overflow = false
    rw [c1p26_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_26) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_26).overflow = false
    rw [c1p26_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_26) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_26).overflow = false
    rw [c1p26_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_26) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_26).overflow = false
    rw [c1p26_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_26) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_26).overflow = false
    rw [c1p26_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_26) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_26).overflow = false
    rw [c1p26_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_26) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_26).overflow = false
    rw [c1p26_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 27. -/
def start_1_27 : Level := canon clock1 27

checkpoints c1p27 := sched1 from start_1_27

theorem period_1_27 : Period clock1 27 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_27 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p27_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_27) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_27).overflow = false
    rw [c1p27_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_27) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_27).overflow = false
    rw [c1p27_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_27) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_27).overflow = false
    rw [c1p27_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_27) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_27).overflow = false
    rw [c1p27_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_27) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_27).overflow = false
    rw [c1p27_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_27) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_27).overflow = false
    rw [c1p27_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_27) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_27).overflow = false
    rw [c1p27_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_27) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_27).overflow = false
    rw [c1p27_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_27) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_27).overflow = false
    rw [c1p27_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_27) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_27).overflow = false
    rw [c1p27_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_27) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_27).overflow = false
    rw [c1p27_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_27) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_27).overflow = false
    rw [c1p27_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_27) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_27).overflow = false
    rw [c1p27_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 28. -/
def start_1_28 : Level := canon clock1 28

checkpoints c1p28 := sched1 from start_1_28

theorem period_1_28 : Period clock1 28 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_28 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p28_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_28) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_28).overflow = false
    rw [c1p28_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_28) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_28).overflow = false
    rw [c1p28_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_28) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_28).overflow = false
    rw [c1p28_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_28) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_28).overflow = false
    rw [c1p28_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_28) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_28).overflow = false
    rw [c1p28_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_28) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_28).overflow = false
    rw [c1p28_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_28) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_28).overflow = false
    rw [c1p28_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_28) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_28).overflow = false
    rw [c1p28_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_28) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_28).overflow = false
    rw [c1p28_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_28) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_28).overflow = false
    rw [c1p28_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_28) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_28).overflow = false
    rw [c1p28_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_28) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_28).overflow = false
    rw [c1p28_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_28) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_28).overflow = false
    rw [c1p28_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 29. -/
def start_1_29 : Level := canon clock1 29

checkpoints c1p29 := sched1 from start_1_29

theorem period_1_29 : Period clock1 29 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_29 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p29_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_29) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_29).overflow = false
    rw [c1p29_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_29) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_29).overflow = false
    rw [c1p29_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_29) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_29).overflow = false
    rw [c1p29_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_29) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_29).overflow = false
    rw [c1p29_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_29) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_29).overflow = false
    rw [c1p29_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_29) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_29).overflow = false
    rw [c1p29_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_29) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_29).overflow = false
    rw [c1p29_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_29) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_29).overflow = false
    rw [c1p29_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_29) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_29).overflow = false
    rw [c1p29_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_29) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_29).overflow = false
    rw [c1p29_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_29) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_29).overflow = false
    rw [c1p29_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_29) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_29).overflow = false
    rw [c1p29_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_29) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_29).overflow = false
    rw [c1p29_run_13]
    circuit_decide

theorem periods_1_0 (j : ℕ) (h1 : 0 ≤ j) (h2 : j < 30) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_0, period_1_1, period_1_2, period_1_3, period_1_4, period_1_5, period_1_6, period_1_7,
    period_1_8, period_1_9, period_1_10, period_1_11, period_1_12, period_1_13, period_1_14,
    period_1_15, period_1_16, period_1_17, period_1_18, period_1_19, period_1_20, period_1_21,
    period_1_22, period_1_23, period_1_24, period_1_25, period_1_26, period_1_27, period_1_28,
    period_1_29]

assert_standard_axioms periods_1_0

end Redstone.Exhaustive.HopperClock
