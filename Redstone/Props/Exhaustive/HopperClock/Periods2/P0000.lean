import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `0 ≤ j < 20` (`periods_2_0`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 0. -/
def start_2_0 : Level := canon clock2 0

checkpoints c2p0 := sched2 from start_2_0

theorem period_2_0 : Period clock2 0 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_0 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p0_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_0) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_0).overflow = false
    rw [c2p0_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_0) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_0).overflow = false
    rw [c2p0_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_0) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_0).overflow = false
    rw [c2p0_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_0) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_0).overflow = false
    rw [c2p0_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_0) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_0).overflow = false
    rw [c2p0_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_0) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_0).overflow = false
    rw [c2p0_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_0) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_0).overflow = false
    rw [c2p0_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_0) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_0).overflow = false
    rw [c2p0_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_0) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_0).overflow = false
    rw [c2p0_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_0) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_0).overflow = false
    rw [c2p0_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_0) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_0).overflow = false
    rw [c2p0_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_0) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_0).overflow = false
    rw [c2p0_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_0) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_0).overflow = false
    rw [c2p0_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_0) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_0).overflow = false
    rw [c2p0_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_0) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_0).overflow = false
    rw [c2p0_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_0) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_0).overflow = false
    rw [c2p0_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_0) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_0).overflow = false
    rw [c2p0_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_0) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_0).overflow = false
    rw [c2p0_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_0) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_0).overflow = false
    rw [c2p0_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 1. -/
def start_2_1 : Level := canon clock2 1

checkpoints c2p1 := sched2 from start_2_1

theorem period_2_1 : Period clock2 1 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_1 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p1_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_1) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_1).overflow = false
    rw [c2p1_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_1) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_1).overflow = false
    rw [c2p1_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_1) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_1).overflow = false
    rw [c2p1_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_1) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_1).overflow = false
    rw [c2p1_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_1) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_1).overflow = false
    rw [c2p1_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_1) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_1).overflow = false
    rw [c2p1_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_1) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_1).overflow = false
    rw [c2p1_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_1) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_1).overflow = false
    rw [c2p1_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_1) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_1).overflow = false
    rw [c2p1_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_1) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_1).overflow = false
    rw [c2p1_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_1) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_1).overflow = false
    rw [c2p1_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_1) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_1).overflow = false
    rw [c2p1_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_1) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_1).overflow = false
    rw [c2p1_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_1) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_1).overflow = false
    rw [c2p1_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_1) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_1).overflow = false
    rw [c2p1_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_1) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_1).overflow = false
    rw [c2p1_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_1) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_1).overflow = false
    rw [c2p1_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_1) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_1).overflow = false
    rw [c2p1_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_1) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_1).overflow = false
    rw [c2p1_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 2. -/
def start_2_2 : Level := canon clock2 2

checkpoints c2p2 := sched2 from start_2_2

theorem period_2_2 : Period clock2 2 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_2 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p2_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_2) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_2).overflow = false
    rw [c2p2_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_2) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_2).overflow = false
    rw [c2p2_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_2) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_2).overflow = false
    rw [c2p2_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_2) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_2).overflow = false
    rw [c2p2_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_2) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_2).overflow = false
    rw [c2p2_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_2) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_2).overflow = false
    rw [c2p2_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_2) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_2).overflow = false
    rw [c2p2_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_2) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_2).overflow = false
    rw [c2p2_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_2) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_2).overflow = false
    rw [c2p2_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_2) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_2).overflow = false
    rw [c2p2_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_2) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_2).overflow = false
    rw [c2p2_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_2) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_2).overflow = false
    rw [c2p2_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_2) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_2).overflow = false
    rw [c2p2_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_2) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_2).overflow = false
    rw [c2p2_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_2) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_2).overflow = false
    rw [c2p2_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_2) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_2).overflow = false
    rw [c2p2_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_2) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_2).overflow = false
    rw [c2p2_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_2) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_2).overflow = false
    rw [c2p2_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_2) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_2).overflow = false
    rw [c2p2_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 3. -/
def start_2_3 : Level := canon clock2 3

checkpoints c2p3 := sched2 from start_2_3

theorem period_2_3 : Period clock2 3 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_3 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p3_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_3) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_3).overflow = false
    rw [c2p3_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_3) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_3).overflow = false
    rw [c2p3_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_3) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_3).overflow = false
    rw [c2p3_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_3) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_3).overflow = false
    rw [c2p3_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_3) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_3).overflow = false
    rw [c2p3_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_3) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_3).overflow = false
    rw [c2p3_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_3) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_3).overflow = false
    rw [c2p3_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_3) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_3).overflow = false
    rw [c2p3_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_3) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_3).overflow = false
    rw [c2p3_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_3) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_3).overflow = false
    rw [c2p3_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_3) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_3).overflow = false
    rw [c2p3_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_3) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_3).overflow = false
    rw [c2p3_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_3) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_3).overflow = false
    rw [c2p3_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_3) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_3).overflow = false
    rw [c2p3_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_3) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_3).overflow = false
    rw [c2p3_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_3) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_3).overflow = false
    rw [c2p3_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_3) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_3).overflow = false
    rw [c2p3_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_3) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_3).overflow = false
    rw [c2p3_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_3) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_3).overflow = false
    rw [c2p3_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 4. -/
def start_2_4 : Level := canon clock2 4

checkpoints c2p4 := sched2 from start_2_4

theorem period_2_4 : Period clock2 4 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_4 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p4_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_4) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_4).overflow = false
    rw [c2p4_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_4) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_4).overflow = false
    rw [c2p4_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_4) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_4).overflow = false
    rw [c2p4_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_4) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_4).overflow = false
    rw [c2p4_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_4) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_4).overflow = false
    rw [c2p4_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_4) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_4).overflow = false
    rw [c2p4_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_4) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_4).overflow = false
    rw [c2p4_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_4) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_4).overflow = false
    rw [c2p4_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_4) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_4).overflow = false
    rw [c2p4_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_4) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_4).overflow = false
    rw [c2p4_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_4) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_4).overflow = false
    rw [c2p4_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_4) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_4).overflow = false
    rw [c2p4_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_4) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_4).overflow = false
    rw [c2p4_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_4) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_4).overflow = false
    rw [c2p4_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_4) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_4).overflow = false
    rw [c2p4_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_4) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_4).overflow = false
    rw [c2p4_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_4) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_4).overflow = false
    rw [c2p4_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_4) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_4).overflow = false
    rw [c2p4_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_4) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_4).overflow = false
    rw [c2p4_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 5. -/
def start_2_5 : Level := canon clock2 5

checkpoints c2p5 := sched2 from start_2_5

theorem period_2_5 : Period clock2 5 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_5 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p5_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_5) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_5).overflow = false
    rw [c2p5_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_5) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_5).overflow = false
    rw [c2p5_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_5) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_5).overflow = false
    rw [c2p5_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_5) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_5).overflow = false
    rw [c2p5_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_5) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_5).overflow = false
    rw [c2p5_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_5) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_5).overflow = false
    rw [c2p5_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_5) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_5).overflow = false
    rw [c2p5_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_5) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_5).overflow = false
    rw [c2p5_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_5) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_5).overflow = false
    rw [c2p5_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_5) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_5).overflow = false
    rw [c2p5_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_5) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_5).overflow = false
    rw [c2p5_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_5) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_5).overflow = false
    rw [c2p5_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_5) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_5).overflow = false
    rw [c2p5_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_5) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_5).overflow = false
    rw [c2p5_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_5) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_5).overflow = false
    rw [c2p5_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_5) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_5).overflow = false
    rw [c2p5_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_5) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_5).overflow = false
    rw [c2p5_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_5) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_5).overflow = false
    rw [c2p5_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_5) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_5).overflow = false
    rw [c2p5_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 6. -/
def start_2_6 : Level := canon clock2 6

checkpoints c2p6 := sched2 from start_2_6

theorem period_2_6 : Period clock2 6 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_6 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p6_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_6) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_6).overflow = false
    rw [c2p6_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_6) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_6).overflow = false
    rw [c2p6_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_6) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_6).overflow = false
    rw [c2p6_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_6) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_6).overflow = false
    rw [c2p6_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_6) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_6).overflow = false
    rw [c2p6_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_6) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_6).overflow = false
    rw [c2p6_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_6) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_6).overflow = false
    rw [c2p6_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_6) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_6).overflow = false
    rw [c2p6_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_6) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_6).overflow = false
    rw [c2p6_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_6) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_6).overflow = false
    rw [c2p6_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_6) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_6).overflow = false
    rw [c2p6_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_6) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_6).overflow = false
    rw [c2p6_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_6) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_6).overflow = false
    rw [c2p6_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_6) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_6).overflow = false
    rw [c2p6_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_6) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_6).overflow = false
    rw [c2p6_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_6) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_6).overflow = false
    rw [c2p6_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_6) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_6).overflow = false
    rw [c2p6_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_6) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_6).overflow = false
    rw [c2p6_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_6) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_6).overflow = false
    rw [c2p6_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 7. -/
def start_2_7 : Level := canon clock2 7

checkpoints c2p7 := sched2 from start_2_7

theorem period_2_7 : Period clock2 7 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_7 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p7_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_7) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_7).overflow = false
    rw [c2p7_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_7) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_7).overflow = false
    rw [c2p7_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_7) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_7).overflow = false
    rw [c2p7_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_7) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_7).overflow = false
    rw [c2p7_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_7) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_7).overflow = false
    rw [c2p7_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_7) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_7).overflow = false
    rw [c2p7_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_7) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_7).overflow = false
    rw [c2p7_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_7) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_7).overflow = false
    rw [c2p7_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_7) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_7).overflow = false
    rw [c2p7_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_7) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_7).overflow = false
    rw [c2p7_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_7) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_7).overflow = false
    rw [c2p7_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_7) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_7).overflow = false
    rw [c2p7_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_7) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_7).overflow = false
    rw [c2p7_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_7) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_7).overflow = false
    rw [c2p7_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_7) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_7).overflow = false
    rw [c2p7_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_7) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_7).overflow = false
    rw [c2p7_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_7) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_7).overflow = false
    rw [c2p7_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_7) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_7).overflow = false
    rw [c2p7_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_7) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_7).overflow = false
    rw [c2p7_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 8. -/
def start_2_8 : Level := canon clock2 8

checkpoints c2p8 := sched2 from start_2_8

theorem period_2_8 : Period clock2 8 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_8 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p8_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_8) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_8).overflow = false
    rw [c2p8_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_8) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_8).overflow = false
    rw [c2p8_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_8) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_8).overflow = false
    rw [c2p8_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_8) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_8).overflow = false
    rw [c2p8_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_8) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_8).overflow = false
    rw [c2p8_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_8) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_8).overflow = false
    rw [c2p8_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_8) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_8).overflow = false
    rw [c2p8_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_8) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_8).overflow = false
    rw [c2p8_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_8) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_8).overflow = false
    rw [c2p8_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_8) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_8).overflow = false
    rw [c2p8_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_8) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_8).overflow = false
    rw [c2p8_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_8) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_8).overflow = false
    rw [c2p8_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_8) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_8).overflow = false
    rw [c2p8_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_8) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_8).overflow = false
    rw [c2p8_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_8) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_8).overflow = false
    rw [c2p8_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_8) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_8).overflow = false
    rw [c2p8_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_8) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_8).overflow = false
    rw [c2p8_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_8) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_8).overflow = false
    rw [c2p8_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_8) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_8).overflow = false
    rw [c2p8_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 9. -/
def start_2_9 : Level := canon clock2 9

checkpoints c2p9 := sched2 from start_2_9

theorem period_2_9 : Period clock2 9 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_9 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p9_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_9) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_9).overflow = false
    rw [c2p9_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_9) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_9).overflow = false
    rw [c2p9_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_9) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_9).overflow = false
    rw [c2p9_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_9) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_9).overflow = false
    rw [c2p9_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_9) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_9).overflow = false
    rw [c2p9_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_9) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_9).overflow = false
    rw [c2p9_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_9) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_9).overflow = false
    rw [c2p9_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_9) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_9).overflow = false
    rw [c2p9_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_9) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_9).overflow = false
    rw [c2p9_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_9) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_9).overflow = false
    rw [c2p9_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_9) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_9).overflow = false
    rw [c2p9_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_9) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_9).overflow = false
    rw [c2p9_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_9) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_9).overflow = false
    rw [c2p9_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_9) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_9).overflow = false
    rw [c2p9_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_9) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_9).overflow = false
    rw [c2p9_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_9) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_9).overflow = false
    rw [c2p9_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_9) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_9).overflow = false
    rw [c2p9_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_9) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_9).overflow = false
    rw [c2p9_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_9) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_9).overflow = false
    rw [c2p9_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 10. -/
def start_2_10 : Level := canon clock2 10

checkpoints c2p10 := sched2 from start_2_10

theorem period_2_10 : Period clock2 10 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_10 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p10_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_10) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_10).overflow = false
    rw [c2p10_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_10) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_10).overflow = false
    rw [c2p10_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_10) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_10).overflow = false
    rw [c2p10_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_10) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_10).overflow = false
    rw [c2p10_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_10) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_10).overflow = false
    rw [c2p10_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_10) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_10).overflow = false
    rw [c2p10_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_10) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_10).overflow = false
    rw [c2p10_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_10) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_10).overflow = false
    rw [c2p10_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_10) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_10).overflow = false
    rw [c2p10_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_10) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_10).overflow = false
    rw [c2p10_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_10) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_10).overflow = false
    rw [c2p10_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_10) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_10).overflow = false
    rw [c2p10_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_10) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_10).overflow = false
    rw [c2p10_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_10) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_10).overflow = false
    rw [c2p10_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_10) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_10).overflow = false
    rw [c2p10_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_10) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_10).overflow = false
    rw [c2p10_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_10) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_10).overflow = false
    rw [c2p10_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_10) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_10).overflow = false
    rw [c2p10_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_10) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_10).overflow = false
    rw [c2p10_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 11. -/
def start_2_11 : Level := canon clock2 11

checkpoints c2p11 := sched2 from start_2_11

theorem period_2_11 : Period clock2 11 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_11 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p11_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_11) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_11).overflow = false
    rw [c2p11_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_11) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_11).overflow = false
    rw [c2p11_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_11) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_11).overflow = false
    rw [c2p11_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_11) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_11).overflow = false
    rw [c2p11_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_11) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_11).overflow = false
    rw [c2p11_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_11) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_11).overflow = false
    rw [c2p11_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_11) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_11).overflow = false
    rw [c2p11_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_11) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_11).overflow = false
    rw [c2p11_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_11) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_11).overflow = false
    rw [c2p11_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_11) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_11).overflow = false
    rw [c2p11_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_11) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_11).overflow = false
    rw [c2p11_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_11) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_11).overflow = false
    rw [c2p11_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_11) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_11).overflow = false
    rw [c2p11_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_11) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_11).overflow = false
    rw [c2p11_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_11) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_11).overflow = false
    rw [c2p11_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_11) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_11).overflow = false
    rw [c2p11_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_11) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_11).overflow = false
    rw [c2p11_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_11) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_11).overflow = false
    rw [c2p11_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_11) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_11).overflow = false
    rw [c2p11_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 12. -/
def start_2_12 : Level := canon clock2 12

checkpoints c2p12 := sched2 from start_2_12

theorem period_2_12 : Period clock2 12 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_12 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p12_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_12) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_12).overflow = false
    rw [c2p12_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_12) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_12).overflow = false
    rw [c2p12_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_12) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_12).overflow = false
    rw [c2p12_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_12) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_12).overflow = false
    rw [c2p12_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_12) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_12).overflow = false
    rw [c2p12_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_12) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_12).overflow = false
    rw [c2p12_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_12) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_12).overflow = false
    rw [c2p12_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_12) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_12).overflow = false
    rw [c2p12_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_12) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_12).overflow = false
    rw [c2p12_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_12) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_12).overflow = false
    rw [c2p12_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_12) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_12).overflow = false
    rw [c2p12_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_12) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_12).overflow = false
    rw [c2p12_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_12) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_12).overflow = false
    rw [c2p12_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_12) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_12).overflow = false
    rw [c2p12_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_12) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_12).overflow = false
    rw [c2p12_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_12) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_12).overflow = false
    rw [c2p12_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_12) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_12).overflow = false
    rw [c2p12_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_12) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_12).overflow = false
    rw [c2p12_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_12) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_12).overflow = false
    rw [c2p12_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 13. -/
def start_2_13 : Level := canon clock2 13

checkpoints c2p13 := sched2 from start_2_13

theorem period_2_13 : Period clock2 13 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_13 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p13_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_13) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_13).overflow = false
    rw [c2p13_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_13) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_13).overflow = false
    rw [c2p13_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_13) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_13).overflow = false
    rw [c2p13_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_13) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_13).overflow = false
    rw [c2p13_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_13) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_13).overflow = false
    rw [c2p13_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_13) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_13).overflow = false
    rw [c2p13_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_13) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_13).overflow = false
    rw [c2p13_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_13) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_13).overflow = false
    rw [c2p13_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_13) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_13).overflow = false
    rw [c2p13_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_13) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_13).overflow = false
    rw [c2p13_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_13) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_13).overflow = false
    rw [c2p13_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_13) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_13).overflow = false
    rw [c2p13_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_13) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_13).overflow = false
    rw [c2p13_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_13) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_13).overflow = false
    rw [c2p13_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_13) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_13).overflow = false
    rw [c2p13_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_13) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_13).overflow = false
    rw [c2p13_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_13) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_13).overflow = false
    rw [c2p13_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_13) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_13).overflow = false
    rw [c2p13_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_13) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_13).overflow = false
    rw [c2p13_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 14. -/
def start_2_14 : Level := canon clock2 14

checkpoints c2p14 := sched2 from start_2_14

theorem period_2_14 : Period clock2 14 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_14 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p14_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_14) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_14).overflow = false
    rw [c2p14_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_14) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_14).overflow = false
    rw [c2p14_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_14) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_14).overflow = false
    rw [c2p14_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_14) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_14).overflow = false
    rw [c2p14_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_14) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_14).overflow = false
    rw [c2p14_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_14) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_14).overflow = false
    rw [c2p14_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_14) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_14).overflow = false
    rw [c2p14_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_14) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_14).overflow = false
    rw [c2p14_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_14) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_14).overflow = false
    rw [c2p14_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_14) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_14).overflow = false
    rw [c2p14_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_14) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_14).overflow = false
    rw [c2p14_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_14) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_14).overflow = false
    rw [c2p14_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_14) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_14).overflow = false
    rw [c2p14_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_14) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_14).overflow = false
    rw [c2p14_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_14) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_14).overflow = false
    rw [c2p14_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_14) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_14).overflow = false
    rw [c2p14_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_14) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_14).overflow = false
    rw [c2p14_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_14) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_14).overflow = false
    rw [c2p14_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_14) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_14).overflow = false
    rw [c2p14_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 15. -/
def start_2_15 : Level := canon clock2 15

checkpoints c2p15 := sched2 from start_2_15

theorem period_2_15 : Period clock2 15 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_15 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p15_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_15) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_15).overflow = false
    rw [c2p15_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_15) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_15).overflow = false
    rw [c2p15_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_15) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_15).overflow = false
    rw [c2p15_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_15) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_15).overflow = false
    rw [c2p15_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_15) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_15).overflow = false
    rw [c2p15_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_15) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_15).overflow = false
    rw [c2p15_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_15) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_15).overflow = false
    rw [c2p15_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_15) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_15).overflow = false
    rw [c2p15_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_15) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_15).overflow = false
    rw [c2p15_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_15) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_15).overflow = false
    rw [c2p15_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_15) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_15).overflow = false
    rw [c2p15_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_15) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_15).overflow = false
    rw [c2p15_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_15) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_15).overflow = false
    rw [c2p15_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_15) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_15).overflow = false
    rw [c2p15_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_15) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_15).overflow = false
    rw [c2p15_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_15) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_15).overflow = false
    rw [c2p15_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_15) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_15).overflow = false
    rw [c2p15_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_15) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_15).overflow = false
    rw [c2p15_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_15) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_15).overflow = false
    rw [c2p15_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 16. -/
def start_2_16 : Level := canon clock2 16

checkpoints c2p16 := sched2 from start_2_16

theorem period_2_16 : Period clock2 16 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_16 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p16_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_16) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_16).overflow = false
    rw [c2p16_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_16) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_16).overflow = false
    rw [c2p16_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_16) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_16).overflow = false
    rw [c2p16_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_16) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_16).overflow = false
    rw [c2p16_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_16) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_16).overflow = false
    rw [c2p16_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_16) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_16).overflow = false
    rw [c2p16_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_16) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_16).overflow = false
    rw [c2p16_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_16) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_16).overflow = false
    rw [c2p16_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_16) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_16).overflow = false
    rw [c2p16_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_16) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_16).overflow = false
    rw [c2p16_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_16) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_16).overflow = false
    rw [c2p16_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_16) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_16).overflow = false
    rw [c2p16_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_16) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_16).overflow = false
    rw [c2p16_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_16) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_16).overflow = false
    rw [c2p16_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_16) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_16).overflow = false
    rw [c2p16_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_16) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_16).overflow = false
    rw [c2p16_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_16) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_16).overflow = false
    rw [c2p16_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_16) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_16).overflow = false
    rw [c2p16_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_16) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_16).overflow = false
    rw [c2p16_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 17. -/
def start_2_17 : Level := canon clock2 17

checkpoints c2p17 := sched2 from start_2_17

theorem period_2_17 : Period clock2 17 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_17 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p17_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_17) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_17).overflow = false
    rw [c2p17_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_17) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_17).overflow = false
    rw [c2p17_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_17) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_17).overflow = false
    rw [c2p17_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_17) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_17).overflow = false
    rw [c2p17_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_17) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_17).overflow = false
    rw [c2p17_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_17) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_17).overflow = false
    rw [c2p17_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_17) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_17).overflow = false
    rw [c2p17_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_17) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_17).overflow = false
    rw [c2p17_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_17) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_17).overflow = false
    rw [c2p17_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_17) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_17).overflow = false
    rw [c2p17_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_17) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_17).overflow = false
    rw [c2p17_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_17) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_17).overflow = false
    rw [c2p17_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_17) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_17).overflow = false
    rw [c2p17_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_17) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_17).overflow = false
    rw [c2p17_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_17) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_17).overflow = false
    rw [c2p17_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_17) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_17).overflow = false
    rw [c2p17_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_17) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_17).overflow = false
    rw [c2p17_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_17) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_17).overflow = false
    rw [c2p17_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_17) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_17).overflow = false
    rw [c2p17_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 18. -/
def start_2_18 : Level := canon clock2 18

checkpoints c2p18 := sched2 from start_2_18

theorem period_2_18 : Period clock2 18 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_18 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p18_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_18) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_18).overflow = false
    rw [c2p18_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_18) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_18).overflow = false
    rw [c2p18_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_18) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_18).overflow = false
    rw [c2p18_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_18) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_18).overflow = false
    rw [c2p18_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_18) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_18).overflow = false
    rw [c2p18_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_18) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_18).overflow = false
    rw [c2p18_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_18) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_18).overflow = false
    rw [c2p18_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_18) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_18).overflow = false
    rw [c2p18_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_18) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_18).overflow = false
    rw [c2p18_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_18) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_18).overflow = false
    rw [c2p18_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_18) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_18).overflow = false
    rw [c2p18_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_18) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_18).overflow = false
    rw [c2p18_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_18) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_18).overflow = false
    rw [c2p18_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_18) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_18).overflow = false
    rw [c2p18_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_18) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_18).overflow = false
    rw [c2p18_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_18) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_18).overflow = false
    rw [c2p18_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_18) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_18).overflow = false
    rw [c2p18_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_18) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_18).overflow = false
    rw [c2p18_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_18) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_18).overflow = false
    rw [c2p18_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 19. -/
def start_2_19 : Level := canon clock2 19

checkpoints c2p19 := sched2 from start_2_19

theorem period_2_19 : Period clock2 19 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_19 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p19_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_19) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_19).overflow = false
    rw [c2p19_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_19) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_19).overflow = false
    rw [c2p19_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_19) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_19).overflow = false
    rw [c2p19_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_19) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_19).overflow = false
    rw [c2p19_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_19) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_19).overflow = false
    rw [c2p19_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_19) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_19).overflow = false
    rw [c2p19_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_19) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_19).overflow = false
    rw [c2p19_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_19) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_19).overflow = false
    rw [c2p19_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_19) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_19).overflow = false
    rw [c2p19_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_19) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_19).overflow = false
    rw [c2p19_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_19) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_19).overflow = false
    rw [c2p19_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_19) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_19).overflow = false
    rw [c2p19_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_19) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_19).overflow = false
    rw [c2p19_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_19) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_19).overflow = false
    rw [c2p19_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_19) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_19).overflow = false
    rw [c2p19_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_19) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_19).overflow = false
    rw [c2p19_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_19) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_19).overflow = false
    rw [c2p19_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_19) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_19).overflow = false
    rw [c2p19_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_19) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_19).overflow = false
    rw [c2p19_run_19]
    circuit_decide

theorem periods_2_0 (j : ℕ) (h1 : 0 ≤ j) (h2 : j < 20) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_0, period_2_1, period_2_2, period_2_3, period_2_4, period_2_5, period_2_6, period_2_7,
    period_2_8, period_2_9, period_2_10, period_2_11, period_2_12, period_2_13, period_2_14,
    period_2_15, period_2_16, period_2_17, period_2_18, period_2_19]

assert_standard_axioms periods_2_0

end Redstone.Exhaustive.HopperClock
