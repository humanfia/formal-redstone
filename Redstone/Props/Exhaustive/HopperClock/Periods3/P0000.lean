import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `0 ≤ j < 12` (`periods_3_0`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 0. -/
def start_3_0 : Level := canon clock3 0

checkpoints c3p0 := sched3 from start_3_0

theorem period_3_0 : Period clock3 0 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_0 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p0_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_0).overflow = false
    rw [c3p0_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_0).overflow = false
    rw [c3p0_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_0).overflow = false
    rw [c3p0_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_0).overflow = false
    rw [c3p0_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_0).overflow = false
    rw [c3p0_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_0).overflow = false
    rw [c3p0_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_0).overflow = false
    rw [c3p0_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_0).overflow = false
    rw [c3p0_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_0).overflow = false
    rw [c3p0_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_0).overflow = false
    rw [c3p0_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_0).overflow = false
    rw [c3p0_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_0).overflow = false
    rw [c3p0_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_0).overflow = false
    rw [c3p0_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_0).overflow = false
    rw [c3p0_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_0).overflow = false
    rw [c3p0_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_0).overflow = false
    rw [c3p0_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_0).overflow = false
    rw [c3p0_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_0).overflow = false
    rw [c3p0_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_0).overflow = false
    rw [c3p0_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_0).overflow = false
    rw [c3p0_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_0).overflow = false
    rw [c3p0_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_0).overflow = false
    rw [c3p0_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_0).overflow = false
    rw [c3p0_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_0).overflow = false
    rw [c3p0_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_0).overflow = false
    rw [c3p0_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_0).overflow = false
    rw [c3p0_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_0).overflow = false
    rw [c3p0_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_0).overflow = false
    rw [c3p0_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_0).overflow = false
    rw [c3p0_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_0).overflow = false
    rw [c3p0_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_0).overflow = false
    rw [c3p0_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_0).overflow = false
    rw [c3p0_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_0).overflow = false
    rw [c3p0_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_0).overflow = false
    rw [c3p0_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_0) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_0).overflow = false
    rw [c3p0_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 1. -/
def start_3_1 : Level := canon clock3 1

checkpoints c3p1 := sched3 from start_3_1

theorem period_3_1 : Period clock3 1 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_1 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p1_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_1).overflow = false
    rw [c3p1_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_1).overflow = false
    rw [c3p1_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_1).overflow = false
    rw [c3p1_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_1).overflow = false
    rw [c3p1_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_1).overflow = false
    rw [c3p1_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_1).overflow = false
    rw [c3p1_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_1).overflow = false
    rw [c3p1_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_1).overflow = false
    rw [c3p1_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_1).overflow = false
    rw [c3p1_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_1).overflow = false
    rw [c3p1_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_1).overflow = false
    rw [c3p1_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_1).overflow = false
    rw [c3p1_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_1).overflow = false
    rw [c3p1_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_1).overflow = false
    rw [c3p1_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_1).overflow = false
    rw [c3p1_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_1).overflow = false
    rw [c3p1_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_1).overflow = false
    rw [c3p1_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_1).overflow = false
    rw [c3p1_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_1).overflow = false
    rw [c3p1_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_1).overflow = false
    rw [c3p1_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_1).overflow = false
    rw [c3p1_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_1).overflow = false
    rw [c3p1_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_1).overflow = false
    rw [c3p1_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_1).overflow = false
    rw [c3p1_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_1).overflow = false
    rw [c3p1_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_1).overflow = false
    rw [c3p1_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_1).overflow = false
    rw [c3p1_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_1).overflow = false
    rw [c3p1_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_1).overflow = false
    rw [c3p1_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_1).overflow = false
    rw [c3p1_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_1).overflow = false
    rw [c3p1_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_1).overflow = false
    rw [c3p1_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_1).overflow = false
    rw [c3p1_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_1).overflow = false
    rw [c3p1_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_1) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_1).overflow = false
    rw [c3p1_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 2. -/
def start_3_2 : Level := canon clock3 2

checkpoints c3p2 := sched3 from start_3_2

theorem period_3_2 : Period clock3 2 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_2 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p2_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_2).overflow = false
    rw [c3p2_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_2).overflow = false
    rw [c3p2_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_2).overflow = false
    rw [c3p2_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_2).overflow = false
    rw [c3p2_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_2).overflow = false
    rw [c3p2_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_2).overflow = false
    rw [c3p2_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_2).overflow = false
    rw [c3p2_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_2).overflow = false
    rw [c3p2_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_2).overflow = false
    rw [c3p2_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_2).overflow = false
    rw [c3p2_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_2).overflow = false
    rw [c3p2_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_2).overflow = false
    rw [c3p2_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_2).overflow = false
    rw [c3p2_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_2).overflow = false
    rw [c3p2_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_2).overflow = false
    rw [c3p2_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_2).overflow = false
    rw [c3p2_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_2).overflow = false
    rw [c3p2_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_2).overflow = false
    rw [c3p2_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_2).overflow = false
    rw [c3p2_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_2).overflow = false
    rw [c3p2_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_2).overflow = false
    rw [c3p2_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_2).overflow = false
    rw [c3p2_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_2).overflow = false
    rw [c3p2_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_2).overflow = false
    rw [c3p2_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_2).overflow = false
    rw [c3p2_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_2).overflow = false
    rw [c3p2_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_2).overflow = false
    rw [c3p2_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_2).overflow = false
    rw [c3p2_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_2).overflow = false
    rw [c3p2_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_2).overflow = false
    rw [c3p2_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_2).overflow = false
    rw [c3p2_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_2).overflow = false
    rw [c3p2_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_2).overflow = false
    rw [c3p2_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_2).overflow = false
    rw [c3p2_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_2) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_2).overflow = false
    rw [c3p2_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 3. -/
def start_3_3 : Level := canon clock3 3

checkpoints c3p3 := sched3 from start_3_3

theorem period_3_3 : Period clock3 3 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_3 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p3_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_3).overflow = false
    rw [c3p3_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_3).overflow = false
    rw [c3p3_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_3).overflow = false
    rw [c3p3_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_3).overflow = false
    rw [c3p3_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_3).overflow = false
    rw [c3p3_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_3).overflow = false
    rw [c3p3_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_3).overflow = false
    rw [c3p3_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_3).overflow = false
    rw [c3p3_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_3).overflow = false
    rw [c3p3_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_3).overflow = false
    rw [c3p3_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_3).overflow = false
    rw [c3p3_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_3).overflow = false
    rw [c3p3_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_3).overflow = false
    rw [c3p3_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_3).overflow = false
    rw [c3p3_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_3).overflow = false
    rw [c3p3_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_3).overflow = false
    rw [c3p3_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_3).overflow = false
    rw [c3p3_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_3).overflow = false
    rw [c3p3_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_3).overflow = false
    rw [c3p3_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_3).overflow = false
    rw [c3p3_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_3).overflow = false
    rw [c3p3_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_3).overflow = false
    rw [c3p3_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_3).overflow = false
    rw [c3p3_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_3).overflow = false
    rw [c3p3_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_3).overflow = false
    rw [c3p3_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_3).overflow = false
    rw [c3p3_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_3).overflow = false
    rw [c3p3_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_3).overflow = false
    rw [c3p3_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_3).overflow = false
    rw [c3p3_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_3).overflow = false
    rw [c3p3_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_3).overflow = false
    rw [c3p3_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_3).overflow = false
    rw [c3p3_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_3).overflow = false
    rw [c3p3_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_3).overflow = false
    rw [c3p3_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_3) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_3).overflow = false
    rw [c3p3_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 4. -/
def start_3_4 : Level := canon clock3 4

checkpoints c3p4 := sched3 from start_3_4

theorem period_3_4 : Period clock3 4 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_4 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p4_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_4).overflow = false
    rw [c3p4_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_4).overflow = false
    rw [c3p4_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_4).overflow = false
    rw [c3p4_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_4).overflow = false
    rw [c3p4_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_4).overflow = false
    rw [c3p4_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_4).overflow = false
    rw [c3p4_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_4).overflow = false
    rw [c3p4_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_4).overflow = false
    rw [c3p4_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_4).overflow = false
    rw [c3p4_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_4).overflow = false
    rw [c3p4_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_4).overflow = false
    rw [c3p4_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_4).overflow = false
    rw [c3p4_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_4).overflow = false
    rw [c3p4_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_4).overflow = false
    rw [c3p4_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_4).overflow = false
    rw [c3p4_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_4).overflow = false
    rw [c3p4_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_4).overflow = false
    rw [c3p4_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_4).overflow = false
    rw [c3p4_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_4).overflow = false
    rw [c3p4_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_4).overflow = false
    rw [c3p4_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_4).overflow = false
    rw [c3p4_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_4).overflow = false
    rw [c3p4_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_4).overflow = false
    rw [c3p4_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_4).overflow = false
    rw [c3p4_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_4).overflow = false
    rw [c3p4_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_4).overflow = false
    rw [c3p4_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_4).overflow = false
    rw [c3p4_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_4).overflow = false
    rw [c3p4_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_4).overflow = false
    rw [c3p4_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_4).overflow = false
    rw [c3p4_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_4).overflow = false
    rw [c3p4_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_4).overflow = false
    rw [c3p4_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_4).overflow = false
    rw [c3p4_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_4).overflow = false
    rw [c3p4_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_4) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_4).overflow = false
    rw [c3p4_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 5. -/
def start_3_5 : Level := canon clock3 5

checkpoints c3p5 := sched3 from start_3_5

theorem period_3_5 : Period clock3 5 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_5 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p5_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_5).overflow = false
    rw [c3p5_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_5).overflow = false
    rw [c3p5_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_5).overflow = false
    rw [c3p5_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_5).overflow = false
    rw [c3p5_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_5).overflow = false
    rw [c3p5_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_5).overflow = false
    rw [c3p5_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_5).overflow = false
    rw [c3p5_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_5).overflow = false
    rw [c3p5_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_5).overflow = false
    rw [c3p5_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_5).overflow = false
    rw [c3p5_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_5).overflow = false
    rw [c3p5_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_5).overflow = false
    rw [c3p5_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_5).overflow = false
    rw [c3p5_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_5).overflow = false
    rw [c3p5_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_5).overflow = false
    rw [c3p5_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_5).overflow = false
    rw [c3p5_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_5).overflow = false
    rw [c3p5_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_5).overflow = false
    rw [c3p5_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_5).overflow = false
    rw [c3p5_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_5).overflow = false
    rw [c3p5_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_5).overflow = false
    rw [c3p5_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_5).overflow = false
    rw [c3p5_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_5).overflow = false
    rw [c3p5_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_5).overflow = false
    rw [c3p5_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_5).overflow = false
    rw [c3p5_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_5).overflow = false
    rw [c3p5_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_5).overflow = false
    rw [c3p5_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_5).overflow = false
    rw [c3p5_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_5).overflow = false
    rw [c3p5_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_5).overflow = false
    rw [c3p5_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_5).overflow = false
    rw [c3p5_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_5).overflow = false
    rw [c3p5_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_5).overflow = false
    rw [c3p5_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_5).overflow = false
    rw [c3p5_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_5) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_5).overflow = false
    rw [c3p5_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 6. -/
def start_3_6 : Level := canon clock3 6

checkpoints c3p6 := sched3 from start_3_6

theorem period_3_6 : Period clock3 6 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_6 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p6_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_6).overflow = false
    rw [c3p6_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_6).overflow = false
    rw [c3p6_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_6).overflow = false
    rw [c3p6_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_6).overflow = false
    rw [c3p6_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_6).overflow = false
    rw [c3p6_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_6).overflow = false
    rw [c3p6_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_6).overflow = false
    rw [c3p6_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_6).overflow = false
    rw [c3p6_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_6).overflow = false
    rw [c3p6_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_6).overflow = false
    rw [c3p6_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_6).overflow = false
    rw [c3p6_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_6).overflow = false
    rw [c3p6_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_6).overflow = false
    rw [c3p6_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_6).overflow = false
    rw [c3p6_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_6).overflow = false
    rw [c3p6_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_6).overflow = false
    rw [c3p6_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_6).overflow = false
    rw [c3p6_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_6).overflow = false
    rw [c3p6_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_6).overflow = false
    rw [c3p6_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_6).overflow = false
    rw [c3p6_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_6).overflow = false
    rw [c3p6_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_6).overflow = false
    rw [c3p6_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_6).overflow = false
    rw [c3p6_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_6).overflow = false
    rw [c3p6_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_6).overflow = false
    rw [c3p6_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_6).overflow = false
    rw [c3p6_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_6).overflow = false
    rw [c3p6_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_6).overflow = false
    rw [c3p6_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_6).overflow = false
    rw [c3p6_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_6).overflow = false
    rw [c3p6_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_6).overflow = false
    rw [c3p6_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_6).overflow = false
    rw [c3p6_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_6).overflow = false
    rw [c3p6_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_6).overflow = false
    rw [c3p6_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_6) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_6).overflow = false
    rw [c3p6_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 7. -/
def start_3_7 : Level := canon clock3 7

checkpoints c3p7 := sched3 from start_3_7

theorem period_3_7 : Period clock3 7 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_7 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p7_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_7).overflow = false
    rw [c3p7_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_7).overflow = false
    rw [c3p7_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_7).overflow = false
    rw [c3p7_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_7).overflow = false
    rw [c3p7_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_7).overflow = false
    rw [c3p7_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_7).overflow = false
    rw [c3p7_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_7).overflow = false
    rw [c3p7_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_7).overflow = false
    rw [c3p7_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_7).overflow = false
    rw [c3p7_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_7).overflow = false
    rw [c3p7_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_7).overflow = false
    rw [c3p7_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_7).overflow = false
    rw [c3p7_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_7).overflow = false
    rw [c3p7_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_7).overflow = false
    rw [c3p7_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_7).overflow = false
    rw [c3p7_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_7).overflow = false
    rw [c3p7_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_7).overflow = false
    rw [c3p7_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_7).overflow = false
    rw [c3p7_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_7).overflow = false
    rw [c3p7_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_7).overflow = false
    rw [c3p7_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_7).overflow = false
    rw [c3p7_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_7).overflow = false
    rw [c3p7_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_7).overflow = false
    rw [c3p7_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_7).overflow = false
    rw [c3p7_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_7).overflow = false
    rw [c3p7_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_7).overflow = false
    rw [c3p7_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_7).overflow = false
    rw [c3p7_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_7).overflow = false
    rw [c3p7_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_7).overflow = false
    rw [c3p7_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_7).overflow = false
    rw [c3p7_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_7).overflow = false
    rw [c3p7_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_7).overflow = false
    rw [c3p7_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_7).overflow = false
    rw [c3p7_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_7).overflow = false
    rw [c3p7_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_7) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_7).overflow = false
    rw [c3p7_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 8. -/
def start_3_8 : Level := canon clock3 8

checkpoints c3p8 := sched3 from start_3_8

theorem period_3_8 : Period clock3 8 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_8 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p8_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_8).overflow = false
    rw [c3p8_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_8).overflow = false
    rw [c3p8_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_8).overflow = false
    rw [c3p8_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_8).overflow = false
    rw [c3p8_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_8).overflow = false
    rw [c3p8_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_8).overflow = false
    rw [c3p8_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_8).overflow = false
    rw [c3p8_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_8).overflow = false
    rw [c3p8_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_8).overflow = false
    rw [c3p8_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_8).overflow = false
    rw [c3p8_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_8).overflow = false
    rw [c3p8_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_8).overflow = false
    rw [c3p8_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_8).overflow = false
    rw [c3p8_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_8).overflow = false
    rw [c3p8_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_8).overflow = false
    rw [c3p8_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_8).overflow = false
    rw [c3p8_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_8).overflow = false
    rw [c3p8_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_8).overflow = false
    rw [c3p8_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_8).overflow = false
    rw [c3p8_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_8).overflow = false
    rw [c3p8_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_8).overflow = false
    rw [c3p8_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_8).overflow = false
    rw [c3p8_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_8).overflow = false
    rw [c3p8_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_8).overflow = false
    rw [c3p8_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_8).overflow = false
    rw [c3p8_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_8).overflow = false
    rw [c3p8_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_8).overflow = false
    rw [c3p8_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_8).overflow = false
    rw [c3p8_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_8).overflow = false
    rw [c3p8_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_8).overflow = false
    rw [c3p8_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_8).overflow = false
    rw [c3p8_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_8).overflow = false
    rw [c3p8_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_8).overflow = false
    rw [c3p8_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_8).overflow = false
    rw [c3p8_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_8) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_8).overflow = false
    rw [c3p8_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 9. -/
def start_3_9 : Level := canon clock3 9

checkpoints c3p9 := sched3 from start_3_9

theorem period_3_9 : Period clock3 9 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_9 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p9_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_9).overflow = false
    rw [c3p9_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_9).overflow = false
    rw [c3p9_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_9).overflow = false
    rw [c3p9_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_9).overflow = false
    rw [c3p9_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_9).overflow = false
    rw [c3p9_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_9).overflow = false
    rw [c3p9_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_9).overflow = false
    rw [c3p9_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_9).overflow = false
    rw [c3p9_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_9).overflow = false
    rw [c3p9_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_9).overflow = false
    rw [c3p9_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_9).overflow = false
    rw [c3p9_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_9).overflow = false
    rw [c3p9_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_9).overflow = false
    rw [c3p9_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_9).overflow = false
    rw [c3p9_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_9).overflow = false
    rw [c3p9_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_9).overflow = false
    rw [c3p9_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_9).overflow = false
    rw [c3p9_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_9).overflow = false
    rw [c3p9_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_9).overflow = false
    rw [c3p9_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_9).overflow = false
    rw [c3p9_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_9).overflow = false
    rw [c3p9_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_9).overflow = false
    rw [c3p9_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_9).overflow = false
    rw [c3p9_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_9).overflow = false
    rw [c3p9_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_9).overflow = false
    rw [c3p9_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_9).overflow = false
    rw [c3p9_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_9).overflow = false
    rw [c3p9_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_9).overflow = false
    rw [c3p9_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_9).overflow = false
    rw [c3p9_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_9).overflow = false
    rw [c3p9_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_9).overflow = false
    rw [c3p9_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_9).overflow = false
    rw [c3p9_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_9).overflow = false
    rw [c3p9_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_9).overflow = false
    rw [c3p9_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_9) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_9).overflow = false
    rw [c3p9_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 10. -/
def start_3_10 : Level := canon clock3 10

checkpoints c3p10 := sched3 from start_3_10

theorem period_3_10 : Period clock3 10 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_10 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p10_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_10).overflow = false
    rw [c3p10_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_10).overflow = false
    rw [c3p10_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_10).overflow = false
    rw [c3p10_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_10).overflow = false
    rw [c3p10_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_10).overflow = false
    rw [c3p10_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_10).overflow = false
    rw [c3p10_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_10).overflow = false
    rw [c3p10_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_10).overflow = false
    rw [c3p10_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_10).overflow = false
    rw [c3p10_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_10).overflow = false
    rw [c3p10_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_10).overflow = false
    rw [c3p10_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_10).overflow = false
    rw [c3p10_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_10).overflow = false
    rw [c3p10_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_10).overflow = false
    rw [c3p10_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_10).overflow = false
    rw [c3p10_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_10).overflow = false
    rw [c3p10_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_10).overflow = false
    rw [c3p10_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_10).overflow = false
    rw [c3p10_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_10).overflow = false
    rw [c3p10_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_10).overflow = false
    rw [c3p10_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_10).overflow = false
    rw [c3p10_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_10).overflow = false
    rw [c3p10_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_10).overflow = false
    rw [c3p10_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_10).overflow = false
    rw [c3p10_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_10).overflow = false
    rw [c3p10_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_10).overflow = false
    rw [c3p10_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_10).overflow = false
    rw [c3p10_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_10).overflow = false
    rw [c3p10_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_10).overflow = false
    rw [c3p10_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_10).overflow = false
    rw [c3p10_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_10).overflow = false
    rw [c3p10_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_10).overflow = false
    rw [c3p10_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_10).overflow = false
    rw [c3p10_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_10).overflow = false
    rw [c3p10_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_10) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_10).overflow = false
    rw [c3p10_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 11. -/
def start_3_11 : Level := canon clock3 11

checkpoints c3p11 := sched3 from start_3_11

theorem period_3_11 : Period clock3 11 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_11 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p11_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_11).overflow = false
    rw [c3p11_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_11).overflow = false
    rw [c3p11_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_11).overflow = false
    rw [c3p11_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_11).overflow = false
    rw [c3p11_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_11).overflow = false
    rw [c3p11_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_11).overflow = false
    rw [c3p11_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_11).overflow = false
    rw [c3p11_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_11).overflow = false
    rw [c3p11_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_11).overflow = false
    rw [c3p11_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_11).overflow = false
    rw [c3p11_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_11).overflow = false
    rw [c3p11_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_11).overflow = false
    rw [c3p11_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_11).overflow = false
    rw [c3p11_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_11).overflow = false
    rw [c3p11_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_11).overflow = false
    rw [c3p11_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_11).overflow = false
    rw [c3p11_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_11).overflow = false
    rw [c3p11_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_11).overflow = false
    rw [c3p11_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_11).overflow = false
    rw [c3p11_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_11).overflow = false
    rw [c3p11_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_11).overflow = false
    rw [c3p11_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_11).overflow = false
    rw [c3p11_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_11).overflow = false
    rw [c3p11_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_11).overflow = false
    rw [c3p11_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_11).overflow = false
    rw [c3p11_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_11).overflow = false
    rw [c3p11_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_11).overflow = false
    rw [c3p11_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_11).overflow = false
    rw [c3p11_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_11).overflow = false
    rw [c3p11_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_11).overflow = false
    rw [c3p11_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_11).overflow = false
    rw [c3p11_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_11).overflow = false
    rw [c3p11_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_11).overflow = false
    rw [c3p11_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_11).overflow = false
    rw [c3p11_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_11) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_11).overflow = false
    rw [c3p11_run_35]
    circuit_decide

theorem periods_3_0 (j : ℕ) (h1 : 0 ≤ j) (h2 : j < 12) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_0, period_3_1, period_3_2, period_3_3, period_3_4, period_3_5, period_3_6, period_3_7,
    period_3_8, period_3_9, period_3_10, period_3_11]

assert_standard_axioms periods_3_0

end Redstone.Exhaustive.HopperClock
