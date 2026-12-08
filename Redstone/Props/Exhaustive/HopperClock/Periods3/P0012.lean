import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `12 ≤ j < 24` (`periods_3_12`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 12. -/
def start_3_12 : Level := canon clock3 12

checkpoints c3p12 := sched3 from start_3_12

theorem period_3_12 : Period clock3 12 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_12 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p12_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_12).overflow = false
    rw [c3p12_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_12).overflow = false
    rw [c3p12_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_12).overflow = false
    rw [c3p12_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_12).overflow = false
    rw [c3p12_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_12).overflow = false
    rw [c3p12_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_12).overflow = false
    rw [c3p12_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_12).overflow = false
    rw [c3p12_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_12).overflow = false
    rw [c3p12_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_12).overflow = false
    rw [c3p12_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_12).overflow = false
    rw [c3p12_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_12).overflow = false
    rw [c3p12_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_12).overflow = false
    rw [c3p12_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_12).overflow = false
    rw [c3p12_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_12).overflow = false
    rw [c3p12_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_12).overflow = false
    rw [c3p12_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_12).overflow = false
    rw [c3p12_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_12).overflow = false
    rw [c3p12_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_12).overflow = false
    rw [c3p12_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_12).overflow = false
    rw [c3p12_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_12).overflow = false
    rw [c3p12_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_12).overflow = false
    rw [c3p12_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_12).overflow = false
    rw [c3p12_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_12).overflow = false
    rw [c3p12_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_12).overflow = false
    rw [c3p12_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_12).overflow = false
    rw [c3p12_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_12).overflow = false
    rw [c3p12_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_12).overflow = false
    rw [c3p12_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_12).overflow = false
    rw [c3p12_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_12).overflow = false
    rw [c3p12_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_12).overflow = false
    rw [c3p12_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_12).overflow = false
    rw [c3p12_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_12).overflow = false
    rw [c3p12_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_12).overflow = false
    rw [c3p12_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_12).overflow = false
    rw [c3p12_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_12) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_12).overflow = false
    rw [c3p12_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 13. -/
def start_3_13 : Level := canon clock3 13

checkpoints c3p13 := sched3 from start_3_13

theorem period_3_13 : Period clock3 13 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_13 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p13_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_13).overflow = false
    rw [c3p13_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_13).overflow = false
    rw [c3p13_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_13).overflow = false
    rw [c3p13_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_13).overflow = false
    rw [c3p13_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_13).overflow = false
    rw [c3p13_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_13).overflow = false
    rw [c3p13_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_13).overflow = false
    rw [c3p13_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_13).overflow = false
    rw [c3p13_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_13).overflow = false
    rw [c3p13_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_13).overflow = false
    rw [c3p13_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_13).overflow = false
    rw [c3p13_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_13).overflow = false
    rw [c3p13_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_13).overflow = false
    rw [c3p13_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_13).overflow = false
    rw [c3p13_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_13).overflow = false
    rw [c3p13_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_13).overflow = false
    rw [c3p13_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_13).overflow = false
    rw [c3p13_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_13).overflow = false
    rw [c3p13_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_13).overflow = false
    rw [c3p13_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_13).overflow = false
    rw [c3p13_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_13).overflow = false
    rw [c3p13_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_13).overflow = false
    rw [c3p13_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_13).overflow = false
    rw [c3p13_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_13).overflow = false
    rw [c3p13_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_13).overflow = false
    rw [c3p13_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_13).overflow = false
    rw [c3p13_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_13).overflow = false
    rw [c3p13_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_13).overflow = false
    rw [c3p13_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_13).overflow = false
    rw [c3p13_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_13).overflow = false
    rw [c3p13_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_13).overflow = false
    rw [c3p13_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_13).overflow = false
    rw [c3p13_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_13).overflow = false
    rw [c3p13_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_13).overflow = false
    rw [c3p13_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_13) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_13).overflow = false
    rw [c3p13_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 14. -/
def start_3_14 : Level := canon clock3 14

checkpoints c3p14 := sched3 from start_3_14

theorem period_3_14 : Period clock3 14 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_14 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p14_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_14).overflow = false
    rw [c3p14_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_14).overflow = false
    rw [c3p14_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_14).overflow = false
    rw [c3p14_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_14).overflow = false
    rw [c3p14_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_14).overflow = false
    rw [c3p14_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_14).overflow = false
    rw [c3p14_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_14).overflow = false
    rw [c3p14_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_14).overflow = false
    rw [c3p14_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_14).overflow = false
    rw [c3p14_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_14).overflow = false
    rw [c3p14_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_14).overflow = false
    rw [c3p14_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_14).overflow = false
    rw [c3p14_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_14).overflow = false
    rw [c3p14_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_14).overflow = false
    rw [c3p14_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_14).overflow = false
    rw [c3p14_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_14).overflow = false
    rw [c3p14_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_14).overflow = false
    rw [c3p14_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_14).overflow = false
    rw [c3p14_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_14).overflow = false
    rw [c3p14_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_14).overflow = false
    rw [c3p14_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_14).overflow = false
    rw [c3p14_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_14).overflow = false
    rw [c3p14_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_14).overflow = false
    rw [c3p14_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_14).overflow = false
    rw [c3p14_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_14).overflow = false
    rw [c3p14_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_14).overflow = false
    rw [c3p14_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_14).overflow = false
    rw [c3p14_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_14).overflow = false
    rw [c3p14_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_14).overflow = false
    rw [c3p14_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_14).overflow = false
    rw [c3p14_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_14).overflow = false
    rw [c3p14_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_14).overflow = false
    rw [c3p14_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_14).overflow = false
    rw [c3p14_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_14).overflow = false
    rw [c3p14_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_14) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_14).overflow = false
    rw [c3p14_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 15. -/
def start_3_15 : Level := canon clock3 15

checkpoints c3p15 := sched3 from start_3_15

theorem period_3_15 : Period clock3 15 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_15 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p15_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_15).overflow = false
    rw [c3p15_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_15).overflow = false
    rw [c3p15_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_15).overflow = false
    rw [c3p15_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_15).overflow = false
    rw [c3p15_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_15).overflow = false
    rw [c3p15_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_15).overflow = false
    rw [c3p15_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_15).overflow = false
    rw [c3p15_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_15).overflow = false
    rw [c3p15_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_15).overflow = false
    rw [c3p15_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_15).overflow = false
    rw [c3p15_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_15).overflow = false
    rw [c3p15_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_15).overflow = false
    rw [c3p15_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_15).overflow = false
    rw [c3p15_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_15).overflow = false
    rw [c3p15_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_15).overflow = false
    rw [c3p15_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_15).overflow = false
    rw [c3p15_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_15).overflow = false
    rw [c3p15_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_15).overflow = false
    rw [c3p15_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_15).overflow = false
    rw [c3p15_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_15).overflow = false
    rw [c3p15_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_15).overflow = false
    rw [c3p15_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_15).overflow = false
    rw [c3p15_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_15).overflow = false
    rw [c3p15_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_15).overflow = false
    rw [c3p15_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_15).overflow = false
    rw [c3p15_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_15).overflow = false
    rw [c3p15_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_15).overflow = false
    rw [c3p15_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_15).overflow = false
    rw [c3p15_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_15).overflow = false
    rw [c3p15_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_15).overflow = false
    rw [c3p15_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_15).overflow = false
    rw [c3p15_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_15).overflow = false
    rw [c3p15_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_15).overflow = false
    rw [c3p15_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_15).overflow = false
    rw [c3p15_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_15) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_15).overflow = false
    rw [c3p15_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 16. -/
def start_3_16 : Level := canon clock3 16

checkpoints c3p16 := sched3 from start_3_16

theorem period_3_16 : Period clock3 16 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_16 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p16_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_16).overflow = false
    rw [c3p16_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_16).overflow = false
    rw [c3p16_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_16).overflow = false
    rw [c3p16_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_16).overflow = false
    rw [c3p16_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_16).overflow = false
    rw [c3p16_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_16).overflow = false
    rw [c3p16_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_16).overflow = false
    rw [c3p16_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_16).overflow = false
    rw [c3p16_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_16).overflow = false
    rw [c3p16_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_16).overflow = false
    rw [c3p16_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_16).overflow = false
    rw [c3p16_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_16).overflow = false
    rw [c3p16_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_16).overflow = false
    rw [c3p16_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_16).overflow = false
    rw [c3p16_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_16).overflow = false
    rw [c3p16_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_16).overflow = false
    rw [c3p16_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_16).overflow = false
    rw [c3p16_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_16).overflow = false
    rw [c3p16_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_16).overflow = false
    rw [c3p16_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_16).overflow = false
    rw [c3p16_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_16).overflow = false
    rw [c3p16_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_16).overflow = false
    rw [c3p16_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_16).overflow = false
    rw [c3p16_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_16).overflow = false
    rw [c3p16_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_16).overflow = false
    rw [c3p16_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_16).overflow = false
    rw [c3p16_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_16).overflow = false
    rw [c3p16_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_16).overflow = false
    rw [c3p16_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_16).overflow = false
    rw [c3p16_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_16).overflow = false
    rw [c3p16_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_16).overflow = false
    rw [c3p16_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_16).overflow = false
    rw [c3p16_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_16).overflow = false
    rw [c3p16_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_16).overflow = false
    rw [c3p16_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_16) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_16).overflow = false
    rw [c3p16_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 17. -/
def start_3_17 : Level := canon clock3 17

checkpoints c3p17 := sched3 from start_3_17

theorem period_3_17 : Period clock3 17 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_17 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p17_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_17).overflow = false
    rw [c3p17_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_17).overflow = false
    rw [c3p17_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_17).overflow = false
    rw [c3p17_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_17).overflow = false
    rw [c3p17_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_17).overflow = false
    rw [c3p17_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_17).overflow = false
    rw [c3p17_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_17).overflow = false
    rw [c3p17_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_17).overflow = false
    rw [c3p17_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_17).overflow = false
    rw [c3p17_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_17).overflow = false
    rw [c3p17_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_17).overflow = false
    rw [c3p17_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_17).overflow = false
    rw [c3p17_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_17).overflow = false
    rw [c3p17_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_17).overflow = false
    rw [c3p17_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_17).overflow = false
    rw [c3p17_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_17).overflow = false
    rw [c3p17_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_17).overflow = false
    rw [c3p17_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_17).overflow = false
    rw [c3p17_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_17).overflow = false
    rw [c3p17_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_17).overflow = false
    rw [c3p17_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_17).overflow = false
    rw [c3p17_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_17).overflow = false
    rw [c3p17_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_17).overflow = false
    rw [c3p17_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_17).overflow = false
    rw [c3p17_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_17).overflow = false
    rw [c3p17_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_17).overflow = false
    rw [c3p17_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_17).overflow = false
    rw [c3p17_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_17).overflow = false
    rw [c3p17_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_17).overflow = false
    rw [c3p17_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_17).overflow = false
    rw [c3p17_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_17).overflow = false
    rw [c3p17_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_17).overflow = false
    rw [c3p17_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_17).overflow = false
    rw [c3p17_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_17).overflow = false
    rw [c3p17_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_17) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_17).overflow = false
    rw [c3p17_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 18. -/
def start_3_18 : Level := canon clock3 18

checkpoints c3p18 := sched3 from start_3_18

theorem period_3_18 : Period clock3 18 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_18 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p18_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_18).overflow = false
    rw [c3p18_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_18).overflow = false
    rw [c3p18_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_18).overflow = false
    rw [c3p18_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_18).overflow = false
    rw [c3p18_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_18).overflow = false
    rw [c3p18_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_18).overflow = false
    rw [c3p18_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_18).overflow = false
    rw [c3p18_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_18).overflow = false
    rw [c3p18_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_18).overflow = false
    rw [c3p18_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_18).overflow = false
    rw [c3p18_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_18).overflow = false
    rw [c3p18_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_18).overflow = false
    rw [c3p18_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_18).overflow = false
    rw [c3p18_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_18).overflow = false
    rw [c3p18_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_18).overflow = false
    rw [c3p18_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_18).overflow = false
    rw [c3p18_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_18).overflow = false
    rw [c3p18_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_18).overflow = false
    rw [c3p18_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_18).overflow = false
    rw [c3p18_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_18).overflow = false
    rw [c3p18_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_18).overflow = false
    rw [c3p18_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_18).overflow = false
    rw [c3p18_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_18).overflow = false
    rw [c3p18_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_18).overflow = false
    rw [c3p18_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_18).overflow = false
    rw [c3p18_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_18).overflow = false
    rw [c3p18_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_18).overflow = false
    rw [c3p18_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_18).overflow = false
    rw [c3p18_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_18).overflow = false
    rw [c3p18_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_18).overflow = false
    rw [c3p18_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_18).overflow = false
    rw [c3p18_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_18).overflow = false
    rw [c3p18_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_18).overflow = false
    rw [c3p18_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_18).overflow = false
    rw [c3p18_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_18) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_18).overflow = false
    rw [c3p18_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 19. -/
def start_3_19 : Level := canon clock3 19

checkpoints c3p19 := sched3 from start_3_19

theorem period_3_19 : Period clock3 19 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_19 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p19_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_19).overflow = false
    rw [c3p19_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_19).overflow = false
    rw [c3p19_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_19).overflow = false
    rw [c3p19_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_19).overflow = false
    rw [c3p19_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_19).overflow = false
    rw [c3p19_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_19).overflow = false
    rw [c3p19_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_19).overflow = false
    rw [c3p19_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_19).overflow = false
    rw [c3p19_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_19).overflow = false
    rw [c3p19_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_19).overflow = false
    rw [c3p19_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_19).overflow = false
    rw [c3p19_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_19).overflow = false
    rw [c3p19_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_19).overflow = false
    rw [c3p19_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_19).overflow = false
    rw [c3p19_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_19).overflow = false
    rw [c3p19_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_19).overflow = false
    rw [c3p19_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_19).overflow = false
    rw [c3p19_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_19).overflow = false
    rw [c3p19_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_19).overflow = false
    rw [c3p19_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_19).overflow = false
    rw [c3p19_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_19).overflow = false
    rw [c3p19_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_19).overflow = false
    rw [c3p19_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_19).overflow = false
    rw [c3p19_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_19).overflow = false
    rw [c3p19_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_19).overflow = false
    rw [c3p19_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_19).overflow = false
    rw [c3p19_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_19).overflow = false
    rw [c3p19_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_19).overflow = false
    rw [c3p19_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_19).overflow = false
    rw [c3p19_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_19).overflow = false
    rw [c3p19_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_19).overflow = false
    rw [c3p19_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_19).overflow = false
    rw [c3p19_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_19).overflow = false
    rw [c3p19_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_19).overflow = false
    rw [c3p19_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_19) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_19).overflow = false
    rw [c3p19_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 20. -/
def start_3_20 : Level := canon clock3 20

checkpoints c3p20 := sched3 from start_3_20

theorem period_3_20 : Period clock3 20 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_20 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p20_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_20).overflow = false
    rw [c3p20_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_20).overflow = false
    rw [c3p20_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_20).overflow = false
    rw [c3p20_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_20).overflow = false
    rw [c3p20_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_20).overflow = false
    rw [c3p20_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_20).overflow = false
    rw [c3p20_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_20).overflow = false
    rw [c3p20_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_20).overflow = false
    rw [c3p20_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_20).overflow = false
    rw [c3p20_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_20).overflow = false
    rw [c3p20_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_20).overflow = false
    rw [c3p20_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_20).overflow = false
    rw [c3p20_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_20).overflow = false
    rw [c3p20_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_20).overflow = false
    rw [c3p20_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_20).overflow = false
    rw [c3p20_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_20).overflow = false
    rw [c3p20_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_20).overflow = false
    rw [c3p20_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_20).overflow = false
    rw [c3p20_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_20).overflow = false
    rw [c3p20_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_20).overflow = false
    rw [c3p20_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_20).overflow = false
    rw [c3p20_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_20).overflow = false
    rw [c3p20_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_20).overflow = false
    rw [c3p20_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_20).overflow = false
    rw [c3p20_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_20).overflow = false
    rw [c3p20_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_20).overflow = false
    rw [c3p20_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_20).overflow = false
    rw [c3p20_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_20).overflow = false
    rw [c3p20_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_20).overflow = false
    rw [c3p20_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_20).overflow = false
    rw [c3p20_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_20).overflow = false
    rw [c3p20_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_20).overflow = false
    rw [c3p20_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_20).overflow = false
    rw [c3p20_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_20).overflow = false
    rw [c3p20_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_20) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_20).overflow = false
    rw [c3p20_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 21. -/
def start_3_21 : Level := canon clock3 21

checkpoints c3p21 := sched3 from start_3_21

theorem period_3_21 : Period clock3 21 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_21 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p21_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_21).overflow = false
    rw [c3p21_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_21).overflow = false
    rw [c3p21_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_21).overflow = false
    rw [c3p21_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_21).overflow = false
    rw [c3p21_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_21).overflow = false
    rw [c3p21_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_21).overflow = false
    rw [c3p21_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_21).overflow = false
    rw [c3p21_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_21).overflow = false
    rw [c3p21_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_21).overflow = false
    rw [c3p21_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_21).overflow = false
    rw [c3p21_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_21).overflow = false
    rw [c3p21_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_21).overflow = false
    rw [c3p21_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_21).overflow = false
    rw [c3p21_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_21).overflow = false
    rw [c3p21_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_21).overflow = false
    rw [c3p21_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_21).overflow = false
    rw [c3p21_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_21).overflow = false
    rw [c3p21_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_21).overflow = false
    rw [c3p21_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_21).overflow = false
    rw [c3p21_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_21).overflow = false
    rw [c3p21_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_21).overflow = false
    rw [c3p21_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_21).overflow = false
    rw [c3p21_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_21).overflow = false
    rw [c3p21_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_21).overflow = false
    rw [c3p21_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_21).overflow = false
    rw [c3p21_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_21).overflow = false
    rw [c3p21_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_21).overflow = false
    rw [c3p21_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_21).overflow = false
    rw [c3p21_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_21).overflow = false
    rw [c3p21_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_21).overflow = false
    rw [c3p21_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_21).overflow = false
    rw [c3p21_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_21).overflow = false
    rw [c3p21_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_21).overflow = false
    rw [c3p21_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_21).overflow = false
    rw [c3p21_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_21) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_21).overflow = false
    rw [c3p21_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 22. -/
def start_3_22 : Level := canon clock3 22

checkpoints c3p22 := sched3 from start_3_22

theorem period_3_22 : Period clock3 22 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_22 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p22_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_22).overflow = false
    rw [c3p22_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_22).overflow = false
    rw [c3p22_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_22).overflow = false
    rw [c3p22_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_22).overflow = false
    rw [c3p22_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_22).overflow = false
    rw [c3p22_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_22).overflow = false
    rw [c3p22_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_22).overflow = false
    rw [c3p22_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_22).overflow = false
    rw [c3p22_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_22).overflow = false
    rw [c3p22_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_22).overflow = false
    rw [c3p22_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_22).overflow = false
    rw [c3p22_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_22).overflow = false
    rw [c3p22_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_22).overflow = false
    rw [c3p22_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_22).overflow = false
    rw [c3p22_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_22).overflow = false
    rw [c3p22_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_22).overflow = false
    rw [c3p22_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_22).overflow = false
    rw [c3p22_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_22).overflow = false
    rw [c3p22_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_22).overflow = false
    rw [c3p22_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_22).overflow = false
    rw [c3p22_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_22).overflow = false
    rw [c3p22_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_22).overflow = false
    rw [c3p22_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_22).overflow = false
    rw [c3p22_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_22).overflow = false
    rw [c3p22_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_22).overflow = false
    rw [c3p22_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_22).overflow = false
    rw [c3p22_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_22).overflow = false
    rw [c3p22_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_22).overflow = false
    rw [c3p22_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_22).overflow = false
    rw [c3p22_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_22).overflow = false
    rw [c3p22_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_22).overflow = false
    rw [c3p22_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_22).overflow = false
    rw [c3p22_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_22).overflow = false
    rw [c3p22_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_22).overflow = false
    rw [c3p22_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_22) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_22).overflow = false
    rw [c3p22_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 23. -/
def start_3_23 : Level := canon clock3 23

checkpoints c3p23 := sched3 from start_3_23

theorem period_3_23 : Period clock3 23 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_23 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p23_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_23).overflow = false
    rw [c3p23_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_23).overflow = false
    rw [c3p23_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_23).overflow = false
    rw [c3p23_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_23).overflow = false
    rw [c3p23_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_23).overflow = false
    rw [c3p23_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_23).overflow = false
    rw [c3p23_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_23).overflow = false
    rw [c3p23_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_23).overflow = false
    rw [c3p23_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_23).overflow = false
    rw [c3p23_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_23).overflow = false
    rw [c3p23_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_23).overflow = false
    rw [c3p23_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_23).overflow = false
    rw [c3p23_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_23).overflow = false
    rw [c3p23_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_23).overflow = false
    rw [c3p23_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_23).overflow = false
    rw [c3p23_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_23).overflow = false
    rw [c3p23_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_23).overflow = false
    rw [c3p23_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_23).overflow = false
    rw [c3p23_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_23).overflow = false
    rw [c3p23_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_23).overflow = false
    rw [c3p23_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_23).overflow = false
    rw [c3p23_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_23).overflow = false
    rw [c3p23_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_23).overflow = false
    rw [c3p23_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_23).overflow = false
    rw [c3p23_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_23).overflow = false
    rw [c3p23_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_23).overflow = false
    rw [c3p23_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_23).overflow = false
    rw [c3p23_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_23).overflow = false
    rw [c3p23_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_23).overflow = false
    rw [c3p23_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_23).overflow = false
    rw [c3p23_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_23).overflow = false
    rw [c3p23_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_23).overflow = false
    rw [c3p23_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_23).overflow = false
    rw [c3p23_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_23).overflow = false
    rw [c3p23_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_23) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_23).overflow = false
    rw [c3p23_run_35]
    circuit_decide

theorem periods_3_12 (j : ℕ) (h1 : 12 ≤ j) (h2 : j < 24) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_12, period_3_13, period_3_14, period_3_15, period_3_16, period_3_17, period_3_18,
    period_3_19, period_3_20, period_3_21, period_3_22, period_3_23]

assert_standard_axioms periods_3_12

end Redstone.Exhaustive.HopperClock
