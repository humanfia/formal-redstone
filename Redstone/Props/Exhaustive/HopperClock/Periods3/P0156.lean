import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `156 ≤ j < 168` (`periods_3_156`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 156. -/
def start_3_156 : Level := canon clock3 156

checkpoints c3p156 := sched3 from start_3_156

theorem period_3_156 : Period clock3 156 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_156 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p156_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_156).overflow = false
    rw [c3p156_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_156).overflow = false
    rw [c3p156_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_156).overflow = false
    rw [c3p156_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_156).overflow = false
    rw [c3p156_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_156).overflow = false
    rw [c3p156_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_156).overflow = false
    rw [c3p156_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_156).overflow = false
    rw [c3p156_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_156).overflow = false
    rw [c3p156_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_156).overflow = false
    rw [c3p156_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_156).overflow = false
    rw [c3p156_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_156).overflow = false
    rw [c3p156_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_156).overflow = false
    rw [c3p156_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_156).overflow = false
    rw [c3p156_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_156).overflow = false
    rw [c3p156_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_156).overflow = false
    rw [c3p156_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_156).overflow = false
    rw [c3p156_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_156).overflow = false
    rw [c3p156_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_156).overflow = false
    rw [c3p156_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_156).overflow = false
    rw [c3p156_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_156).overflow = false
    rw [c3p156_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_156).overflow = false
    rw [c3p156_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_156).overflow = false
    rw [c3p156_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_156).overflow = false
    rw [c3p156_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_156).overflow = false
    rw [c3p156_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_156).overflow = false
    rw [c3p156_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_156).overflow = false
    rw [c3p156_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_156).overflow = false
    rw [c3p156_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_156).overflow = false
    rw [c3p156_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_156).overflow = false
    rw [c3p156_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_156).overflow = false
    rw [c3p156_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_156).overflow = false
    rw [c3p156_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_156).overflow = false
    rw [c3p156_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_156).overflow = false
    rw [c3p156_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_156).overflow = false
    rw [c3p156_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_156) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_156).overflow = false
    rw [c3p156_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 157. -/
def start_3_157 : Level := canon clock3 157

checkpoints c3p157 := sched3 from start_3_157

theorem period_3_157 : Period clock3 157 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_157 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p157_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_157).overflow = false
    rw [c3p157_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_157).overflow = false
    rw [c3p157_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_157).overflow = false
    rw [c3p157_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_157).overflow = false
    rw [c3p157_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_157).overflow = false
    rw [c3p157_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_157).overflow = false
    rw [c3p157_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_157).overflow = false
    rw [c3p157_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_157).overflow = false
    rw [c3p157_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_157).overflow = false
    rw [c3p157_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_157).overflow = false
    rw [c3p157_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_157).overflow = false
    rw [c3p157_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_157).overflow = false
    rw [c3p157_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_157).overflow = false
    rw [c3p157_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_157).overflow = false
    rw [c3p157_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_157).overflow = false
    rw [c3p157_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_157).overflow = false
    rw [c3p157_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_157).overflow = false
    rw [c3p157_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_157).overflow = false
    rw [c3p157_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_157).overflow = false
    rw [c3p157_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_157).overflow = false
    rw [c3p157_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_157).overflow = false
    rw [c3p157_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_157).overflow = false
    rw [c3p157_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_157).overflow = false
    rw [c3p157_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_157).overflow = false
    rw [c3p157_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_157).overflow = false
    rw [c3p157_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_157).overflow = false
    rw [c3p157_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_157).overflow = false
    rw [c3p157_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_157).overflow = false
    rw [c3p157_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_157).overflow = false
    rw [c3p157_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_157).overflow = false
    rw [c3p157_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_157).overflow = false
    rw [c3p157_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_157).overflow = false
    rw [c3p157_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_157).overflow = false
    rw [c3p157_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_157).overflow = false
    rw [c3p157_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_157) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_157).overflow = false
    rw [c3p157_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 158. -/
def start_3_158 : Level := canon clock3 158

checkpoints c3p158 := sched3 from start_3_158

theorem period_3_158 : Period clock3 158 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_158 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p158_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_158).overflow = false
    rw [c3p158_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_158).overflow = false
    rw [c3p158_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_158).overflow = false
    rw [c3p158_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_158).overflow = false
    rw [c3p158_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_158).overflow = false
    rw [c3p158_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_158).overflow = false
    rw [c3p158_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_158).overflow = false
    rw [c3p158_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_158).overflow = false
    rw [c3p158_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_158).overflow = false
    rw [c3p158_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_158).overflow = false
    rw [c3p158_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_158).overflow = false
    rw [c3p158_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_158).overflow = false
    rw [c3p158_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_158).overflow = false
    rw [c3p158_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_158).overflow = false
    rw [c3p158_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_158).overflow = false
    rw [c3p158_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_158).overflow = false
    rw [c3p158_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_158).overflow = false
    rw [c3p158_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_158).overflow = false
    rw [c3p158_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_158).overflow = false
    rw [c3p158_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_158).overflow = false
    rw [c3p158_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_158).overflow = false
    rw [c3p158_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_158).overflow = false
    rw [c3p158_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_158).overflow = false
    rw [c3p158_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_158).overflow = false
    rw [c3p158_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_158).overflow = false
    rw [c3p158_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_158).overflow = false
    rw [c3p158_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_158).overflow = false
    rw [c3p158_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_158).overflow = false
    rw [c3p158_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_158).overflow = false
    rw [c3p158_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_158).overflow = false
    rw [c3p158_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_158).overflow = false
    rw [c3p158_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_158).overflow = false
    rw [c3p158_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_158).overflow = false
    rw [c3p158_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_158).overflow = false
    rw [c3p158_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_158) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_158).overflow = false
    rw [c3p158_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 159. -/
def start_3_159 : Level := canon clock3 159

checkpoints c3p159 := sched3 from start_3_159

theorem period_3_159 : Period clock3 159 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_159 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p159_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_159).overflow = false
    rw [c3p159_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_159).overflow = false
    rw [c3p159_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_159).overflow = false
    rw [c3p159_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_159).overflow = false
    rw [c3p159_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_159).overflow = false
    rw [c3p159_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_159).overflow = false
    rw [c3p159_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_159).overflow = false
    rw [c3p159_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_159).overflow = false
    rw [c3p159_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_159).overflow = false
    rw [c3p159_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_159).overflow = false
    rw [c3p159_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_159).overflow = false
    rw [c3p159_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_159).overflow = false
    rw [c3p159_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_159).overflow = false
    rw [c3p159_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_159).overflow = false
    rw [c3p159_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_159).overflow = false
    rw [c3p159_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_159).overflow = false
    rw [c3p159_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_159).overflow = false
    rw [c3p159_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_159).overflow = false
    rw [c3p159_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_159).overflow = false
    rw [c3p159_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_159).overflow = false
    rw [c3p159_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_159).overflow = false
    rw [c3p159_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_159).overflow = false
    rw [c3p159_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_159).overflow = false
    rw [c3p159_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_159).overflow = false
    rw [c3p159_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_159).overflow = false
    rw [c3p159_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_159).overflow = false
    rw [c3p159_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_159).overflow = false
    rw [c3p159_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_159).overflow = false
    rw [c3p159_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_159).overflow = false
    rw [c3p159_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_159).overflow = false
    rw [c3p159_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_159).overflow = false
    rw [c3p159_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_159).overflow = false
    rw [c3p159_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_159).overflow = false
    rw [c3p159_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_159).overflow = false
    rw [c3p159_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_159) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_159).overflow = false
    rw [c3p159_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 160. -/
def start_3_160 : Level := canon clock3 160

checkpoints c3p160 := sched3 from start_3_160

theorem period_3_160 : Period clock3 160 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_160 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p160_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_160).overflow = false
    rw [c3p160_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_160).overflow = false
    rw [c3p160_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_160).overflow = false
    rw [c3p160_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_160).overflow = false
    rw [c3p160_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_160).overflow = false
    rw [c3p160_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_160).overflow = false
    rw [c3p160_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_160).overflow = false
    rw [c3p160_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_160).overflow = false
    rw [c3p160_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_160).overflow = false
    rw [c3p160_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_160).overflow = false
    rw [c3p160_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_160).overflow = false
    rw [c3p160_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_160).overflow = false
    rw [c3p160_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_160).overflow = false
    rw [c3p160_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_160).overflow = false
    rw [c3p160_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_160).overflow = false
    rw [c3p160_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_160).overflow = false
    rw [c3p160_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_160).overflow = false
    rw [c3p160_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_160).overflow = false
    rw [c3p160_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_160).overflow = false
    rw [c3p160_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_160).overflow = false
    rw [c3p160_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_160).overflow = false
    rw [c3p160_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_160).overflow = false
    rw [c3p160_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_160).overflow = false
    rw [c3p160_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_160).overflow = false
    rw [c3p160_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_160).overflow = false
    rw [c3p160_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_160).overflow = false
    rw [c3p160_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_160).overflow = false
    rw [c3p160_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_160).overflow = false
    rw [c3p160_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_160).overflow = false
    rw [c3p160_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_160).overflow = false
    rw [c3p160_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_160).overflow = false
    rw [c3p160_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_160).overflow = false
    rw [c3p160_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_160).overflow = false
    rw [c3p160_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_160).overflow = false
    rw [c3p160_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_160) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_160).overflow = false
    rw [c3p160_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 161. -/
def start_3_161 : Level := canon clock3 161

checkpoints c3p161 := sched3 from start_3_161

theorem period_3_161 : Period clock3 161 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_161 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p161_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_161).overflow = false
    rw [c3p161_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_161).overflow = false
    rw [c3p161_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_161).overflow = false
    rw [c3p161_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_161).overflow = false
    rw [c3p161_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_161).overflow = false
    rw [c3p161_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_161).overflow = false
    rw [c3p161_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_161).overflow = false
    rw [c3p161_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_161).overflow = false
    rw [c3p161_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_161).overflow = false
    rw [c3p161_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_161).overflow = false
    rw [c3p161_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_161).overflow = false
    rw [c3p161_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_161).overflow = false
    rw [c3p161_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_161).overflow = false
    rw [c3p161_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_161).overflow = false
    rw [c3p161_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_161).overflow = false
    rw [c3p161_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_161).overflow = false
    rw [c3p161_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_161).overflow = false
    rw [c3p161_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_161).overflow = false
    rw [c3p161_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_161).overflow = false
    rw [c3p161_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_161).overflow = false
    rw [c3p161_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_161).overflow = false
    rw [c3p161_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_161).overflow = false
    rw [c3p161_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_161).overflow = false
    rw [c3p161_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_161).overflow = false
    rw [c3p161_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_161).overflow = false
    rw [c3p161_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_161).overflow = false
    rw [c3p161_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_161).overflow = false
    rw [c3p161_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_161).overflow = false
    rw [c3p161_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_161).overflow = false
    rw [c3p161_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_161).overflow = false
    rw [c3p161_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_161).overflow = false
    rw [c3p161_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_161).overflow = false
    rw [c3p161_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_161).overflow = false
    rw [c3p161_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_161).overflow = false
    rw [c3p161_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_161) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_161).overflow = false
    rw [c3p161_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 162. -/
def start_3_162 : Level := canon clock3 162

checkpoints c3p162 := sched3 from start_3_162

theorem period_3_162 : Period clock3 162 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_162 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p162_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_162).overflow = false
    rw [c3p162_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_162).overflow = false
    rw [c3p162_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_162).overflow = false
    rw [c3p162_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_162).overflow = false
    rw [c3p162_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_162).overflow = false
    rw [c3p162_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_162).overflow = false
    rw [c3p162_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_162).overflow = false
    rw [c3p162_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_162).overflow = false
    rw [c3p162_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_162).overflow = false
    rw [c3p162_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_162).overflow = false
    rw [c3p162_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_162).overflow = false
    rw [c3p162_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_162).overflow = false
    rw [c3p162_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_162).overflow = false
    rw [c3p162_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_162).overflow = false
    rw [c3p162_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_162).overflow = false
    rw [c3p162_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_162).overflow = false
    rw [c3p162_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_162).overflow = false
    rw [c3p162_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_162).overflow = false
    rw [c3p162_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_162).overflow = false
    rw [c3p162_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_162).overflow = false
    rw [c3p162_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_162).overflow = false
    rw [c3p162_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_162).overflow = false
    rw [c3p162_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_162).overflow = false
    rw [c3p162_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_162).overflow = false
    rw [c3p162_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_162).overflow = false
    rw [c3p162_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_162).overflow = false
    rw [c3p162_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_162).overflow = false
    rw [c3p162_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_162).overflow = false
    rw [c3p162_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_162).overflow = false
    rw [c3p162_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_162).overflow = false
    rw [c3p162_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_162).overflow = false
    rw [c3p162_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_162).overflow = false
    rw [c3p162_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_162).overflow = false
    rw [c3p162_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_162).overflow = false
    rw [c3p162_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_162) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_162).overflow = false
    rw [c3p162_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 163. -/
def start_3_163 : Level := canon clock3 163

checkpoints c3p163 := sched3 from start_3_163

theorem period_3_163 : Period clock3 163 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_163 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p163_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_163).overflow = false
    rw [c3p163_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_163).overflow = false
    rw [c3p163_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_163).overflow = false
    rw [c3p163_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_163).overflow = false
    rw [c3p163_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_163).overflow = false
    rw [c3p163_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_163).overflow = false
    rw [c3p163_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_163).overflow = false
    rw [c3p163_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_163).overflow = false
    rw [c3p163_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_163).overflow = false
    rw [c3p163_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_163).overflow = false
    rw [c3p163_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_163).overflow = false
    rw [c3p163_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_163).overflow = false
    rw [c3p163_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_163).overflow = false
    rw [c3p163_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_163).overflow = false
    rw [c3p163_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_163).overflow = false
    rw [c3p163_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_163).overflow = false
    rw [c3p163_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_163).overflow = false
    rw [c3p163_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_163).overflow = false
    rw [c3p163_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_163).overflow = false
    rw [c3p163_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_163).overflow = false
    rw [c3p163_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_163).overflow = false
    rw [c3p163_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_163).overflow = false
    rw [c3p163_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_163).overflow = false
    rw [c3p163_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_163).overflow = false
    rw [c3p163_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_163).overflow = false
    rw [c3p163_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_163).overflow = false
    rw [c3p163_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_163).overflow = false
    rw [c3p163_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_163).overflow = false
    rw [c3p163_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_163).overflow = false
    rw [c3p163_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_163).overflow = false
    rw [c3p163_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_163).overflow = false
    rw [c3p163_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_163).overflow = false
    rw [c3p163_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_163).overflow = false
    rw [c3p163_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_163).overflow = false
    rw [c3p163_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_163) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_163).overflow = false
    rw [c3p163_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 164. -/
def start_3_164 : Level := canon clock3 164

checkpoints c3p164 := sched3 from start_3_164

theorem period_3_164 : Period clock3 164 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_164 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p164_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_164).overflow = false
    rw [c3p164_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_164).overflow = false
    rw [c3p164_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_164).overflow = false
    rw [c3p164_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_164).overflow = false
    rw [c3p164_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_164).overflow = false
    rw [c3p164_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_164).overflow = false
    rw [c3p164_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_164).overflow = false
    rw [c3p164_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_164).overflow = false
    rw [c3p164_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_164).overflow = false
    rw [c3p164_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_164).overflow = false
    rw [c3p164_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_164).overflow = false
    rw [c3p164_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_164).overflow = false
    rw [c3p164_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_164).overflow = false
    rw [c3p164_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_164).overflow = false
    rw [c3p164_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_164).overflow = false
    rw [c3p164_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_164).overflow = false
    rw [c3p164_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_164).overflow = false
    rw [c3p164_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_164).overflow = false
    rw [c3p164_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_164).overflow = false
    rw [c3p164_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_164).overflow = false
    rw [c3p164_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_164).overflow = false
    rw [c3p164_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_164).overflow = false
    rw [c3p164_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_164).overflow = false
    rw [c3p164_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_164).overflow = false
    rw [c3p164_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_164).overflow = false
    rw [c3p164_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_164).overflow = false
    rw [c3p164_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_164).overflow = false
    rw [c3p164_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_164).overflow = false
    rw [c3p164_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_164).overflow = false
    rw [c3p164_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_164).overflow = false
    rw [c3p164_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_164).overflow = false
    rw [c3p164_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_164).overflow = false
    rw [c3p164_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_164).overflow = false
    rw [c3p164_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_164).overflow = false
    rw [c3p164_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_164) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_164).overflow = false
    rw [c3p164_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 165. -/
def start_3_165 : Level := canon clock3 165

checkpoints c3p165 := sched3 from start_3_165

theorem period_3_165 : Period clock3 165 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_165 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p165_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_165).overflow = false
    rw [c3p165_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_165).overflow = false
    rw [c3p165_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_165).overflow = false
    rw [c3p165_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_165).overflow = false
    rw [c3p165_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_165).overflow = false
    rw [c3p165_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_165).overflow = false
    rw [c3p165_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_165).overflow = false
    rw [c3p165_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_165).overflow = false
    rw [c3p165_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_165).overflow = false
    rw [c3p165_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_165).overflow = false
    rw [c3p165_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_165).overflow = false
    rw [c3p165_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_165).overflow = false
    rw [c3p165_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_165).overflow = false
    rw [c3p165_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_165).overflow = false
    rw [c3p165_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_165).overflow = false
    rw [c3p165_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_165).overflow = false
    rw [c3p165_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_165).overflow = false
    rw [c3p165_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_165).overflow = false
    rw [c3p165_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_165).overflow = false
    rw [c3p165_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_165).overflow = false
    rw [c3p165_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_165).overflow = false
    rw [c3p165_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_165).overflow = false
    rw [c3p165_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_165).overflow = false
    rw [c3p165_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_165).overflow = false
    rw [c3p165_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_165).overflow = false
    rw [c3p165_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_165).overflow = false
    rw [c3p165_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_165).overflow = false
    rw [c3p165_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_165).overflow = false
    rw [c3p165_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_165).overflow = false
    rw [c3p165_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_165).overflow = false
    rw [c3p165_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_165).overflow = false
    rw [c3p165_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_165).overflow = false
    rw [c3p165_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_165).overflow = false
    rw [c3p165_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_165).overflow = false
    rw [c3p165_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_165) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_165).overflow = false
    rw [c3p165_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 166. -/
def start_3_166 : Level := canon clock3 166

checkpoints c3p166 := sched3 from start_3_166

theorem period_3_166 : Period clock3 166 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_166 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p166_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_166).overflow = false
    rw [c3p166_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_166).overflow = false
    rw [c3p166_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_166).overflow = false
    rw [c3p166_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_166).overflow = false
    rw [c3p166_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_166).overflow = false
    rw [c3p166_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_166).overflow = false
    rw [c3p166_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_166).overflow = false
    rw [c3p166_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_166).overflow = false
    rw [c3p166_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_166).overflow = false
    rw [c3p166_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_166).overflow = false
    rw [c3p166_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_166).overflow = false
    rw [c3p166_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_166).overflow = false
    rw [c3p166_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_166).overflow = false
    rw [c3p166_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_166).overflow = false
    rw [c3p166_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_166).overflow = false
    rw [c3p166_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_166).overflow = false
    rw [c3p166_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_166).overflow = false
    rw [c3p166_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_166).overflow = false
    rw [c3p166_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_166).overflow = false
    rw [c3p166_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_166).overflow = false
    rw [c3p166_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_166).overflow = false
    rw [c3p166_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_166).overflow = false
    rw [c3p166_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_166).overflow = false
    rw [c3p166_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_166).overflow = false
    rw [c3p166_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_166).overflow = false
    rw [c3p166_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_166).overflow = false
    rw [c3p166_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_166).overflow = false
    rw [c3p166_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_166).overflow = false
    rw [c3p166_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_166).overflow = false
    rw [c3p166_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_166).overflow = false
    rw [c3p166_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_166).overflow = false
    rw [c3p166_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_166).overflow = false
    rw [c3p166_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_166).overflow = false
    rw [c3p166_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_166).overflow = false
    rw [c3p166_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_166) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_166).overflow = false
    rw [c3p166_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 167. -/
def start_3_167 : Level := canon clock3 167

checkpoints c3p167 := sched3 from start_3_167

theorem period_3_167 : Period clock3 167 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_167 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p167_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_167).overflow = false
    rw [c3p167_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_167).overflow = false
    rw [c3p167_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_167).overflow = false
    rw [c3p167_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_167).overflow = false
    rw [c3p167_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_167).overflow = false
    rw [c3p167_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_167).overflow = false
    rw [c3p167_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_167).overflow = false
    rw [c3p167_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_167).overflow = false
    rw [c3p167_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_167).overflow = false
    rw [c3p167_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_167).overflow = false
    rw [c3p167_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_167).overflow = false
    rw [c3p167_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_167).overflow = false
    rw [c3p167_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_167).overflow = false
    rw [c3p167_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_167).overflow = false
    rw [c3p167_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_167).overflow = false
    rw [c3p167_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_167).overflow = false
    rw [c3p167_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_167).overflow = false
    rw [c3p167_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_167).overflow = false
    rw [c3p167_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_167).overflow = false
    rw [c3p167_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_167).overflow = false
    rw [c3p167_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_167).overflow = false
    rw [c3p167_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_167).overflow = false
    rw [c3p167_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_167).overflow = false
    rw [c3p167_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_167).overflow = false
    rw [c3p167_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_167).overflow = false
    rw [c3p167_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_167).overflow = false
    rw [c3p167_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_167).overflow = false
    rw [c3p167_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_167).overflow = false
    rw [c3p167_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_167).overflow = false
    rw [c3p167_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_167).overflow = false
    rw [c3p167_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_167).overflow = false
    rw [c3p167_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_167).overflow = false
    rw [c3p167_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_167).overflow = false
    rw [c3p167_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_167).overflow = false
    rw [c3p167_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_167) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_167).overflow = false
    rw [c3p167_run_35]
    circuit_decide

theorem periods_3_156 (j : ℕ) (h1 : 156 ≤ j) (h2 : j < 168) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_156, period_3_157, period_3_158, period_3_159, period_3_160, period_3_161,
    period_3_162, period_3_163, period_3_164, period_3_165, period_3_166, period_3_167]

assert_standard_axioms periods_3_156

end Redstone.Exhaustive.HopperClock
