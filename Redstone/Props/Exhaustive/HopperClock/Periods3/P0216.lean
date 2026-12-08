import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `216 ≤ j < 228` (`periods_3_216`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 216. -/
def start_3_216 : Level := canon clock3 216

checkpoints c3p216 := sched3 from start_3_216

theorem period_3_216 : Period clock3 216 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_216 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p216_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_216).overflow = false
    rw [c3p216_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_216).overflow = false
    rw [c3p216_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_216).overflow = false
    rw [c3p216_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_216).overflow = false
    rw [c3p216_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_216).overflow = false
    rw [c3p216_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_216).overflow = false
    rw [c3p216_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_216).overflow = false
    rw [c3p216_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_216).overflow = false
    rw [c3p216_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_216).overflow = false
    rw [c3p216_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_216).overflow = false
    rw [c3p216_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_216).overflow = false
    rw [c3p216_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_216).overflow = false
    rw [c3p216_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_216).overflow = false
    rw [c3p216_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_216).overflow = false
    rw [c3p216_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_216).overflow = false
    rw [c3p216_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_216).overflow = false
    rw [c3p216_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_216).overflow = false
    rw [c3p216_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_216).overflow = false
    rw [c3p216_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_216).overflow = false
    rw [c3p216_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_216).overflow = false
    rw [c3p216_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_216).overflow = false
    rw [c3p216_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_216).overflow = false
    rw [c3p216_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_216).overflow = false
    rw [c3p216_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_216).overflow = false
    rw [c3p216_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_216).overflow = false
    rw [c3p216_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_216).overflow = false
    rw [c3p216_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_216).overflow = false
    rw [c3p216_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_216).overflow = false
    rw [c3p216_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_216).overflow = false
    rw [c3p216_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_216).overflow = false
    rw [c3p216_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_216).overflow = false
    rw [c3p216_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_216).overflow = false
    rw [c3p216_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_216).overflow = false
    rw [c3p216_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_216).overflow = false
    rw [c3p216_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_216) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_216).overflow = false
    rw [c3p216_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 217. -/
def start_3_217 : Level := canon clock3 217

checkpoints c3p217 := sched3 from start_3_217

theorem period_3_217 : Period clock3 217 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_217 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p217_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_217).overflow = false
    rw [c3p217_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_217).overflow = false
    rw [c3p217_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_217).overflow = false
    rw [c3p217_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_217).overflow = false
    rw [c3p217_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_217).overflow = false
    rw [c3p217_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_217).overflow = false
    rw [c3p217_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_217).overflow = false
    rw [c3p217_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_217).overflow = false
    rw [c3p217_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_217).overflow = false
    rw [c3p217_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_217).overflow = false
    rw [c3p217_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_217).overflow = false
    rw [c3p217_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_217).overflow = false
    rw [c3p217_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_217).overflow = false
    rw [c3p217_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_217).overflow = false
    rw [c3p217_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_217).overflow = false
    rw [c3p217_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_217).overflow = false
    rw [c3p217_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_217).overflow = false
    rw [c3p217_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_217).overflow = false
    rw [c3p217_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_217).overflow = false
    rw [c3p217_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_217).overflow = false
    rw [c3p217_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_217).overflow = false
    rw [c3p217_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_217).overflow = false
    rw [c3p217_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_217).overflow = false
    rw [c3p217_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_217).overflow = false
    rw [c3p217_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_217).overflow = false
    rw [c3p217_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_217).overflow = false
    rw [c3p217_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_217).overflow = false
    rw [c3p217_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_217).overflow = false
    rw [c3p217_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_217).overflow = false
    rw [c3p217_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_217).overflow = false
    rw [c3p217_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_217).overflow = false
    rw [c3p217_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_217).overflow = false
    rw [c3p217_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_217).overflow = false
    rw [c3p217_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_217).overflow = false
    rw [c3p217_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_217) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_217).overflow = false
    rw [c3p217_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 218. -/
def start_3_218 : Level := canon clock3 218

checkpoints c3p218 := sched3 from start_3_218

theorem period_3_218 : Period clock3 218 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_218 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p218_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_218).overflow = false
    rw [c3p218_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_218).overflow = false
    rw [c3p218_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_218).overflow = false
    rw [c3p218_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_218).overflow = false
    rw [c3p218_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_218).overflow = false
    rw [c3p218_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_218).overflow = false
    rw [c3p218_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_218).overflow = false
    rw [c3p218_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_218).overflow = false
    rw [c3p218_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_218).overflow = false
    rw [c3p218_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_218).overflow = false
    rw [c3p218_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_218).overflow = false
    rw [c3p218_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_218).overflow = false
    rw [c3p218_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_218).overflow = false
    rw [c3p218_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_218).overflow = false
    rw [c3p218_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_218).overflow = false
    rw [c3p218_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_218).overflow = false
    rw [c3p218_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_218).overflow = false
    rw [c3p218_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_218).overflow = false
    rw [c3p218_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_218).overflow = false
    rw [c3p218_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_218).overflow = false
    rw [c3p218_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_218).overflow = false
    rw [c3p218_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_218).overflow = false
    rw [c3p218_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_218).overflow = false
    rw [c3p218_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_218).overflow = false
    rw [c3p218_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_218).overflow = false
    rw [c3p218_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_218).overflow = false
    rw [c3p218_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_218).overflow = false
    rw [c3p218_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_218).overflow = false
    rw [c3p218_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_218).overflow = false
    rw [c3p218_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_218).overflow = false
    rw [c3p218_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_218).overflow = false
    rw [c3p218_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_218).overflow = false
    rw [c3p218_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_218).overflow = false
    rw [c3p218_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_218).overflow = false
    rw [c3p218_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_218) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_218).overflow = false
    rw [c3p218_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 219. -/
def start_3_219 : Level := canon clock3 219

checkpoints c3p219 := sched3 from start_3_219

theorem period_3_219 : Period clock3 219 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_219 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p219_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_219).overflow = false
    rw [c3p219_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_219).overflow = false
    rw [c3p219_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_219).overflow = false
    rw [c3p219_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_219).overflow = false
    rw [c3p219_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_219).overflow = false
    rw [c3p219_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_219).overflow = false
    rw [c3p219_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_219).overflow = false
    rw [c3p219_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_219).overflow = false
    rw [c3p219_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_219).overflow = false
    rw [c3p219_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_219).overflow = false
    rw [c3p219_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_219).overflow = false
    rw [c3p219_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_219).overflow = false
    rw [c3p219_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_219).overflow = false
    rw [c3p219_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_219).overflow = false
    rw [c3p219_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_219).overflow = false
    rw [c3p219_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_219).overflow = false
    rw [c3p219_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_219).overflow = false
    rw [c3p219_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_219).overflow = false
    rw [c3p219_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_219).overflow = false
    rw [c3p219_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_219).overflow = false
    rw [c3p219_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_219).overflow = false
    rw [c3p219_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_219).overflow = false
    rw [c3p219_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_219).overflow = false
    rw [c3p219_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_219).overflow = false
    rw [c3p219_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_219).overflow = false
    rw [c3p219_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_219).overflow = false
    rw [c3p219_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_219).overflow = false
    rw [c3p219_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_219).overflow = false
    rw [c3p219_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_219).overflow = false
    rw [c3p219_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_219).overflow = false
    rw [c3p219_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_219).overflow = false
    rw [c3p219_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_219).overflow = false
    rw [c3p219_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_219).overflow = false
    rw [c3p219_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_219).overflow = false
    rw [c3p219_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_219) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_219).overflow = false
    rw [c3p219_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 220. -/
def start_3_220 : Level := canon clock3 220

checkpoints c3p220 := sched3 from start_3_220

theorem period_3_220 : Period clock3 220 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_220 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p220_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_220).overflow = false
    rw [c3p220_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_220).overflow = false
    rw [c3p220_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_220).overflow = false
    rw [c3p220_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_220).overflow = false
    rw [c3p220_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_220).overflow = false
    rw [c3p220_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_220).overflow = false
    rw [c3p220_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_220).overflow = false
    rw [c3p220_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_220).overflow = false
    rw [c3p220_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_220).overflow = false
    rw [c3p220_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_220).overflow = false
    rw [c3p220_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_220).overflow = false
    rw [c3p220_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_220).overflow = false
    rw [c3p220_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_220).overflow = false
    rw [c3p220_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_220).overflow = false
    rw [c3p220_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_220).overflow = false
    rw [c3p220_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_220).overflow = false
    rw [c3p220_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_220).overflow = false
    rw [c3p220_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_220).overflow = false
    rw [c3p220_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_220).overflow = false
    rw [c3p220_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_220).overflow = false
    rw [c3p220_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_220).overflow = false
    rw [c3p220_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_220).overflow = false
    rw [c3p220_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_220).overflow = false
    rw [c3p220_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_220).overflow = false
    rw [c3p220_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_220).overflow = false
    rw [c3p220_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_220).overflow = false
    rw [c3p220_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_220).overflow = false
    rw [c3p220_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_220).overflow = false
    rw [c3p220_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_220).overflow = false
    rw [c3p220_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_220).overflow = false
    rw [c3p220_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_220).overflow = false
    rw [c3p220_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_220).overflow = false
    rw [c3p220_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_220).overflow = false
    rw [c3p220_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_220).overflow = false
    rw [c3p220_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_220) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_220).overflow = false
    rw [c3p220_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 221. -/
def start_3_221 : Level := canon clock3 221

checkpoints c3p221 := sched3 from start_3_221

theorem period_3_221 : Period clock3 221 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_221 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p221_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_221).overflow = false
    rw [c3p221_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_221).overflow = false
    rw [c3p221_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_221).overflow = false
    rw [c3p221_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_221).overflow = false
    rw [c3p221_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_221).overflow = false
    rw [c3p221_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_221).overflow = false
    rw [c3p221_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_221).overflow = false
    rw [c3p221_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_221).overflow = false
    rw [c3p221_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_221).overflow = false
    rw [c3p221_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_221).overflow = false
    rw [c3p221_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_221).overflow = false
    rw [c3p221_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_221).overflow = false
    rw [c3p221_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_221).overflow = false
    rw [c3p221_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_221).overflow = false
    rw [c3p221_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_221).overflow = false
    rw [c3p221_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_221).overflow = false
    rw [c3p221_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_221).overflow = false
    rw [c3p221_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_221).overflow = false
    rw [c3p221_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_221).overflow = false
    rw [c3p221_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_221).overflow = false
    rw [c3p221_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_221).overflow = false
    rw [c3p221_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_221).overflow = false
    rw [c3p221_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_221).overflow = false
    rw [c3p221_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_221).overflow = false
    rw [c3p221_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_221).overflow = false
    rw [c3p221_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_221).overflow = false
    rw [c3p221_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_221).overflow = false
    rw [c3p221_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_221).overflow = false
    rw [c3p221_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_221).overflow = false
    rw [c3p221_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_221).overflow = false
    rw [c3p221_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_221).overflow = false
    rw [c3p221_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_221).overflow = false
    rw [c3p221_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_221).overflow = false
    rw [c3p221_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_221).overflow = false
    rw [c3p221_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_221) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_221).overflow = false
    rw [c3p221_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 222. -/
def start_3_222 : Level := canon clock3 222

checkpoints c3p222 := sched3 from start_3_222

theorem period_3_222 : Period clock3 222 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_222 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p222_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_222).overflow = false
    rw [c3p222_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_222).overflow = false
    rw [c3p222_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_222).overflow = false
    rw [c3p222_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_222).overflow = false
    rw [c3p222_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_222).overflow = false
    rw [c3p222_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_222).overflow = false
    rw [c3p222_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_222).overflow = false
    rw [c3p222_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_222).overflow = false
    rw [c3p222_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_222).overflow = false
    rw [c3p222_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_222).overflow = false
    rw [c3p222_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_222).overflow = false
    rw [c3p222_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_222).overflow = false
    rw [c3p222_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_222).overflow = false
    rw [c3p222_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_222).overflow = false
    rw [c3p222_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_222).overflow = false
    rw [c3p222_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_222).overflow = false
    rw [c3p222_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_222).overflow = false
    rw [c3p222_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_222).overflow = false
    rw [c3p222_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_222).overflow = false
    rw [c3p222_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_222).overflow = false
    rw [c3p222_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_222).overflow = false
    rw [c3p222_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_222).overflow = false
    rw [c3p222_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_222).overflow = false
    rw [c3p222_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_222).overflow = false
    rw [c3p222_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_222).overflow = false
    rw [c3p222_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_222).overflow = false
    rw [c3p222_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_222).overflow = false
    rw [c3p222_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_222).overflow = false
    rw [c3p222_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_222).overflow = false
    rw [c3p222_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_222).overflow = false
    rw [c3p222_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_222).overflow = false
    rw [c3p222_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_222).overflow = false
    rw [c3p222_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_222).overflow = false
    rw [c3p222_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_222).overflow = false
    rw [c3p222_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_222) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_222).overflow = false
    rw [c3p222_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 223. -/
def start_3_223 : Level := canon clock3 223

checkpoints c3p223 := sched3 from start_3_223

theorem period_3_223 : Period clock3 223 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_223 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p223_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_223).overflow = false
    rw [c3p223_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_223).overflow = false
    rw [c3p223_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_223).overflow = false
    rw [c3p223_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_223).overflow = false
    rw [c3p223_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_223).overflow = false
    rw [c3p223_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_223).overflow = false
    rw [c3p223_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_223).overflow = false
    rw [c3p223_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_223).overflow = false
    rw [c3p223_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_223).overflow = false
    rw [c3p223_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_223).overflow = false
    rw [c3p223_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_223).overflow = false
    rw [c3p223_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_223).overflow = false
    rw [c3p223_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_223).overflow = false
    rw [c3p223_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_223).overflow = false
    rw [c3p223_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_223).overflow = false
    rw [c3p223_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_223).overflow = false
    rw [c3p223_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_223).overflow = false
    rw [c3p223_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_223).overflow = false
    rw [c3p223_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_223).overflow = false
    rw [c3p223_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_223).overflow = false
    rw [c3p223_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_223).overflow = false
    rw [c3p223_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_223).overflow = false
    rw [c3p223_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_223).overflow = false
    rw [c3p223_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_223).overflow = false
    rw [c3p223_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_223).overflow = false
    rw [c3p223_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_223).overflow = false
    rw [c3p223_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_223).overflow = false
    rw [c3p223_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_223).overflow = false
    rw [c3p223_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_223).overflow = false
    rw [c3p223_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_223).overflow = false
    rw [c3p223_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_223).overflow = false
    rw [c3p223_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_223).overflow = false
    rw [c3p223_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_223).overflow = false
    rw [c3p223_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_223).overflow = false
    rw [c3p223_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_223) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_223).overflow = false
    rw [c3p223_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 224. -/
def start_3_224 : Level := canon clock3 224

checkpoints c3p224 := sched3 from start_3_224

theorem period_3_224 : Period clock3 224 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_224 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p224_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_224).overflow = false
    rw [c3p224_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_224).overflow = false
    rw [c3p224_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_224).overflow = false
    rw [c3p224_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_224).overflow = false
    rw [c3p224_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_224).overflow = false
    rw [c3p224_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_224).overflow = false
    rw [c3p224_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_224).overflow = false
    rw [c3p224_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_224).overflow = false
    rw [c3p224_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_224).overflow = false
    rw [c3p224_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_224).overflow = false
    rw [c3p224_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_224).overflow = false
    rw [c3p224_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_224).overflow = false
    rw [c3p224_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_224).overflow = false
    rw [c3p224_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_224).overflow = false
    rw [c3p224_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_224).overflow = false
    rw [c3p224_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_224).overflow = false
    rw [c3p224_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_224).overflow = false
    rw [c3p224_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_224).overflow = false
    rw [c3p224_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_224).overflow = false
    rw [c3p224_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_224).overflow = false
    rw [c3p224_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_224).overflow = false
    rw [c3p224_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_224).overflow = false
    rw [c3p224_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_224).overflow = false
    rw [c3p224_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_224).overflow = false
    rw [c3p224_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_224).overflow = false
    rw [c3p224_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_224).overflow = false
    rw [c3p224_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_224).overflow = false
    rw [c3p224_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_224).overflow = false
    rw [c3p224_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_224).overflow = false
    rw [c3p224_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_224).overflow = false
    rw [c3p224_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_224).overflow = false
    rw [c3p224_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_224).overflow = false
    rw [c3p224_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_224).overflow = false
    rw [c3p224_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_224).overflow = false
    rw [c3p224_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_224) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_224).overflow = false
    rw [c3p224_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 225. -/
def start_3_225 : Level := canon clock3 225

checkpoints c3p225 := sched3 from start_3_225

theorem period_3_225 : Period clock3 225 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_225 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p225_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_225).overflow = false
    rw [c3p225_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_225).overflow = false
    rw [c3p225_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_225).overflow = false
    rw [c3p225_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_225).overflow = false
    rw [c3p225_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_225).overflow = false
    rw [c3p225_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_225).overflow = false
    rw [c3p225_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_225).overflow = false
    rw [c3p225_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_225).overflow = false
    rw [c3p225_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_225).overflow = false
    rw [c3p225_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_225).overflow = false
    rw [c3p225_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_225).overflow = false
    rw [c3p225_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_225).overflow = false
    rw [c3p225_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_225).overflow = false
    rw [c3p225_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_225).overflow = false
    rw [c3p225_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_225).overflow = false
    rw [c3p225_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_225).overflow = false
    rw [c3p225_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_225).overflow = false
    rw [c3p225_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_225).overflow = false
    rw [c3p225_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_225).overflow = false
    rw [c3p225_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_225).overflow = false
    rw [c3p225_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_225).overflow = false
    rw [c3p225_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_225).overflow = false
    rw [c3p225_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_225).overflow = false
    rw [c3p225_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_225).overflow = false
    rw [c3p225_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_225).overflow = false
    rw [c3p225_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_225).overflow = false
    rw [c3p225_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_225).overflow = false
    rw [c3p225_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_225).overflow = false
    rw [c3p225_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_225).overflow = false
    rw [c3p225_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_225).overflow = false
    rw [c3p225_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_225).overflow = false
    rw [c3p225_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_225).overflow = false
    rw [c3p225_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_225).overflow = false
    rw [c3p225_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_225).overflow = false
    rw [c3p225_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_225) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_225).overflow = false
    rw [c3p225_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 226. -/
def start_3_226 : Level := canon clock3 226

checkpoints c3p226 := sched3 from start_3_226

theorem period_3_226 : Period clock3 226 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_226 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p226_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_226).overflow = false
    rw [c3p226_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_226).overflow = false
    rw [c3p226_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_226).overflow = false
    rw [c3p226_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_226).overflow = false
    rw [c3p226_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_226).overflow = false
    rw [c3p226_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_226).overflow = false
    rw [c3p226_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_226).overflow = false
    rw [c3p226_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_226).overflow = false
    rw [c3p226_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_226).overflow = false
    rw [c3p226_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_226).overflow = false
    rw [c3p226_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_226).overflow = false
    rw [c3p226_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_226).overflow = false
    rw [c3p226_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_226).overflow = false
    rw [c3p226_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_226).overflow = false
    rw [c3p226_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_226).overflow = false
    rw [c3p226_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_226).overflow = false
    rw [c3p226_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_226).overflow = false
    rw [c3p226_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_226).overflow = false
    rw [c3p226_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_226).overflow = false
    rw [c3p226_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_226).overflow = false
    rw [c3p226_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_226).overflow = false
    rw [c3p226_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_226).overflow = false
    rw [c3p226_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_226).overflow = false
    rw [c3p226_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_226).overflow = false
    rw [c3p226_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_226).overflow = false
    rw [c3p226_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_226).overflow = false
    rw [c3p226_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_226).overflow = false
    rw [c3p226_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_226).overflow = false
    rw [c3p226_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_226).overflow = false
    rw [c3p226_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_226).overflow = false
    rw [c3p226_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_226).overflow = false
    rw [c3p226_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_226).overflow = false
    rw [c3p226_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_226).overflow = false
    rw [c3p226_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_226).overflow = false
    rw [c3p226_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_226) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_226).overflow = false
    rw [c3p226_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 227. -/
def start_3_227 : Level := canon clock3 227

checkpoints c3p227 := sched3 from start_3_227

theorem period_3_227 : Period clock3 227 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_227 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p227_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_227).overflow = false
    rw [c3p227_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_227).overflow = false
    rw [c3p227_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_227).overflow = false
    rw [c3p227_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_227).overflow = false
    rw [c3p227_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_227).overflow = false
    rw [c3p227_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_227).overflow = false
    rw [c3p227_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_227).overflow = false
    rw [c3p227_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_227).overflow = false
    rw [c3p227_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_227).overflow = false
    rw [c3p227_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_227).overflow = false
    rw [c3p227_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_227).overflow = false
    rw [c3p227_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_227).overflow = false
    rw [c3p227_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_227).overflow = false
    rw [c3p227_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_227).overflow = false
    rw [c3p227_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_227).overflow = false
    rw [c3p227_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_227).overflow = false
    rw [c3p227_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_227).overflow = false
    rw [c3p227_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_227).overflow = false
    rw [c3p227_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_227).overflow = false
    rw [c3p227_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_227).overflow = false
    rw [c3p227_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_227).overflow = false
    rw [c3p227_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_227).overflow = false
    rw [c3p227_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_227).overflow = false
    rw [c3p227_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_227).overflow = false
    rw [c3p227_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_227).overflow = false
    rw [c3p227_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_227).overflow = false
    rw [c3p227_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_227).overflow = false
    rw [c3p227_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_227).overflow = false
    rw [c3p227_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_227).overflow = false
    rw [c3p227_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_227).overflow = false
    rw [c3p227_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_227).overflow = false
    rw [c3p227_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_227).overflow = false
    rw [c3p227_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_227).overflow = false
    rw [c3p227_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_227).overflow = false
    rw [c3p227_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_227) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_227).overflow = false
    rw [c3p227_run_35]
    circuit_decide

theorem periods_3_216 (j : ℕ) (h1 : 216 ≤ j) (h2 : j < 228) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_216, period_3_217, period_3_218, period_3_219, period_3_220, period_3_221,
    period_3_222, period_3_223, period_3_224, period_3_225, period_3_226, period_3_227]

assert_standard_axioms periods_3_216

end Redstone.Exhaustive.HopperClock
