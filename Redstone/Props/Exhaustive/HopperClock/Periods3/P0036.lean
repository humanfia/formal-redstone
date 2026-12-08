import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `36 ≤ j < 48` (`periods_3_36`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 36. -/
def start_3_36 : Level := canon clock3 36

checkpoints c3p36 := sched3 from start_3_36

theorem period_3_36 : Period clock3 36 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_36 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p36_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_36).overflow = false
    rw [c3p36_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_36).overflow = false
    rw [c3p36_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_36).overflow = false
    rw [c3p36_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_36).overflow = false
    rw [c3p36_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_36).overflow = false
    rw [c3p36_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_36).overflow = false
    rw [c3p36_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_36).overflow = false
    rw [c3p36_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_36).overflow = false
    rw [c3p36_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_36).overflow = false
    rw [c3p36_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_36).overflow = false
    rw [c3p36_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_36).overflow = false
    rw [c3p36_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_36).overflow = false
    rw [c3p36_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_36).overflow = false
    rw [c3p36_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_36).overflow = false
    rw [c3p36_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_36).overflow = false
    rw [c3p36_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_36).overflow = false
    rw [c3p36_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_36).overflow = false
    rw [c3p36_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_36).overflow = false
    rw [c3p36_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_36).overflow = false
    rw [c3p36_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_36).overflow = false
    rw [c3p36_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_36).overflow = false
    rw [c3p36_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_36).overflow = false
    rw [c3p36_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_36).overflow = false
    rw [c3p36_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_36).overflow = false
    rw [c3p36_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_36).overflow = false
    rw [c3p36_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_36).overflow = false
    rw [c3p36_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_36).overflow = false
    rw [c3p36_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_36).overflow = false
    rw [c3p36_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_36).overflow = false
    rw [c3p36_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_36).overflow = false
    rw [c3p36_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_36).overflow = false
    rw [c3p36_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_36).overflow = false
    rw [c3p36_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_36).overflow = false
    rw [c3p36_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_36).overflow = false
    rw [c3p36_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_36) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_36).overflow = false
    rw [c3p36_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 37. -/
def start_3_37 : Level := canon clock3 37

checkpoints c3p37 := sched3 from start_3_37

theorem period_3_37 : Period clock3 37 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_37 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p37_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_37).overflow = false
    rw [c3p37_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_37).overflow = false
    rw [c3p37_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_37).overflow = false
    rw [c3p37_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_37).overflow = false
    rw [c3p37_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_37).overflow = false
    rw [c3p37_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_37).overflow = false
    rw [c3p37_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_37).overflow = false
    rw [c3p37_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_37).overflow = false
    rw [c3p37_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_37).overflow = false
    rw [c3p37_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_37).overflow = false
    rw [c3p37_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_37).overflow = false
    rw [c3p37_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_37).overflow = false
    rw [c3p37_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_37).overflow = false
    rw [c3p37_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_37).overflow = false
    rw [c3p37_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_37).overflow = false
    rw [c3p37_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_37).overflow = false
    rw [c3p37_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_37).overflow = false
    rw [c3p37_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_37).overflow = false
    rw [c3p37_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_37).overflow = false
    rw [c3p37_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_37).overflow = false
    rw [c3p37_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_37).overflow = false
    rw [c3p37_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_37).overflow = false
    rw [c3p37_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_37).overflow = false
    rw [c3p37_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_37).overflow = false
    rw [c3p37_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_37).overflow = false
    rw [c3p37_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_37).overflow = false
    rw [c3p37_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_37).overflow = false
    rw [c3p37_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_37).overflow = false
    rw [c3p37_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_37).overflow = false
    rw [c3p37_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_37).overflow = false
    rw [c3p37_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_37).overflow = false
    rw [c3p37_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_37).overflow = false
    rw [c3p37_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_37).overflow = false
    rw [c3p37_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_37).overflow = false
    rw [c3p37_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_37) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_37).overflow = false
    rw [c3p37_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 38. -/
def start_3_38 : Level := canon clock3 38

checkpoints c3p38 := sched3 from start_3_38

theorem period_3_38 : Period clock3 38 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_38 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p38_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_38).overflow = false
    rw [c3p38_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_38).overflow = false
    rw [c3p38_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_38).overflow = false
    rw [c3p38_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_38).overflow = false
    rw [c3p38_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_38).overflow = false
    rw [c3p38_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_38).overflow = false
    rw [c3p38_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_38).overflow = false
    rw [c3p38_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_38).overflow = false
    rw [c3p38_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_38).overflow = false
    rw [c3p38_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_38).overflow = false
    rw [c3p38_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_38).overflow = false
    rw [c3p38_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_38).overflow = false
    rw [c3p38_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_38).overflow = false
    rw [c3p38_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_38).overflow = false
    rw [c3p38_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_38).overflow = false
    rw [c3p38_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_38).overflow = false
    rw [c3p38_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_38).overflow = false
    rw [c3p38_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_38).overflow = false
    rw [c3p38_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_38).overflow = false
    rw [c3p38_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_38).overflow = false
    rw [c3p38_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_38).overflow = false
    rw [c3p38_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_38).overflow = false
    rw [c3p38_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_38).overflow = false
    rw [c3p38_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_38).overflow = false
    rw [c3p38_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_38).overflow = false
    rw [c3p38_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_38).overflow = false
    rw [c3p38_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_38).overflow = false
    rw [c3p38_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_38).overflow = false
    rw [c3p38_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_38).overflow = false
    rw [c3p38_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_38).overflow = false
    rw [c3p38_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_38).overflow = false
    rw [c3p38_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_38).overflow = false
    rw [c3p38_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_38).overflow = false
    rw [c3p38_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_38).overflow = false
    rw [c3p38_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_38) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_38).overflow = false
    rw [c3p38_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 39. -/
def start_3_39 : Level := canon clock3 39

checkpoints c3p39 := sched3 from start_3_39

theorem period_3_39 : Period clock3 39 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_39 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p39_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_39).overflow = false
    rw [c3p39_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_39).overflow = false
    rw [c3p39_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_39).overflow = false
    rw [c3p39_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_39).overflow = false
    rw [c3p39_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_39).overflow = false
    rw [c3p39_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_39).overflow = false
    rw [c3p39_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_39).overflow = false
    rw [c3p39_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_39).overflow = false
    rw [c3p39_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_39).overflow = false
    rw [c3p39_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_39).overflow = false
    rw [c3p39_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_39).overflow = false
    rw [c3p39_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_39).overflow = false
    rw [c3p39_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_39).overflow = false
    rw [c3p39_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_39).overflow = false
    rw [c3p39_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_39).overflow = false
    rw [c3p39_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_39).overflow = false
    rw [c3p39_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_39).overflow = false
    rw [c3p39_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_39).overflow = false
    rw [c3p39_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_39).overflow = false
    rw [c3p39_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_39).overflow = false
    rw [c3p39_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_39).overflow = false
    rw [c3p39_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_39).overflow = false
    rw [c3p39_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_39).overflow = false
    rw [c3p39_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_39).overflow = false
    rw [c3p39_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_39).overflow = false
    rw [c3p39_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_39).overflow = false
    rw [c3p39_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_39).overflow = false
    rw [c3p39_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_39).overflow = false
    rw [c3p39_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_39).overflow = false
    rw [c3p39_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_39).overflow = false
    rw [c3p39_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_39).overflow = false
    rw [c3p39_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_39).overflow = false
    rw [c3p39_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_39).overflow = false
    rw [c3p39_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_39).overflow = false
    rw [c3p39_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_39) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_39).overflow = false
    rw [c3p39_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 40. -/
def start_3_40 : Level := canon clock3 40

checkpoints c3p40 := sched3 from start_3_40

theorem period_3_40 : Period clock3 40 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_40 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p40_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_40).overflow = false
    rw [c3p40_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_40).overflow = false
    rw [c3p40_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_40).overflow = false
    rw [c3p40_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_40).overflow = false
    rw [c3p40_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_40).overflow = false
    rw [c3p40_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_40).overflow = false
    rw [c3p40_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_40).overflow = false
    rw [c3p40_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_40).overflow = false
    rw [c3p40_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_40).overflow = false
    rw [c3p40_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_40).overflow = false
    rw [c3p40_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_40).overflow = false
    rw [c3p40_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_40).overflow = false
    rw [c3p40_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_40).overflow = false
    rw [c3p40_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_40).overflow = false
    rw [c3p40_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_40).overflow = false
    rw [c3p40_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_40).overflow = false
    rw [c3p40_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_40).overflow = false
    rw [c3p40_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_40).overflow = false
    rw [c3p40_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_40).overflow = false
    rw [c3p40_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_40).overflow = false
    rw [c3p40_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_40).overflow = false
    rw [c3p40_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_40).overflow = false
    rw [c3p40_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_40).overflow = false
    rw [c3p40_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_40).overflow = false
    rw [c3p40_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_40).overflow = false
    rw [c3p40_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_40).overflow = false
    rw [c3p40_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_40).overflow = false
    rw [c3p40_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_40).overflow = false
    rw [c3p40_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_40).overflow = false
    rw [c3p40_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_40).overflow = false
    rw [c3p40_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_40).overflow = false
    rw [c3p40_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_40).overflow = false
    rw [c3p40_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_40).overflow = false
    rw [c3p40_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_40).overflow = false
    rw [c3p40_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_40) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_40).overflow = false
    rw [c3p40_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 41. -/
def start_3_41 : Level := canon clock3 41

checkpoints c3p41 := sched3 from start_3_41

theorem period_3_41 : Period clock3 41 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_41 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p41_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_41).overflow = false
    rw [c3p41_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_41).overflow = false
    rw [c3p41_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_41).overflow = false
    rw [c3p41_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_41).overflow = false
    rw [c3p41_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_41).overflow = false
    rw [c3p41_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_41).overflow = false
    rw [c3p41_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_41).overflow = false
    rw [c3p41_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_41).overflow = false
    rw [c3p41_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_41).overflow = false
    rw [c3p41_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_41).overflow = false
    rw [c3p41_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_41).overflow = false
    rw [c3p41_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_41).overflow = false
    rw [c3p41_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_41).overflow = false
    rw [c3p41_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_41).overflow = false
    rw [c3p41_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_41).overflow = false
    rw [c3p41_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_41).overflow = false
    rw [c3p41_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_41).overflow = false
    rw [c3p41_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_41).overflow = false
    rw [c3p41_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_41).overflow = false
    rw [c3p41_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_41).overflow = false
    rw [c3p41_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_41).overflow = false
    rw [c3p41_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_41).overflow = false
    rw [c3p41_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_41).overflow = false
    rw [c3p41_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_41).overflow = false
    rw [c3p41_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_41).overflow = false
    rw [c3p41_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_41).overflow = false
    rw [c3p41_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_41).overflow = false
    rw [c3p41_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_41).overflow = false
    rw [c3p41_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_41).overflow = false
    rw [c3p41_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_41).overflow = false
    rw [c3p41_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_41).overflow = false
    rw [c3p41_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_41).overflow = false
    rw [c3p41_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_41).overflow = false
    rw [c3p41_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_41).overflow = false
    rw [c3p41_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_41) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_41).overflow = false
    rw [c3p41_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 42. -/
def start_3_42 : Level := canon clock3 42

checkpoints c3p42 := sched3 from start_3_42

theorem period_3_42 : Period clock3 42 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_42 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p42_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_42).overflow = false
    rw [c3p42_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_42).overflow = false
    rw [c3p42_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_42).overflow = false
    rw [c3p42_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_42).overflow = false
    rw [c3p42_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_42).overflow = false
    rw [c3p42_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_42).overflow = false
    rw [c3p42_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_42).overflow = false
    rw [c3p42_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_42).overflow = false
    rw [c3p42_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_42).overflow = false
    rw [c3p42_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_42).overflow = false
    rw [c3p42_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_42).overflow = false
    rw [c3p42_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_42).overflow = false
    rw [c3p42_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_42).overflow = false
    rw [c3p42_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_42).overflow = false
    rw [c3p42_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_42).overflow = false
    rw [c3p42_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_42).overflow = false
    rw [c3p42_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_42).overflow = false
    rw [c3p42_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_42).overflow = false
    rw [c3p42_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_42).overflow = false
    rw [c3p42_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_42).overflow = false
    rw [c3p42_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_42).overflow = false
    rw [c3p42_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_42).overflow = false
    rw [c3p42_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_42).overflow = false
    rw [c3p42_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_42).overflow = false
    rw [c3p42_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_42).overflow = false
    rw [c3p42_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_42).overflow = false
    rw [c3p42_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_42).overflow = false
    rw [c3p42_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_42).overflow = false
    rw [c3p42_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_42).overflow = false
    rw [c3p42_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_42).overflow = false
    rw [c3p42_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_42).overflow = false
    rw [c3p42_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_42).overflow = false
    rw [c3p42_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_42).overflow = false
    rw [c3p42_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_42).overflow = false
    rw [c3p42_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_42) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_42).overflow = false
    rw [c3p42_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 43. -/
def start_3_43 : Level := canon clock3 43

checkpoints c3p43 := sched3 from start_3_43

theorem period_3_43 : Period clock3 43 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_43 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p43_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_43).overflow = false
    rw [c3p43_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_43).overflow = false
    rw [c3p43_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_43).overflow = false
    rw [c3p43_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_43).overflow = false
    rw [c3p43_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_43).overflow = false
    rw [c3p43_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_43).overflow = false
    rw [c3p43_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_43).overflow = false
    rw [c3p43_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_43).overflow = false
    rw [c3p43_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_43).overflow = false
    rw [c3p43_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_43).overflow = false
    rw [c3p43_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_43).overflow = false
    rw [c3p43_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_43).overflow = false
    rw [c3p43_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_43).overflow = false
    rw [c3p43_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_43).overflow = false
    rw [c3p43_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_43).overflow = false
    rw [c3p43_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_43).overflow = false
    rw [c3p43_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_43).overflow = false
    rw [c3p43_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_43).overflow = false
    rw [c3p43_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_43).overflow = false
    rw [c3p43_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_43).overflow = false
    rw [c3p43_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_43).overflow = false
    rw [c3p43_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_43).overflow = false
    rw [c3p43_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_43).overflow = false
    rw [c3p43_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_43).overflow = false
    rw [c3p43_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_43).overflow = false
    rw [c3p43_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_43).overflow = false
    rw [c3p43_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_43).overflow = false
    rw [c3p43_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_43).overflow = false
    rw [c3p43_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_43).overflow = false
    rw [c3p43_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_43).overflow = false
    rw [c3p43_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_43).overflow = false
    rw [c3p43_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_43).overflow = false
    rw [c3p43_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_43).overflow = false
    rw [c3p43_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_43).overflow = false
    rw [c3p43_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_43) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_43).overflow = false
    rw [c3p43_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 44. -/
def start_3_44 : Level := canon clock3 44

checkpoints c3p44 := sched3 from start_3_44

theorem period_3_44 : Period clock3 44 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_44 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p44_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_44).overflow = false
    rw [c3p44_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_44).overflow = false
    rw [c3p44_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_44).overflow = false
    rw [c3p44_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_44).overflow = false
    rw [c3p44_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_44).overflow = false
    rw [c3p44_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_44).overflow = false
    rw [c3p44_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_44).overflow = false
    rw [c3p44_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_44).overflow = false
    rw [c3p44_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_44).overflow = false
    rw [c3p44_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_44).overflow = false
    rw [c3p44_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_44).overflow = false
    rw [c3p44_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_44).overflow = false
    rw [c3p44_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_44).overflow = false
    rw [c3p44_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_44).overflow = false
    rw [c3p44_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_44).overflow = false
    rw [c3p44_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_44).overflow = false
    rw [c3p44_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_44).overflow = false
    rw [c3p44_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_44).overflow = false
    rw [c3p44_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_44).overflow = false
    rw [c3p44_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_44).overflow = false
    rw [c3p44_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_44).overflow = false
    rw [c3p44_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_44).overflow = false
    rw [c3p44_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_44).overflow = false
    rw [c3p44_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_44).overflow = false
    rw [c3p44_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_44).overflow = false
    rw [c3p44_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_44).overflow = false
    rw [c3p44_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_44).overflow = false
    rw [c3p44_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_44).overflow = false
    rw [c3p44_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_44).overflow = false
    rw [c3p44_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_44).overflow = false
    rw [c3p44_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_44).overflow = false
    rw [c3p44_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_44).overflow = false
    rw [c3p44_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_44).overflow = false
    rw [c3p44_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_44).overflow = false
    rw [c3p44_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_44) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_44).overflow = false
    rw [c3p44_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 45. -/
def start_3_45 : Level := canon clock3 45

checkpoints c3p45 := sched3 from start_3_45

theorem period_3_45 : Period clock3 45 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_45 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p45_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_45).overflow = false
    rw [c3p45_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_45).overflow = false
    rw [c3p45_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_45).overflow = false
    rw [c3p45_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_45).overflow = false
    rw [c3p45_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_45).overflow = false
    rw [c3p45_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_45).overflow = false
    rw [c3p45_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_45).overflow = false
    rw [c3p45_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_45).overflow = false
    rw [c3p45_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_45).overflow = false
    rw [c3p45_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_45).overflow = false
    rw [c3p45_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_45).overflow = false
    rw [c3p45_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_45).overflow = false
    rw [c3p45_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_45).overflow = false
    rw [c3p45_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_45).overflow = false
    rw [c3p45_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_45).overflow = false
    rw [c3p45_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_45).overflow = false
    rw [c3p45_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_45).overflow = false
    rw [c3p45_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_45).overflow = false
    rw [c3p45_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_45).overflow = false
    rw [c3p45_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_45).overflow = false
    rw [c3p45_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_45).overflow = false
    rw [c3p45_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_45).overflow = false
    rw [c3p45_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_45).overflow = false
    rw [c3p45_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_45).overflow = false
    rw [c3p45_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_45).overflow = false
    rw [c3p45_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_45).overflow = false
    rw [c3p45_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_45).overflow = false
    rw [c3p45_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_45).overflow = false
    rw [c3p45_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_45).overflow = false
    rw [c3p45_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_45).overflow = false
    rw [c3p45_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_45).overflow = false
    rw [c3p45_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_45).overflow = false
    rw [c3p45_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_45).overflow = false
    rw [c3p45_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_45).overflow = false
    rw [c3p45_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_45) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_45).overflow = false
    rw [c3p45_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 46. -/
def start_3_46 : Level := canon clock3 46

checkpoints c3p46 := sched3 from start_3_46

theorem period_3_46 : Period clock3 46 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_46 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p46_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_46).overflow = false
    rw [c3p46_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_46).overflow = false
    rw [c3p46_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_46).overflow = false
    rw [c3p46_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_46).overflow = false
    rw [c3p46_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_46).overflow = false
    rw [c3p46_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_46).overflow = false
    rw [c3p46_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_46).overflow = false
    rw [c3p46_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_46).overflow = false
    rw [c3p46_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_46).overflow = false
    rw [c3p46_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_46).overflow = false
    rw [c3p46_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_46).overflow = false
    rw [c3p46_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_46).overflow = false
    rw [c3p46_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_46).overflow = false
    rw [c3p46_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_46).overflow = false
    rw [c3p46_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_46).overflow = false
    rw [c3p46_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_46).overflow = false
    rw [c3p46_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_46).overflow = false
    rw [c3p46_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_46).overflow = false
    rw [c3p46_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_46).overflow = false
    rw [c3p46_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_46).overflow = false
    rw [c3p46_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_46).overflow = false
    rw [c3p46_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_46).overflow = false
    rw [c3p46_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_46).overflow = false
    rw [c3p46_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_46).overflow = false
    rw [c3p46_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_46).overflow = false
    rw [c3p46_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_46).overflow = false
    rw [c3p46_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_46).overflow = false
    rw [c3p46_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_46).overflow = false
    rw [c3p46_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_46).overflow = false
    rw [c3p46_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_46).overflow = false
    rw [c3p46_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_46).overflow = false
    rw [c3p46_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_46).overflow = false
    rw [c3p46_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_46).overflow = false
    rw [c3p46_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_46).overflow = false
    rw [c3p46_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_46) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_46).overflow = false
    rw [c3p46_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 47. -/
def start_3_47 : Level := canon clock3 47

checkpoints c3p47 := sched3 from start_3_47

theorem period_3_47 : Period clock3 47 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_47 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p47_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_47).overflow = false
    rw [c3p47_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_47).overflow = false
    rw [c3p47_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_47).overflow = false
    rw [c3p47_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_47).overflow = false
    rw [c3p47_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_47).overflow = false
    rw [c3p47_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_47).overflow = false
    rw [c3p47_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_47).overflow = false
    rw [c3p47_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_47).overflow = false
    rw [c3p47_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_47).overflow = false
    rw [c3p47_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_47).overflow = false
    rw [c3p47_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_47).overflow = false
    rw [c3p47_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_47).overflow = false
    rw [c3p47_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_47).overflow = false
    rw [c3p47_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_47).overflow = false
    rw [c3p47_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_47).overflow = false
    rw [c3p47_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_47).overflow = false
    rw [c3p47_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_47).overflow = false
    rw [c3p47_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_47).overflow = false
    rw [c3p47_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_47).overflow = false
    rw [c3p47_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_47).overflow = false
    rw [c3p47_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_47).overflow = false
    rw [c3p47_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_47).overflow = false
    rw [c3p47_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_47).overflow = false
    rw [c3p47_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_47).overflow = false
    rw [c3p47_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_47).overflow = false
    rw [c3p47_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_47).overflow = false
    rw [c3p47_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_47).overflow = false
    rw [c3p47_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_47).overflow = false
    rw [c3p47_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_47).overflow = false
    rw [c3p47_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_47).overflow = false
    rw [c3p47_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_47).overflow = false
    rw [c3p47_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_47).overflow = false
    rw [c3p47_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_47).overflow = false
    rw [c3p47_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_47).overflow = false
    rw [c3p47_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_47) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_47).overflow = false
    rw [c3p47_run_35]
    circuit_decide

theorem periods_3_36 (j : ℕ) (h1 : 36 ≤ j) (h2 : j < 48) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_36, period_3_37, period_3_38, period_3_39, period_3_40, period_3_41, period_3_42,
    period_3_43, period_3_44, period_3_45, period_3_46, period_3_47]

assert_standard_axioms periods_3_36

end Redstone.Exhaustive.HopperClock
