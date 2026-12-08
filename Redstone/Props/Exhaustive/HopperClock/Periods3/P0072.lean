import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `72 ≤ j < 84` (`periods_3_72`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 72. -/
def start_3_72 : Level := canon clock3 72

checkpoints c3p72 := sched3 from start_3_72

theorem period_3_72 : Period clock3 72 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_72 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p72_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_72).overflow = false
    rw [c3p72_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_72).overflow = false
    rw [c3p72_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_72).overflow = false
    rw [c3p72_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_72).overflow = false
    rw [c3p72_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_72).overflow = false
    rw [c3p72_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_72).overflow = false
    rw [c3p72_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_72).overflow = false
    rw [c3p72_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_72).overflow = false
    rw [c3p72_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_72).overflow = false
    rw [c3p72_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_72).overflow = false
    rw [c3p72_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_72).overflow = false
    rw [c3p72_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_72).overflow = false
    rw [c3p72_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_72).overflow = false
    rw [c3p72_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_72).overflow = false
    rw [c3p72_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_72).overflow = false
    rw [c3p72_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_72).overflow = false
    rw [c3p72_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_72).overflow = false
    rw [c3p72_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_72).overflow = false
    rw [c3p72_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_72).overflow = false
    rw [c3p72_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_72).overflow = false
    rw [c3p72_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_72).overflow = false
    rw [c3p72_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_72).overflow = false
    rw [c3p72_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_72).overflow = false
    rw [c3p72_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_72).overflow = false
    rw [c3p72_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_72).overflow = false
    rw [c3p72_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_72).overflow = false
    rw [c3p72_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_72).overflow = false
    rw [c3p72_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_72).overflow = false
    rw [c3p72_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_72).overflow = false
    rw [c3p72_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_72).overflow = false
    rw [c3p72_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_72).overflow = false
    rw [c3p72_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_72).overflow = false
    rw [c3p72_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_72).overflow = false
    rw [c3p72_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_72).overflow = false
    rw [c3p72_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_72) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_72).overflow = false
    rw [c3p72_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 73. -/
def start_3_73 : Level := canon clock3 73

checkpoints c3p73 := sched3 from start_3_73

theorem period_3_73 : Period clock3 73 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_73 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p73_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_73).overflow = false
    rw [c3p73_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_73).overflow = false
    rw [c3p73_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_73).overflow = false
    rw [c3p73_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_73).overflow = false
    rw [c3p73_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_73).overflow = false
    rw [c3p73_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_73).overflow = false
    rw [c3p73_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_73).overflow = false
    rw [c3p73_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_73).overflow = false
    rw [c3p73_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_73).overflow = false
    rw [c3p73_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_73).overflow = false
    rw [c3p73_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_73).overflow = false
    rw [c3p73_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_73).overflow = false
    rw [c3p73_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_73).overflow = false
    rw [c3p73_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_73).overflow = false
    rw [c3p73_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_73).overflow = false
    rw [c3p73_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_73).overflow = false
    rw [c3p73_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_73).overflow = false
    rw [c3p73_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_73).overflow = false
    rw [c3p73_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_73).overflow = false
    rw [c3p73_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_73).overflow = false
    rw [c3p73_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_73).overflow = false
    rw [c3p73_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_73).overflow = false
    rw [c3p73_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_73).overflow = false
    rw [c3p73_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_73).overflow = false
    rw [c3p73_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_73).overflow = false
    rw [c3p73_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_73).overflow = false
    rw [c3p73_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_73).overflow = false
    rw [c3p73_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_73).overflow = false
    rw [c3p73_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_73).overflow = false
    rw [c3p73_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_73).overflow = false
    rw [c3p73_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_73).overflow = false
    rw [c3p73_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_73).overflow = false
    rw [c3p73_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_73).overflow = false
    rw [c3p73_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_73).overflow = false
    rw [c3p73_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_73) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_73).overflow = false
    rw [c3p73_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 74. -/
def start_3_74 : Level := canon clock3 74

checkpoints c3p74 := sched3 from start_3_74

theorem period_3_74 : Period clock3 74 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_74 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p74_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_74).overflow = false
    rw [c3p74_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_74).overflow = false
    rw [c3p74_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_74).overflow = false
    rw [c3p74_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_74).overflow = false
    rw [c3p74_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_74).overflow = false
    rw [c3p74_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_74).overflow = false
    rw [c3p74_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_74).overflow = false
    rw [c3p74_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_74).overflow = false
    rw [c3p74_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_74).overflow = false
    rw [c3p74_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_74).overflow = false
    rw [c3p74_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_74).overflow = false
    rw [c3p74_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_74).overflow = false
    rw [c3p74_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_74).overflow = false
    rw [c3p74_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_74).overflow = false
    rw [c3p74_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_74).overflow = false
    rw [c3p74_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_74).overflow = false
    rw [c3p74_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_74).overflow = false
    rw [c3p74_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_74).overflow = false
    rw [c3p74_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_74).overflow = false
    rw [c3p74_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_74).overflow = false
    rw [c3p74_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_74).overflow = false
    rw [c3p74_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_74).overflow = false
    rw [c3p74_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_74).overflow = false
    rw [c3p74_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_74).overflow = false
    rw [c3p74_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_74).overflow = false
    rw [c3p74_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_74).overflow = false
    rw [c3p74_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_74).overflow = false
    rw [c3p74_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_74).overflow = false
    rw [c3p74_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_74).overflow = false
    rw [c3p74_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_74).overflow = false
    rw [c3p74_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_74).overflow = false
    rw [c3p74_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_74).overflow = false
    rw [c3p74_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_74).overflow = false
    rw [c3p74_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_74).overflow = false
    rw [c3p74_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_74) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_74).overflow = false
    rw [c3p74_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 75. -/
def start_3_75 : Level := canon clock3 75

checkpoints c3p75 := sched3 from start_3_75

theorem period_3_75 : Period clock3 75 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_75 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p75_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_75).overflow = false
    rw [c3p75_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_75).overflow = false
    rw [c3p75_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_75).overflow = false
    rw [c3p75_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_75).overflow = false
    rw [c3p75_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_75).overflow = false
    rw [c3p75_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_75).overflow = false
    rw [c3p75_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_75).overflow = false
    rw [c3p75_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_75).overflow = false
    rw [c3p75_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_75).overflow = false
    rw [c3p75_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_75).overflow = false
    rw [c3p75_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_75).overflow = false
    rw [c3p75_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_75).overflow = false
    rw [c3p75_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_75).overflow = false
    rw [c3p75_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_75).overflow = false
    rw [c3p75_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_75).overflow = false
    rw [c3p75_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_75).overflow = false
    rw [c3p75_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_75).overflow = false
    rw [c3p75_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_75).overflow = false
    rw [c3p75_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_75).overflow = false
    rw [c3p75_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_75).overflow = false
    rw [c3p75_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_75).overflow = false
    rw [c3p75_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_75).overflow = false
    rw [c3p75_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_75).overflow = false
    rw [c3p75_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_75).overflow = false
    rw [c3p75_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_75).overflow = false
    rw [c3p75_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_75).overflow = false
    rw [c3p75_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_75).overflow = false
    rw [c3p75_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_75).overflow = false
    rw [c3p75_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_75).overflow = false
    rw [c3p75_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_75).overflow = false
    rw [c3p75_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_75).overflow = false
    rw [c3p75_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_75).overflow = false
    rw [c3p75_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_75).overflow = false
    rw [c3p75_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_75).overflow = false
    rw [c3p75_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_75) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_75).overflow = false
    rw [c3p75_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 76. -/
def start_3_76 : Level := canon clock3 76

checkpoints c3p76 := sched3 from start_3_76

theorem period_3_76 : Period clock3 76 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_76 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p76_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_76).overflow = false
    rw [c3p76_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_76).overflow = false
    rw [c3p76_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_76).overflow = false
    rw [c3p76_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_76).overflow = false
    rw [c3p76_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_76).overflow = false
    rw [c3p76_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_76).overflow = false
    rw [c3p76_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_76).overflow = false
    rw [c3p76_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_76).overflow = false
    rw [c3p76_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_76).overflow = false
    rw [c3p76_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_76).overflow = false
    rw [c3p76_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_76).overflow = false
    rw [c3p76_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_76).overflow = false
    rw [c3p76_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_76).overflow = false
    rw [c3p76_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_76).overflow = false
    rw [c3p76_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_76).overflow = false
    rw [c3p76_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_76).overflow = false
    rw [c3p76_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_76).overflow = false
    rw [c3p76_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_76).overflow = false
    rw [c3p76_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_76).overflow = false
    rw [c3p76_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_76).overflow = false
    rw [c3p76_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_76).overflow = false
    rw [c3p76_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_76).overflow = false
    rw [c3p76_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_76).overflow = false
    rw [c3p76_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_76).overflow = false
    rw [c3p76_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_76).overflow = false
    rw [c3p76_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_76).overflow = false
    rw [c3p76_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_76).overflow = false
    rw [c3p76_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_76).overflow = false
    rw [c3p76_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_76).overflow = false
    rw [c3p76_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_76).overflow = false
    rw [c3p76_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_76).overflow = false
    rw [c3p76_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_76).overflow = false
    rw [c3p76_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_76).overflow = false
    rw [c3p76_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_76).overflow = false
    rw [c3p76_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_76) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_76).overflow = false
    rw [c3p76_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 77. -/
def start_3_77 : Level := canon clock3 77

checkpoints c3p77 := sched3 from start_3_77

theorem period_3_77 : Period clock3 77 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_77 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p77_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_77).overflow = false
    rw [c3p77_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_77).overflow = false
    rw [c3p77_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_77).overflow = false
    rw [c3p77_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_77).overflow = false
    rw [c3p77_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_77).overflow = false
    rw [c3p77_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_77).overflow = false
    rw [c3p77_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_77).overflow = false
    rw [c3p77_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_77).overflow = false
    rw [c3p77_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_77).overflow = false
    rw [c3p77_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_77).overflow = false
    rw [c3p77_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_77).overflow = false
    rw [c3p77_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_77).overflow = false
    rw [c3p77_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_77).overflow = false
    rw [c3p77_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_77).overflow = false
    rw [c3p77_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_77).overflow = false
    rw [c3p77_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_77).overflow = false
    rw [c3p77_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_77).overflow = false
    rw [c3p77_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_77).overflow = false
    rw [c3p77_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_77).overflow = false
    rw [c3p77_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_77).overflow = false
    rw [c3p77_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_77).overflow = false
    rw [c3p77_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_77).overflow = false
    rw [c3p77_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_77).overflow = false
    rw [c3p77_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_77).overflow = false
    rw [c3p77_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_77).overflow = false
    rw [c3p77_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_77).overflow = false
    rw [c3p77_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_77).overflow = false
    rw [c3p77_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_77).overflow = false
    rw [c3p77_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_77).overflow = false
    rw [c3p77_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_77).overflow = false
    rw [c3p77_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_77).overflow = false
    rw [c3p77_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_77).overflow = false
    rw [c3p77_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_77).overflow = false
    rw [c3p77_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_77).overflow = false
    rw [c3p77_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_77) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_77).overflow = false
    rw [c3p77_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 78. -/
def start_3_78 : Level := canon clock3 78

checkpoints c3p78 := sched3 from start_3_78

theorem period_3_78 : Period clock3 78 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_78 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p78_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_78).overflow = false
    rw [c3p78_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_78).overflow = false
    rw [c3p78_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_78).overflow = false
    rw [c3p78_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_78).overflow = false
    rw [c3p78_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_78).overflow = false
    rw [c3p78_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_78).overflow = false
    rw [c3p78_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_78).overflow = false
    rw [c3p78_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_78).overflow = false
    rw [c3p78_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_78).overflow = false
    rw [c3p78_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_78).overflow = false
    rw [c3p78_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_78).overflow = false
    rw [c3p78_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_78).overflow = false
    rw [c3p78_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_78).overflow = false
    rw [c3p78_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_78).overflow = false
    rw [c3p78_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_78).overflow = false
    rw [c3p78_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_78).overflow = false
    rw [c3p78_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_78).overflow = false
    rw [c3p78_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_78).overflow = false
    rw [c3p78_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_78).overflow = false
    rw [c3p78_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_78).overflow = false
    rw [c3p78_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_78).overflow = false
    rw [c3p78_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_78).overflow = false
    rw [c3p78_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_78).overflow = false
    rw [c3p78_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_78).overflow = false
    rw [c3p78_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_78).overflow = false
    rw [c3p78_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_78).overflow = false
    rw [c3p78_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_78).overflow = false
    rw [c3p78_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_78).overflow = false
    rw [c3p78_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_78).overflow = false
    rw [c3p78_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_78).overflow = false
    rw [c3p78_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_78).overflow = false
    rw [c3p78_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_78).overflow = false
    rw [c3p78_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_78).overflow = false
    rw [c3p78_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_78).overflow = false
    rw [c3p78_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_78) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_78).overflow = false
    rw [c3p78_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 79. -/
def start_3_79 : Level := canon clock3 79

checkpoints c3p79 := sched3 from start_3_79

theorem period_3_79 : Period clock3 79 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_79 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p79_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_79).overflow = false
    rw [c3p79_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_79).overflow = false
    rw [c3p79_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_79).overflow = false
    rw [c3p79_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_79).overflow = false
    rw [c3p79_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_79).overflow = false
    rw [c3p79_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_79).overflow = false
    rw [c3p79_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_79).overflow = false
    rw [c3p79_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_79).overflow = false
    rw [c3p79_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_79).overflow = false
    rw [c3p79_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_79).overflow = false
    rw [c3p79_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_79).overflow = false
    rw [c3p79_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_79).overflow = false
    rw [c3p79_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_79).overflow = false
    rw [c3p79_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_79).overflow = false
    rw [c3p79_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_79).overflow = false
    rw [c3p79_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_79).overflow = false
    rw [c3p79_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_79).overflow = false
    rw [c3p79_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_79).overflow = false
    rw [c3p79_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_79).overflow = false
    rw [c3p79_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_79).overflow = false
    rw [c3p79_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_79).overflow = false
    rw [c3p79_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_79).overflow = false
    rw [c3p79_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_79).overflow = false
    rw [c3p79_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_79).overflow = false
    rw [c3p79_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_79).overflow = false
    rw [c3p79_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_79).overflow = false
    rw [c3p79_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_79).overflow = false
    rw [c3p79_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_79).overflow = false
    rw [c3p79_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_79).overflow = false
    rw [c3p79_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_79).overflow = false
    rw [c3p79_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_79).overflow = false
    rw [c3p79_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_79).overflow = false
    rw [c3p79_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_79).overflow = false
    rw [c3p79_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_79).overflow = false
    rw [c3p79_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_79) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_79).overflow = false
    rw [c3p79_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 80. -/
def start_3_80 : Level := canon clock3 80

checkpoints c3p80 := sched3 from start_3_80

theorem period_3_80 : Period clock3 80 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_80 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p80_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_80).overflow = false
    rw [c3p80_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_80).overflow = false
    rw [c3p80_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_80).overflow = false
    rw [c3p80_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_80).overflow = false
    rw [c3p80_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_80).overflow = false
    rw [c3p80_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_80).overflow = false
    rw [c3p80_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_80).overflow = false
    rw [c3p80_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_80).overflow = false
    rw [c3p80_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_80).overflow = false
    rw [c3p80_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_80).overflow = false
    rw [c3p80_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_80).overflow = false
    rw [c3p80_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_80).overflow = false
    rw [c3p80_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_80).overflow = false
    rw [c3p80_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_80).overflow = false
    rw [c3p80_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_80).overflow = false
    rw [c3p80_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_80).overflow = false
    rw [c3p80_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_80).overflow = false
    rw [c3p80_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_80).overflow = false
    rw [c3p80_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_80).overflow = false
    rw [c3p80_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_80).overflow = false
    rw [c3p80_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_80).overflow = false
    rw [c3p80_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_80).overflow = false
    rw [c3p80_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_80).overflow = false
    rw [c3p80_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_80).overflow = false
    rw [c3p80_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_80).overflow = false
    rw [c3p80_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_80).overflow = false
    rw [c3p80_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_80).overflow = false
    rw [c3p80_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_80).overflow = false
    rw [c3p80_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_80).overflow = false
    rw [c3p80_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_80).overflow = false
    rw [c3p80_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_80).overflow = false
    rw [c3p80_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_80).overflow = false
    rw [c3p80_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_80).overflow = false
    rw [c3p80_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_80).overflow = false
    rw [c3p80_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_80) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_80).overflow = false
    rw [c3p80_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 81. -/
def start_3_81 : Level := canon clock3 81

checkpoints c3p81 := sched3 from start_3_81

theorem period_3_81 : Period clock3 81 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_81 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p81_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_81).overflow = false
    rw [c3p81_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_81).overflow = false
    rw [c3p81_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_81).overflow = false
    rw [c3p81_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_81).overflow = false
    rw [c3p81_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_81).overflow = false
    rw [c3p81_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_81).overflow = false
    rw [c3p81_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_81).overflow = false
    rw [c3p81_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_81).overflow = false
    rw [c3p81_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_81).overflow = false
    rw [c3p81_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_81).overflow = false
    rw [c3p81_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_81).overflow = false
    rw [c3p81_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_81).overflow = false
    rw [c3p81_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_81).overflow = false
    rw [c3p81_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_81).overflow = false
    rw [c3p81_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_81).overflow = false
    rw [c3p81_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_81).overflow = false
    rw [c3p81_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_81).overflow = false
    rw [c3p81_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_81).overflow = false
    rw [c3p81_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_81).overflow = false
    rw [c3p81_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_81).overflow = false
    rw [c3p81_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_81).overflow = false
    rw [c3p81_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_81).overflow = false
    rw [c3p81_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_81).overflow = false
    rw [c3p81_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_81).overflow = false
    rw [c3p81_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_81).overflow = false
    rw [c3p81_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_81).overflow = false
    rw [c3p81_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_81).overflow = false
    rw [c3p81_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_81).overflow = false
    rw [c3p81_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_81).overflow = false
    rw [c3p81_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_81).overflow = false
    rw [c3p81_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_81).overflow = false
    rw [c3p81_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_81).overflow = false
    rw [c3p81_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_81).overflow = false
    rw [c3p81_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_81).overflow = false
    rw [c3p81_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_81) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_81).overflow = false
    rw [c3p81_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 82. -/
def start_3_82 : Level := canon clock3 82

checkpoints c3p82 := sched3 from start_3_82

theorem period_3_82 : Period clock3 82 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_82 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p82_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_82).overflow = false
    rw [c3p82_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_82).overflow = false
    rw [c3p82_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_82).overflow = false
    rw [c3p82_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_82).overflow = false
    rw [c3p82_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_82).overflow = false
    rw [c3p82_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_82).overflow = false
    rw [c3p82_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_82).overflow = false
    rw [c3p82_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_82).overflow = false
    rw [c3p82_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_82).overflow = false
    rw [c3p82_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_82).overflow = false
    rw [c3p82_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_82).overflow = false
    rw [c3p82_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_82).overflow = false
    rw [c3p82_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_82).overflow = false
    rw [c3p82_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_82).overflow = false
    rw [c3p82_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_82).overflow = false
    rw [c3p82_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_82).overflow = false
    rw [c3p82_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_82).overflow = false
    rw [c3p82_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_82).overflow = false
    rw [c3p82_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_82).overflow = false
    rw [c3p82_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_82).overflow = false
    rw [c3p82_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_82).overflow = false
    rw [c3p82_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_82).overflow = false
    rw [c3p82_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_82).overflow = false
    rw [c3p82_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_82).overflow = false
    rw [c3p82_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_82).overflow = false
    rw [c3p82_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_82).overflow = false
    rw [c3p82_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_82).overflow = false
    rw [c3p82_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_82).overflow = false
    rw [c3p82_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_82).overflow = false
    rw [c3p82_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_82).overflow = false
    rw [c3p82_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_82).overflow = false
    rw [c3p82_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_82).overflow = false
    rw [c3p82_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_82).overflow = false
    rw [c3p82_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_82).overflow = false
    rw [c3p82_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_82) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_82).overflow = false
    rw [c3p82_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 83. -/
def start_3_83 : Level := canon clock3 83

checkpoints c3p83 := sched3 from start_3_83

theorem period_3_83 : Period clock3 83 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_83 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p83_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_83).overflow = false
    rw [c3p83_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_83).overflow = false
    rw [c3p83_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_83).overflow = false
    rw [c3p83_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_83).overflow = false
    rw [c3p83_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_83).overflow = false
    rw [c3p83_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_83).overflow = false
    rw [c3p83_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_83).overflow = false
    rw [c3p83_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_83).overflow = false
    rw [c3p83_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_83).overflow = false
    rw [c3p83_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_83).overflow = false
    rw [c3p83_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_83).overflow = false
    rw [c3p83_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_83).overflow = false
    rw [c3p83_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_83).overflow = false
    rw [c3p83_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_83).overflow = false
    rw [c3p83_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_83).overflow = false
    rw [c3p83_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_83).overflow = false
    rw [c3p83_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_83).overflow = false
    rw [c3p83_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_83).overflow = false
    rw [c3p83_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_83).overflow = false
    rw [c3p83_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_83).overflow = false
    rw [c3p83_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_83).overflow = false
    rw [c3p83_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_83).overflow = false
    rw [c3p83_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_83).overflow = false
    rw [c3p83_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_83).overflow = false
    rw [c3p83_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_83).overflow = false
    rw [c3p83_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_83).overflow = false
    rw [c3p83_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_83).overflow = false
    rw [c3p83_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_83).overflow = false
    rw [c3p83_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_83).overflow = false
    rw [c3p83_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_83).overflow = false
    rw [c3p83_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_83).overflow = false
    rw [c3p83_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_83).overflow = false
    rw [c3p83_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_83).overflow = false
    rw [c3p83_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_83).overflow = false
    rw [c3p83_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_83) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_83).overflow = false
    rw [c3p83_run_35]
    circuit_decide

theorem periods_3_72 (j : ℕ) (h1 : 72 ≤ j) (h2 : j < 84) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_72, period_3_73, period_3_74, period_3_75, period_3_76, period_3_77, period_3_78,
    period_3_79, period_3_80, period_3_81, period_3_82, period_3_83]

assert_standard_axioms periods_3_72

end Redstone.Exhaustive.HopperClock
