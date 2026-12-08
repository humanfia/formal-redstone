import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `108 ≤ j < 120` (`periods_3_108`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 108. -/
def start_3_108 : Level := canon clock3 108

checkpoints c3p108 := sched3 from start_3_108

theorem period_3_108 : Period clock3 108 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_108 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p108_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_108).overflow = false
    rw [c3p108_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_108).overflow = false
    rw [c3p108_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_108).overflow = false
    rw [c3p108_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_108).overflow = false
    rw [c3p108_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_108).overflow = false
    rw [c3p108_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_108).overflow = false
    rw [c3p108_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_108).overflow = false
    rw [c3p108_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_108).overflow = false
    rw [c3p108_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_108).overflow = false
    rw [c3p108_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_108).overflow = false
    rw [c3p108_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_108).overflow = false
    rw [c3p108_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_108).overflow = false
    rw [c3p108_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_108).overflow = false
    rw [c3p108_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_108).overflow = false
    rw [c3p108_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_108).overflow = false
    rw [c3p108_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_108).overflow = false
    rw [c3p108_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_108).overflow = false
    rw [c3p108_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_108).overflow = false
    rw [c3p108_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_108).overflow = false
    rw [c3p108_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_108).overflow = false
    rw [c3p108_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_108).overflow = false
    rw [c3p108_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_108).overflow = false
    rw [c3p108_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_108).overflow = false
    rw [c3p108_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_108).overflow = false
    rw [c3p108_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_108).overflow = false
    rw [c3p108_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_108).overflow = false
    rw [c3p108_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_108).overflow = false
    rw [c3p108_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_108).overflow = false
    rw [c3p108_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_108).overflow = false
    rw [c3p108_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_108).overflow = false
    rw [c3p108_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_108).overflow = false
    rw [c3p108_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_108).overflow = false
    rw [c3p108_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_108).overflow = false
    rw [c3p108_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_108).overflow = false
    rw [c3p108_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_108) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_108).overflow = false
    rw [c3p108_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 109. -/
def start_3_109 : Level := canon clock3 109

checkpoints c3p109 := sched3 from start_3_109

theorem period_3_109 : Period clock3 109 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_109 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p109_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_109).overflow = false
    rw [c3p109_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_109).overflow = false
    rw [c3p109_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_109).overflow = false
    rw [c3p109_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_109).overflow = false
    rw [c3p109_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_109).overflow = false
    rw [c3p109_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_109).overflow = false
    rw [c3p109_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_109).overflow = false
    rw [c3p109_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_109).overflow = false
    rw [c3p109_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_109).overflow = false
    rw [c3p109_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_109).overflow = false
    rw [c3p109_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_109).overflow = false
    rw [c3p109_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_109).overflow = false
    rw [c3p109_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_109).overflow = false
    rw [c3p109_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_109).overflow = false
    rw [c3p109_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_109).overflow = false
    rw [c3p109_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_109).overflow = false
    rw [c3p109_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_109).overflow = false
    rw [c3p109_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_109).overflow = false
    rw [c3p109_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_109).overflow = false
    rw [c3p109_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_109).overflow = false
    rw [c3p109_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_109).overflow = false
    rw [c3p109_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_109).overflow = false
    rw [c3p109_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_109).overflow = false
    rw [c3p109_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_109).overflow = false
    rw [c3p109_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_109).overflow = false
    rw [c3p109_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_109).overflow = false
    rw [c3p109_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_109).overflow = false
    rw [c3p109_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_109).overflow = false
    rw [c3p109_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_109).overflow = false
    rw [c3p109_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_109).overflow = false
    rw [c3p109_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_109).overflow = false
    rw [c3p109_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_109).overflow = false
    rw [c3p109_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_109).overflow = false
    rw [c3p109_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_109).overflow = false
    rw [c3p109_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_109) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_109).overflow = false
    rw [c3p109_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 110. -/
def start_3_110 : Level := canon clock3 110

checkpoints c3p110 := sched3 from start_3_110

theorem period_3_110 : Period clock3 110 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_110 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p110_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_110).overflow = false
    rw [c3p110_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_110).overflow = false
    rw [c3p110_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_110).overflow = false
    rw [c3p110_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_110).overflow = false
    rw [c3p110_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_110).overflow = false
    rw [c3p110_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_110).overflow = false
    rw [c3p110_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_110).overflow = false
    rw [c3p110_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_110).overflow = false
    rw [c3p110_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_110).overflow = false
    rw [c3p110_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_110).overflow = false
    rw [c3p110_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_110).overflow = false
    rw [c3p110_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_110).overflow = false
    rw [c3p110_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_110).overflow = false
    rw [c3p110_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_110).overflow = false
    rw [c3p110_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_110).overflow = false
    rw [c3p110_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_110).overflow = false
    rw [c3p110_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_110).overflow = false
    rw [c3p110_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_110).overflow = false
    rw [c3p110_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_110).overflow = false
    rw [c3p110_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_110).overflow = false
    rw [c3p110_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_110).overflow = false
    rw [c3p110_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_110).overflow = false
    rw [c3p110_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_110).overflow = false
    rw [c3p110_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_110).overflow = false
    rw [c3p110_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_110).overflow = false
    rw [c3p110_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_110).overflow = false
    rw [c3p110_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_110).overflow = false
    rw [c3p110_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_110).overflow = false
    rw [c3p110_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_110).overflow = false
    rw [c3p110_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_110).overflow = false
    rw [c3p110_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_110).overflow = false
    rw [c3p110_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_110).overflow = false
    rw [c3p110_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_110).overflow = false
    rw [c3p110_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_110).overflow = false
    rw [c3p110_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_110) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_110).overflow = false
    rw [c3p110_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 111. -/
def start_3_111 : Level := canon clock3 111

checkpoints c3p111 := sched3 from start_3_111

theorem period_3_111 : Period clock3 111 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_111 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p111_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_111).overflow = false
    rw [c3p111_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_111).overflow = false
    rw [c3p111_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_111).overflow = false
    rw [c3p111_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_111).overflow = false
    rw [c3p111_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_111).overflow = false
    rw [c3p111_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_111).overflow = false
    rw [c3p111_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_111).overflow = false
    rw [c3p111_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_111).overflow = false
    rw [c3p111_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_111).overflow = false
    rw [c3p111_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_111).overflow = false
    rw [c3p111_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_111).overflow = false
    rw [c3p111_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_111).overflow = false
    rw [c3p111_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_111).overflow = false
    rw [c3p111_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_111).overflow = false
    rw [c3p111_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_111).overflow = false
    rw [c3p111_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_111).overflow = false
    rw [c3p111_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_111).overflow = false
    rw [c3p111_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_111).overflow = false
    rw [c3p111_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_111).overflow = false
    rw [c3p111_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_111).overflow = false
    rw [c3p111_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_111).overflow = false
    rw [c3p111_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_111).overflow = false
    rw [c3p111_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_111).overflow = false
    rw [c3p111_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_111).overflow = false
    rw [c3p111_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_111).overflow = false
    rw [c3p111_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_111).overflow = false
    rw [c3p111_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_111).overflow = false
    rw [c3p111_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_111).overflow = false
    rw [c3p111_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_111).overflow = false
    rw [c3p111_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_111).overflow = false
    rw [c3p111_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_111).overflow = false
    rw [c3p111_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_111).overflow = false
    rw [c3p111_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_111).overflow = false
    rw [c3p111_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_111).overflow = false
    rw [c3p111_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_111) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_111).overflow = false
    rw [c3p111_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 112. -/
def start_3_112 : Level := canon clock3 112

checkpoints c3p112 := sched3 from start_3_112

theorem period_3_112 : Period clock3 112 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_112 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p112_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_112).overflow = false
    rw [c3p112_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_112).overflow = false
    rw [c3p112_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_112).overflow = false
    rw [c3p112_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_112).overflow = false
    rw [c3p112_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_112).overflow = false
    rw [c3p112_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_112).overflow = false
    rw [c3p112_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_112).overflow = false
    rw [c3p112_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_112).overflow = false
    rw [c3p112_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_112).overflow = false
    rw [c3p112_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_112).overflow = false
    rw [c3p112_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_112).overflow = false
    rw [c3p112_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_112).overflow = false
    rw [c3p112_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_112).overflow = false
    rw [c3p112_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_112).overflow = false
    rw [c3p112_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_112).overflow = false
    rw [c3p112_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_112).overflow = false
    rw [c3p112_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_112).overflow = false
    rw [c3p112_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_112).overflow = false
    rw [c3p112_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_112).overflow = false
    rw [c3p112_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_112).overflow = false
    rw [c3p112_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_112).overflow = false
    rw [c3p112_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_112).overflow = false
    rw [c3p112_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_112).overflow = false
    rw [c3p112_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_112).overflow = false
    rw [c3p112_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_112).overflow = false
    rw [c3p112_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_112).overflow = false
    rw [c3p112_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_112).overflow = false
    rw [c3p112_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_112).overflow = false
    rw [c3p112_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_112).overflow = false
    rw [c3p112_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_112).overflow = false
    rw [c3p112_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_112).overflow = false
    rw [c3p112_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_112).overflow = false
    rw [c3p112_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_112).overflow = false
    rw [c3p112_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_112).overflow = false
    rw [c3p112_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_112) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_112).overflow = false
    rw [c3p112_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 113. -/
def start_3_113 : Level := canon clock3 113

checkpoints c3p113 := sched3 from start_3_113

theorem period_3_113 : Period clock3 113 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_113 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p113_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_113).overflow = false
    rw [c3p113_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_113).overflow = false
    rw [c3p113_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_113).overflow = false
    rw [c3p113_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_113).overflow = false
    rw [c3p113_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_113).overflow = false
    rw [c3p113_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_113).overflow = false
    rw [c3p113_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_113).overflow = false
    rw [c3p113_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_113).overflow = false
    rw [c3p113_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_113).overflow = false
    rw [c3p113_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_113).overflow = false
    rw [c3p113_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_113).overflow = false
    rw [c3p113_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_113).overflow = false
    rw [c3p113_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_113).overflow = false
    rw [c3p113_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_113).overflow = false
    rw [c3p113_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_113).overflow = false
    rw [c3p113_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_113).overflow = false
    rw [c3p113_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_113).overflow = false
    rw [c3p113_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_113).overflow = false
    rw [c3p113_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_113).overflow = false
    rw [c3p113_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_113).overflow = false
    rw [c3p113_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_113).overflow = false
    rw [c3p113_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_113).overflow = false
    rw [c3p113_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_113).overflow = false
    rw [c3p113_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_113).overflow = false
    rw [c3p113_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_113).overflow = false
    rw [c3p113_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_113).overflow = false
    rw [c3p113_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_113).overflow = false
    rw [c3p113_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_113).overflow = false
    rw [c3p113_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_113).overflow = false
    rw [c3p113_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_113).overflow = false
    rw [c3p113_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_113).overflow = false
    rw [c3p113_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_113).overflow = false
    rw [c3p113_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_113).overflow = false
    rw [c3p113_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_113).overflow = false
    rw [c3p113_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_113) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_113).overflow = false
    rw [c3p113_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 114. -/
def start_3_114 : Level := canon clock3 114

checkpoints c3p114 := sched3 from start_3_114

theorem period_3_114 : Period clock3 114 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_114 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p114_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_114).overflow = false
    rw [c3p114_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_114).overflow = false
    rw [c3p114_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_114).overflow = false
    rw [c3p114_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_114).overflow = false
    rw [c3p114_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_114).overflow = false
    rw [c3p114_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_114).overflow = false
    rw [c3p114_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_114).overflow = false
    rw [c3p114_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_114).overflow = false
    rw [c3p114_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_114).overflow = false
    rw [c3p114_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_114).overflow = false
    rw [c3p114_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_114).overflow = false
    rw [c3p114_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_114).overflow = false
    rw [c3p114_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_114).overflow = false
    rw [c3p114_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_114).overflow = false
    rw [c3p114_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_114).overflow = false
    rw [c3p114_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_114).overflow = false
    rw [c3p114_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_114).overflow = false
    rw [c3p114_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_114).overflow = false
    rw [c3p114_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_114).overflow = false
    rw [c3p114_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_114).overflow = false
    rw [c3p114_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_114).overflow = false
    rw [c3p114_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_114).overflow = false
    rw [c3p114_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_114).overflow = false
    rw [c3p114_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_114).overflow = false
    rw [c3p114_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_114).overflow = false
    rw [c3p114_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_114).overflow = false
    rw [c3p114_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_114).overflow = false
    rw [c3p114_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_114).overflow = false
    rw [c3p114_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_114).overflow = false
    rw [c3p114_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_114).overflow = false
    rw [c3p114_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_114).overflow = false
    rw [c3p114_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_114).overflow = false
    rw [c3p114_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_114).overflow = false
    rw [c3p114_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_114).overflow = false
    rw [c3p114_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_114) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_114).overflow = false
    rw [c3p114_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 115. -/
def start_3_115 : Level := canon clock3 115

checkpoints c3p115 := sched3 from start_3_115

theorem period_3_115 : Period clock3 115 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_115 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p115_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_115).overflow = false
    rw [c3p115_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_115).overflow = false
    rw [c3p115_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_115).overflow = false
    rw [c3p115_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_115).overflow = false
    rw [c3p115_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_115).overflow = false
    rw [c3p115_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_115).overflow = false
    rw [c3p115_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_115).overflow = false
    rw [c3p115_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_115).overflow = false
    rw [c3p115_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_115).overflow = false
    rw [c3p115_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_115).overflow = false
    rw [c3p115_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_115).overflow = false
    rw [c3p115_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_115).overflow = false
    rw [c3p115_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_115).overflow = false
    rw [c3p115_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_115).overflow = false
    rw [c3p115_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_115).overflow = false
    rw [c3p115_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_115).overflow = false
    rw [c3p115_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_115).overflow = false
    rw [c3p115_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_115).overflow = false
    rw [c3p115_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_115).overflow = false
    rw [c3p115_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_115).overflow = false
    rw [c3p115_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_115).overflow = false
    rw [c3p115_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_115).overflow = false
    rw [c3p115_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_115).overflow = false
    rw [c3p115_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_115).overflow = false
    rw [c3p115_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_115).overflow = false
    rw [c3p115_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_115).overflow = false
    rw [c3p115_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_115).overflow = false
    rw [c3p115_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_115).overflow = false
    rw [c3p115_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_115).overflow = false
    rw [c3p115_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_115).overflow = false
    rw [c3p115_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_115).overflow = false
    rw [c3p115_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_115).overflow = false
    rw [c3p115_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_115).overflow = false
    rw [c3p115_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_115).overflow = false
    rw [c3p115_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_115) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_115).overflow = false
    rw [c3p115_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 116. -/
def start_3_116 : Level := canon clock3 116

checkpoints c3p116 := sched3 from start_3_116

theorem period_3_116 : Period clock3 116 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_116 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p116_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_116).overflow = false
    rw [c3p116_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_116).overflow = false
    rw [c3p116_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_116).overflow = false
    rw [c3p116_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_116).overflow = false
    rw [c3p116_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_116).overflow = false
    rw [c3p116_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_116).overflow = false
    rw [c3p116_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_116).overflow = false
    rw [c3p116_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_116).overflow = false
    rw [c3p116_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_116).overflow = false
    rw [c3p116_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_116).overflow = false
    rw [c3p116_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_116).overflow = false
    rw [c3p116_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_116).overflow = false
    rw [c3p116_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_116).overflow = false
    rw [c3p116_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_116).overflow = false
    rw [c3p116_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_116).overflow = false
    rw [c3p116_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_116).overflow = false
    rw [c3p116_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_116).overflow = false
    rw [c3p116_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_116).overflow = false
    rw [c3p116_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_116).overflow = false
    rw [c3p116_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_116).overflow = false
    rw [c3p116_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_116).overflow = false
    rw [c3p116_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_116).overflow = false
    rw [c3p116_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_116).overflow = false
    rw [c3p116_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_116).overflow = false
    rw [c3p116_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_116).overflow = false
    rw [c3p116_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_116).overflow = false
    rw [c3p116_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_116).overflow = false
    rw [c3p116_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_116).overflow = false
    rw [c3p116_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_116).overflow = false
    rw [c3p116_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_116).overflow = false
    rw [c3p116_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_116).overflow = false
    rw [c3p116_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_116).overflow = false
    rw [c3p116_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_116).overflow = false
    rw [c3p116_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_116).overflow = false
    rw [c3p116_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_116) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_116).overflow = false
    rw [c3p116_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 117. -/
def start_3_117 : Level := canon clock3 117

checkpoints c3p117 := sched3 from start_3_117

theorem period_3_117 : Period clock3 117 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_117 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p117_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_117).overflow = false
    rw [c3p117_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_117).overflow = false
    rw [c3p117_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_117).overflow = false
    rw [c3p117_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_117).overflow = false
    rw [c3p117_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_117).overflow = false
    rw [c3p117_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_117).overflow = false
    rw [c3p117_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_117).overflow = false
    rw [c3p117_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_117).overflow = false
    rw [c3p117_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_117).overflow = false
    rw [c3p117_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_117).overflow = false
    rw [c3p117_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_117).overflow = false
    rw [c3p117_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_117).overflow = false
    rw [c3p117_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_117).overflow = false
    rw [c3p117_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_117).overflow = false
    rw [c3p117_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_117).overflow = false
    rw [c3p117_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_117).overflow = false
    rw [c3p117_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_117).overflow = false
    rw [c3p117_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_117).overflow = false
    rw [c3p117_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_117).overflow = false
    rw [c3p117_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_117).overflow = false
    rw [c3p117_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_117).overflow = false
    rw [c3p117_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_117).overflow = false
    rw [c3p117_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_117).overflow = false
    rw [c3p117_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_117).overflow = false
    rw [c3p117_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_117).overflow = false
    rw [c3p117_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_117).overflow = false
    rw [c3p117_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_117).overflow = false
    rw [c3p117_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_117).overflow = false
    rw [c3p117_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_117).overflow = false
    rw [c3p117_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_117).overflow = false
    rw [c3p117_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_117).overflow = false
    rw [c3p117_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_117).overflow = false
    rw [c3p117_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_117).overflow = false
    rw [c3p117_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_117).overflow = false
    rw [c3p117_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_117) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_117).overflow = false
    rw [c3p117_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 118. -/
def start_3_118 : Level := canon clock3 118

checkpoints c3p118 := sched3 from start_3_118

theorem period_3_118 : Period clock3 118 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_118 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p118_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_118).overflow = false
    rw [c3p118_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_118).overflow = false
    rw [c3p118_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_118).overflow = false
    rw [c3p118_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_118).overflow = false
    rw [c3p118_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_118).overflow = false
    rw [c3p118_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_118).overflow = false
    rw [c3p118_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_118).overflow = false
    rw [c3p118_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_118).overflow = false
    rw [c3p118_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_118).overflow = false
    rw [c3p118_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_118).overflow = false
    rw [c3p118_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_118).overflow = false
    rw [c3p118_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_118).overflow = false
    rw [c3p118_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_118).overflow = false
    rw [c3p118_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_118).overflow = false
    rw [c3p118_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_118).overflow = false
    rw [c3p118_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_118).overflow = false
    rw [c3p118_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_118).overflow = false
    rw [c3p118_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_118).overflow = false
    rw [c3p118_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_118).overflow = false
    rw [c3p118_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_118).overflow = false
    rw [c3p118_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_118).overflow = false
    rw [c3p118_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_118).overflow = false
    rw [c3p118_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_118).overflow = false
    rw [c3p118_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_118).overflow = false
    rw [c3p118_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_118).overflow = false
    rw [c3p118_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_118).overflow = false
    rw [c3p118_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_118).overflow = false
    rw [c3p118_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_118).overflow = false
    rw [c3p118_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_118).overflow = false
    rw [c3p118_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_118).overflow = false
    rw [c3p118_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_118).overflow = false
    rw [c3p118_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_118).overflow = false
    rw [c3p118_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_118).overflow = false
    rw [c3p118_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_118).overflow = false
    rw [c3p118_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_118) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_118).overflow = false
    rw [c3p118_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 119. -/
def start_3_119 : Level := canon clock3 119

checkpoints c3p119 := sched3 from start_3_119

theorem period_3_119 : Period clock3 119 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_119 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p119_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_119).overflow = false
    rw [c3p119_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_119).overflow = false
    rw [c3p119_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_119).overflow = false
    rw [c3p119_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_119).overflow = false
    rw [c3p119_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_119).overflow = false
    rw [c3p119_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_119).overflow = false
    rw [c3p119_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_119).overflow = false
    rw [c3p119_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_119).overflow = false
    rw [c3p119_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_119).overflow = false
    rw [c3p119_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_119).overflow = false
    rw [c3p119_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_119).overflow = false
    rw [c3p119_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_119).overflow = false
    rw [c3p119_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_119).overflow = false
    rw [c3p119_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_119).overflow = false
    rw [c3p119_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_119).overflow = false
    rw [c3p119_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_119).overflow = false
    rw [c3p119_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_119).overflow = false
    rw [c3p119_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_119).overflow = false
    rw [c3p119_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_119).overflow = false
    rw [c3p119_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_119).overflow = false
    rw [c3p119_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_119).overflow = false
    rw [c3p119_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_119).overflow = false
    rw [c3p119_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_119).overflow = false
    rw [c3p119_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_119).overflow = false
    rw [c3p119_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_119).overflow = false
    rw [c3p119_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_119).overflow = false
    rw [c3p119_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_119).overflow = false
    rw [c3p119_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_119).overflow = false
    rw [c3p119_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_119).overflow = false
    rw [c3p119_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_119).overflow = false
    rw [c3p119_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_119).overflow = false
    rw [c3p119_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_119).overflow = false
    rw [c3p119_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_119).overflow = false
    rw [c3p119_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_119).overflow = false
    rw [c3p119_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_119) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_119).overflow = false
    rw [c3p119_run_35]
    circuit_decide

theorem periods_3_108 (j : ℕ) (h1 : 108 ≤ j) (h2 : j < 120) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_108, period_3_109, period_3_110, period_3_111, period_3_112, period_3_113,
    period_3_114, period_3_115, period_3_116, period_3_117, period_3_118, period_3_119]

assert_standard_axioms periods_3_108

end Redstone.Exhaustive.HopperClock
