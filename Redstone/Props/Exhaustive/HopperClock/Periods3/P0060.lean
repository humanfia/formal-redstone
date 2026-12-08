import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `60 ≤ j < 72` (`periods_3_60`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 60. -/
def start_3_60 : Level := canon clock3 60

checkpoints c3p60 := sched3 from start_3_60

theorem period_3_60 : Period clock3 60 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_60 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p60_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_60).overflow = false
    rw [c3p60_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_60).overflow = false
    rw [c3p60_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_60).overflow = false
    rw [c3p60_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_60).overflow = false
    rw [c3p60_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_60).overflow = false
    rw [c3p60_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_60).overflow = false
    rw [c3p60_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_60).overflow = false
    rw [c3p60_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_60).overflow = false
    rw [c3p60_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_60).overflow = false
    rw [c3p60_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_60).overflow = false
    rw [c3p60_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_60).overflow = false
    rw [c3p60_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_60).overflow = false
    rw [c3p60_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_60).overflow = false
    rw [c3p60_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_60).overflow = false
    rw [c3p60_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_60).overflow = false
    rw [c3p60_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_60).overflow = false
    rw [c3p60_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_60).overflow = false
    rw [c3p60_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_60).overflow = false
    rw [c3p60_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_60).overflow = false
    rw [c3p60_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_60).overflow = false
    rw [c3p60_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_60).overflow = false
    rw [c3p60_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_60).overflow = false
    rw [c3p60_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_60).overflow = false
    rw [c3p60_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_60).overflow = false
    rw [c3p60_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_60).overflow = false
    rw [c3p60_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_60).overflow = false
    rw [c3p60_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_60).overflow = false
    rw [c3p60_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_60).overflow = false
    rw [c3p60_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_60).overflow = false
    rw [c3p60_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_60).overflow = false
    rw [c3p60_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_60).overflow = false
    rw [c3p60_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_60).overflow = false
    rw [c3p60_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_60).overflow = false
    rw [c3p60_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_60).overflow = false
    rw [c3p60_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_60) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_60).overflow = false
    rw [c3p60_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 61. -/
def start_3_61 : Level := canon clock3 61

checkpoints c3p61 := sched3 from start_3_61

theorem period_3_61 : Period clock3 61 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_61 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p61_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_61).overflow = false
    rw [c3p61_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_61).overflow = false
    rw [c3p61_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_61).overflow = false
    rw [c3p61_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_61).overflow = false
    rw [c3p61_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_61).overflow = false
    rw [c3p61_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_61).overflow = false
    rw [c3p61_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_61).overflow = false
    rw [c3p61_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_61).overflow = false
    rw [c3p61_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_61).overflow = false
    rw [c3p61_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_61).overflow = false
    rw [c3p61_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_61).overflow = false
    rw [c3p61_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_61).overflow = false
    rw [c3p61_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_61).overflow = false
    rw [c3p61_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_61).overflow = false
    rw [c3p61_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_61).overflow = false
    rw [c3p61_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_61).overflow = false
    rw [c3p61_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_61).overflow = false
    rw [c3p61_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_61).overflow = false
    rw [c3p61_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_61).overflow = false
    rw [c3p61_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_61).overflow = false
    rw [c3p61_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_61).overflow = false
    rw [c3p61_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_61).overflow = false
    rw [c3p61_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_61).overflow = false
    rw [c3p61_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_61).overflow = false
    rw [c3p61_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_61).overflow = false
    rw [c3p61_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_61).overflow = false
    rw [c3p61_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_61).overflow = false
    rw [c3p61_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_61).overflow = false
    rw [c3p61_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_61).overflow = false
    rw [c3p61_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_61).overflow = false
    rw [c3p61_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_61).overflow = false
    rw [c3p61_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_61).overflow = false
    rw [c3p61_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_61).overflow = false
    rw [c3p61_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_61).overflow = false
    rw [c3p61_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_61) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_61).overflow = false
    rw [c3p61_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 62. -/
def start_3_62 : Level := canon clock3 62

checkpoints c3p62 := sched3 from start_3_62

theorem period_3_62 : Period clock3 62 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_62 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p62_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_62).overflow = false
    rw [c3p62_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_62).overflow = false
    rw [c3p62_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_62).overflow = false
    rw [c3p62_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_62).overflow = false
    rw [c3p62_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_62).overflow = false
    rw [c3p62_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_62).overflow = false
    rw [c3p62_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_62).overflow = false
    rw [c3p62_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_62).overflow = false
    rw [c3p62_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_62).overflow = false
    rw [c3p62_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_62).overflow = false
    rw [c3p62_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_62).overflow = false
    rw [c3p62_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_62).overflow = false
    rw [c3p62_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_62).overflow = false
    rw [c3p62_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_62).overflow = false
    rw [c3p62_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_62).overflow = false
    rw [c3p62_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_62).overflow = false
    rw [c3p62_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_62).overflow = false
    rw [c3p62_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_62).overflow = false
    rw [c3p62_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_62).overflow = false
    rw [c3p62_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_62).overflow = false
    rw [c3p62_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_62).overflow = false
    rw [c3p62_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_62).overflow = false
    rw [c3p62_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_62).overflow = false
    rw [c3p62_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_62).overflow = false
    rw [c3p62_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_62).overflow = false
    rw [c3p62_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_62).overflow = false
    rw [c3p62_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_62).overflow = false
    rw [c3p62_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_62).overflow = false
    rw [c3p62_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_62).overflow = false
    rw [c3p62_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_62).overflow = false
    rw [c3p62_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_62).overflow = false
    rw [c3p62_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_62).overflow = false
    rw [c3p62_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_62).overflow = false
    rw [c3p62_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_62).overflow = false
    rw [c3p62_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_62) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_62).overflow = false
    rw [c3p62_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 63. -/
def start_3_63 : Level := canon clock3 63

checkpoints c3p63 := sched3 from start_3_63

theorem period_3_63 : Period clock3 63 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_63 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p63_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_63).overflow = false
    rw [c3p63_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_63).overflow = false
    rw [c3p63_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_63).overflow = false
    rw [c3p63_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_63).overflow = false
    rw [c3p63_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_63).overflow = false
    rw [c3p63_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_63).overflow = false
    rw [c3p63_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_63).overflow = false
    rw [c3p63_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_63).overflow = false
    rw [c3p63_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_63).overflow = false
    rw [c3p63_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_63).overflow = false
    rw [c3p63_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_63).overflow = false
    rw [c3p63_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_63).overflow = false
    rw [c3p63_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_63).overflow = false
    rw [c3p63_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_63).overflow = false
    rw [c3p63_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_63).overflow = false
    rw [c3p63_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_63).overflow = false
    rw [c3p63_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_63).overflow = false
    rw [c3p63_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_63).overflow = false
    rw [c3p63_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_63).overflow = false
    rw [c3p63_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_63).overflow = false
    rw [c3p63_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_63).overflow = false
    rw [c3p63_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_63).overflow = false
    rw [c3p63_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_63).overflow = false
    rw [c3p63_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_63).overflow = false
    rw [c3p63_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_63).overflow = false
    rw [c3p63_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_63).overflow = false
    rw [c3p63_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_63).overflow = false
    rw [c3p63_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_63).overflow = false
    rw [c3p63_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_63).overflow = false
    rw [c3p63_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_63).overflow = false
    rw [c3p63_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_63).overflow = false
    rw [c3p63_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_63).overflow = false
    rw [c3p63_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_63).overflow = false
    rw [c3p63_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_63).overflow = false
    rw [c3p63_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_63) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_63).overflow = false
    rw [c3p63_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 64. -/
def start_3_64 : Level := canon clock3 64

checkpoints c3p64 := sched3 from start_3_64

theorem period_3_64 : Period clock3 64 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_64 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p64_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_64).overflow = false
    rw [c3p64_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_64).overflow = false
    rw [c3p64_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_64).overflow = false
    rw [c3p64_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_64).overflow = false
    rw [c3p64_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_64).overflow = false
    rw [c3p64_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_64).overflow = false
    rw [c3p64_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_64).overflow = false
    rw [c3p64_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_64).overflow = false
    rw [c3p64_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_64).overflow = false
    rw [c3p64_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_64).overflow = false
    rw [c3p64_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_64).overflow = false
    rw [c3p64_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_64).overflow = false
    rw [c3p64_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_64).overflow = false
    rw [c3p64_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_64).overflow = false
    rw [c3p64_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_64).overflow = false
    rw [c3p64_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_64).overflow = false
    rw [c3p64_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_64).overflow = false
    rw [c3p64_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_64).overflow = false
    rw [c3p64_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_64).overflow = false
    rw [c3p64_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_64).overflow = false
    rw [c3p64_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_64).overflow = false
    rw [c3p64_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_64).overflow = false
    rw [c3p64_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_64).overflow = false
    rw [c3p64_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_64).overflow = false
    rw [c3p64_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_64).overflow = false
    rw [c3p64_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_64).overflow = false
    rw [c3p64_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_64).overflow = false
    rw [c3p64_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_64).overflow = false
    rw [c3p64_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_64).overflow = false
    rw [c3p64_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_64).overflow = false
    rw [c3p64_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_64).overflow = false
    rw [c3p64_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_64).overflow = false
    rw [c3p64_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_64).overflow = false
    rw [c3p64_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_64).overflow = false
    rw [c3p64_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_64) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_64).overflow = false
    rw [c3p64_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 65. -/
def start_3_65 : Level := canon clock3 65

checkpoints c3p65 := sched3 from start_3_65

theorem period_3_65 : Period clock3 65 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_65 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p65_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_65).overflow = false
    rw [c3p65_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_65).overflow = false
    rw [c3p65_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_65).overflow = false
    rw [c3p65_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_65).overflow = false
    rw [c3p65_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_65).overflow = false
    rw [c3p65_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_65).overflow = false
    rw [c3p65_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_65).overflow = false
    rw [c3p65_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_65).overflow = false
    rw [c3p65_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_65).overflow = false
    rw [c3p65_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_65).overflow = false
    rw [c3p65_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_65).overflow = false
    rw [c3p65_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_65).overflow = false
    rw [c3p65_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_65).overflow = false
    rw [c3p65_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_65).overflow = false
    rw [c3p65_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_65).overflow = false
    rw [c3p65_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_65).overflow = false
    rw [c3p65_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_65).overflow = false
    rw [c3p65_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_65).overflow = false
    rw [c3p65_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_65).overflow = false
    rw [c3p65_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_65).overflow = false
    rw [c3p65_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_65).overflow = false
    rw [c3p65_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_65).overflow = false
    rw [c3p65_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_65).overflow = false
    rw [c3p65_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_65).overflow = false
    rw [c3p65_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_65).overflow = false
    rw [c3p65_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_65).overflow = false
    rw [c3p65_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_65).overflow = false
    rw [c3p65_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_65).overflow = false
    rw [c3p65_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_65).overflow = false
    rw [c3p65_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_65).overflow = false
    rw [c3p65_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_65).overflow = false
    rw [c3p65_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_65).overflow = false
    rw [c3p65_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_65).overflow = false
    rw [c3p65_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_65).overflow = false
    rw [c3p65_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_65) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_65).overflow = false
    rw [c3p65_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 66. -/
def start_3_66 : Level := canon clock3 66

checkpoints c3p66 := sched3 from start_3_66

theorem period_3_66 : Period clock3 66 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_66 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p66_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_66).overflow = false
    rw [c3p66_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_66).overflow = false
    rw [c3p66_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_66).overflow = false
    rw [c3p66_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_66).overflow = false
    rw [c3p66_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_66).overflow = false
    rw [c3p66_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_66).overflow = false
    rw [c3p66_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_66).overflow = false
    rw [c3p66_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_66).overflow = false
    rw [c3p66_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_66).overflow = false
    rw [c3p66_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_66).overflow = false
    rw [c3p66_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_66).overflow = false
    rw [c3p66_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_66).overflow = false
    rw [c3p66_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_66).overflow = false
    rw [c3p66_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_66).overflow = false
    rw [c3p66_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_66).overflow = false
    rw [c3p66_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_66).overflow = false
    rw [c3p66_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_66).overflow = false
    rw [c3p66_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_66).overflow = false
    rw [c3p66_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_66).overflow = false
    rw [c3p66_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_66).overflow = false
    rw [c3p66_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_66).overflow = false
    rw [c3p66_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_66).overflow = false
    rw [c3p66_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_66).overflow = false
    rw [c3p66_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_66).overflow = false
    rw [c3p66_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_66).overflow = false
    rw [c3p66_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_66).overflow = false
    rw [c3p66_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_66).overflow = false
    rw [c3p66_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_66).overflow = false
    rw [c3p66_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_66).overflow = false
    rw [c3p66_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_66).overflow = false
    rw [c3p66_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_66).overflow = false
    rw [c3p66_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_66).overflow = false
    rw [c3p66_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_66).overflow = false
    rw [c3p66_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_66).overflow = false
    rw [c3p66_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_66) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_66).overflow = false
    rw [c3p66_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 67. -/
def start_3_67 : Level := canon clock3 67

checkpoints c3p67 := sched3 from start_3_67

theorem period_3_67 : Period clock3 67 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_67 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p67_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_67).overflow = false
    rw [c3p67_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_67).overflow = false
    rw [c3p67_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_67).overflow = false
    rw [c3p67_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_67).overflow = false
    rw [c3p67_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_67).overflow = false
    rw [c3p67_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_67).overflow = false
    rw [c3p67_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_67).overflow = false
    rw [c3p67_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_67).overflow = false
    rw [c3p67_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_67).overflow = false
    rw [c3p67_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_67).overflow = false
    rw [c3p67_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_67).overflow = false
    rw [c3p67_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_67).overflow = false
    rw [c3p67_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_67).overflow = false
    rw [c3p67_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_67).overflow = false
    rw [c3p67_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_67).overflow = false
    rw [c3p67_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_67).overflow = false
    rw [c3p67_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_67).overflow = false
    rw [c3p67_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_67).overflow = false
    rw [c3p67_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_67).overflow = false
    rw [c3p67_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_67).overflow = false
    rw [c3p67_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_67).overflow = false
    rw [c3p67_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_67).overflow = false
    rw [c3p67_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_67).overflow = false
    rw [c3p67_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_67).overflow = false
    rw [c3p67_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_67).overflow = false
    rw [c3p67_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_67).overflow = false
    rw [c3p67_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_67).overflow = false
    rw [c3p67_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_67).overflow = false
    rw [c3p67_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_67).overflow = false
    rw [c3p67_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_67).overflow = false
    rw [c3p67_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_67).overflow = false
    rw [c3p67_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_67).overflow = false
    rw [c3p67_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_67).overflow = false
    rw [c3p67_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_67).overflow = false
    rw [c3p67_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_67) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_67).overflow = false
    rw [c3p67_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 68. -/
def start_3_68 : Level := canon clock3 68

checkpoints c3p68 := sched3 from start_3_68

theorem period_3_68 : Period clock3 68 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_68 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p68_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_68).overflow = false
    rw [c3p68_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_68).overflow = false
    rw [c3p68_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_68).overflow = false
    rw [c3p68_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_68).overflow = false
    rw [c3p68_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_68).overflow = false
    rw [c3p68_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_68).overflow = false
    rw [c3p68_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_68).overflow = false
    rw [c3p68_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_68).overflow = false
    rw [c3p68_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_68).overflow = false
    rw [c3p68_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_68).overflow = false
    rw [c3p68_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_68).overflow = false
    rw [c3p68_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_68).overflow = false
    rw [c3p68_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_68).overflow = false
    rw [c3p68_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_68).overflow = false
    rw [c3p68_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_68).overflow = false
    rw [c3p68_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_68).overflow = false
    rw [c3p68_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_68).overflow = false
    rw [c3p68_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_68).overflow = false
    rw [c3p68_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_68).overflow = false
    rw [c3p68_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_68).overflow = false
    rw [c3p68_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_68).overflow = false
    rw [c3p68_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_68).overflow = false
    rw [c3p68_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_68).overflow = false
    rw [c3p68_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_68).overflow = false
    rw [c3p68_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_68).overflow = false
    rw [c3p68_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_68).overflow = false
    rw [c3p68_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_68).overflow = false
    rw [c3p68_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_68).overflow = false
    rw [c3p68_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_68).overflow = false
    rw [c3p68_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_68).overflow = false
    rw [c3p68_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_68).overflow = false
    rw [c3p68_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_68).overflow = false
    rw [c3p68_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_68).overflow = false
    rw [c3p68_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_68).overflow = false
    rw [c3p68_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_68) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_68).overflow = false
    rw [c3p68_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 69. -/
def start_3_69 : Level := canon clock3 69

checkpoints c3p69 := sched3 from start_3_69

theorem period_3_69 : Period clock3 69 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_69 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p69_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_69).overflow = false
    rw [c3p69_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_69).overflow = false
    rw [c3p69_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_69).overflow = false
    rw [c3p69_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_69).overflow = false
    rw [c3p69_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_69).overflow = false
    rw [c3p69_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_69).overflow = false
    rw [c3p69_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_69).overflow = false
    rw [c3p69_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_69).overflow = false
    rw [c3p69_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_69).overflow = false
    rw [c3p69_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_69).overflow = false
    rw [c3p69_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_69).overflow = false
    rw [c3p69_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_69).overflow = false
    rw [c3p69_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_69).overflow = false
    rw [c3p69_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_69).overflow = false
    rw [c3p69_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_69).overflow = false
    rw [c3p69_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_69).overflow = false
    rw [c3p69_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_69).overflow = false
    rw [c3p69_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_69).overflow = false
    rw [c3p69_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_69).overflow = false
    rw [c3p69_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_69).overflow = false
    rw [c3p69_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_69).overflow = false
    rw [c3p69_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_69).overflow = false
    rw [c3p69_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_69).overflow = false
    rw [c3p69_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_69).overflow = false
    rw [c3p69_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_69).overflow = false
    rw [c3p69_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_69).overflow = false
    rw [c3p69_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_69).overflow = false
    rw [c3p69_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_69).overflow = false
    rw [c3p69_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_69).overflow = false
    rw [c3p69_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_69).overflow = false
    rw [c3p69_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_69).overflow = false
    rw [c3p69_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_69).overflow = false
    rw [c3p69_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_69).overflow = false
    rw [c3p69_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_69).overflow = false
    rw [c3p69_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_69) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_69).overflow = false
    rw [c3p69_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 70. -/
def start_3_70 : Level := canon clock3 70

checkpoints c3p70 := sched3 from start_3_70

theorem period_3_70 : Period clock3 70 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_70 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p70_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_70).overflow = false
    rw [c3p70_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_70).overflow = false
    rw [c3p70_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_70).overflow = false
    rw [c3p70_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_70).overflow = false
    rw [c3p70_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_70).overflow = false
    rw [c3p70_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_70).overflow = false
    rw [c3p70_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_70).overflow = false
    rw [c3p70_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_70).overflow = false
    rw [c3p70_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_70).overflow = false
    rw [c3p70_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_70).overflow = false
    rw [c3p70_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_70).overflow = false
    rw [c3p70_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_70).overflow = false
    rw [c3p70_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_70).overflow = false
    rw [c3p70_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_70).overflow = false
    rw [c3p70_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_70).overflow = false
    rw [c3p70_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_70).overflow = false
    rw [c3p70_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_70).overflow = false
    rw [c3p70_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_70).overflow = false
    rw [c3p70_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_70).overflow = false
    rw [c3p70_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_70).overflow = false
    rw [c3p70_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_70).overflow = false
    rw [c3p70_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_70).overflow = false
    rw [c3p70_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_70).overflow = false
    rw [c3p70_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_70).overflow = false
    rw [c3p70_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_70).overflow = false
    rw [c3p70_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_70).overflow = false
    rw [c3p70_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_70).overflow = false
    rw [c3p70_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_70).overflow = false
    rw [c3p70_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_70).overflow = false
    rw [c3p70_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_70).overflow = false
    rw [c3p70_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_70).overflow = false
    rw [c3p70_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_70).overflow = false
    rw [c3p70_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_70).overflow = false
    rw [c3p70_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_70).overflow = false
    rw [c3p70_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_70) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_70).overflow = false
    rw [c3p70_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 71. -/
def start_3_71 : Level := canon clock3 71

checkpoints c3p71 := sched3 from start_3_71

theorem period_3_71 : Period clock3 71 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_71 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p71_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_71).overflow = false
    rw [c3p71_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_71).overflow = false
    rw [c3p71_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_71).overflow = false
    rw [c3p71_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_71).overflow = false
    rw [c3p71_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_71).overflow = false
    rw [c3p71_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_71).overflow = false
    rw [c3p71_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_71).overflow = false
    rw [c3p71_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_71).overflow = false
    rw [c3p71_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_71).overflow = false
    rw [c3p71_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_71).overflow = false
    rw [c3p71_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_71).overflow = false
    rw [c3p71_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_71).overflow = false
    rw [c3p71_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_71).overflow = false
    rw [c3p71_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_71).overflow = false
    rw [c3p71_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_71).overflow = false
    rw [c3p71_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_71).overflow = false
    rw [c3p71_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_71).overflow = false
    rw [c3p71_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_71).overflow = false
    rw [c3p71_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_71).overflow = false
    rw [c3p71_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_71).overflow = false
    rw [c3p71_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_71).overflow = false
    rw [c3p71_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_71).overflow = false
    rw [c3p71_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_71).overflow = false
    rw [c3p71_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_71).overflow = false
    rw [c3p71_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_71).overflow = false
    rw [c3p71_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_71).overflow = false
    rw [c3p71_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_71).overflow = false
    rw [c3p71_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_71).overflow = false
    rw [c3p71_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_71).overflow = false
    rw [c3p71_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_71).overflow = false
    rw [c3p71_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_71).overflow = false
    rw [c3p71_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_71).overflow = false
    rw [c3p71_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_71).overflow = false
    rw [c3p71_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_71).overflow = false
    rw [c3p71_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_71) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_71).overflow = false
    rw [c3p71_run_35]
    circuit_decide

theorem periods_3_60 (j : ℕ) (h1 : 60 ≤ j) (h2 : j < 72) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_60, period_3_61, period_3_62, period_3_63, period_3_64, period_3_65, period_3_66,
    period_3_67, period_3_68, period_3_69, period_3_70, period_3_71]

assert_standard_axioms periods_3_60

end Redstone.Exhaustive.HopperClock
