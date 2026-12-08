import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `48 ≤ j < 60` (`periods_3_48`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 48. -/
def start_3_48 : Level := canon clock3 48

checkpoints c3p48 := sched3 from start_3_48

theorem period_3_48 : Period clock3 48 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_48 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p48_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_48).overflow = false
    rw [c3p48_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_48).overflow = false
    rw [c3p48_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_48).overflow = false
    rw [c3p48_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_48).overflow = false
    rw [c3p48_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_48).overflow = false
    rw [c3p48_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_48).overflow = false
    rw [c3p48_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_48).overflow = false
    rw [c3p48_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_48).overflow = false
    rw [c3p48_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_48).overflow = false
    rw [c3p48_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_48).overflow = false
    rw [c3p48_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_48).overflow = false
    rw [c3p48_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_48).overflow = false
    rw [c3p48_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_48).overflow = false
    rw [c3p48_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_48).overflow = false
    rw [c3p48_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_48).overflow = false
    rw [c3p48_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_48).overflow = false
    rw [c3p48_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_48).overflow = false
    rw [c3p48_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_48).overflow = false
    rw [c3p48_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_48).overflow = false
    rw [c3p48_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_48).overflow = false
    rw [c3p48_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_48).overflow = false
    rw [c3p48_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_48).overflow = false
    rw [c3p48_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_48).overflow = false
    rw [c3p48_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_48).overflow = false
    rw [c3p48_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_48).overflow = false
    rw [c3p48_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_48).overflow = false
    rw [c3p48_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_48).overflow = false
    rw [c3p48_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_48).overflow = false
    rw [c3p48_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_48).overflow = false
    rw [c3p48_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_48).overflow = false
    rw [c3p48_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_48).overflow = false
    rw [c3p48_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_48).overflow = false
    rw [c3p48_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_48).overflow = false
    rw [c3p48_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_48).overflow = false
    rw [c3p48_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_48) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_48).overflow = false
    rw [c3p48_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 49. -/
def start_3_49 : Level := canon clock3 49

checkpoints c3p49 := sched3 from start_3_49

theorem period_3_49 : Period clock3 49 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_49 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p49_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_49).overflow = false
    rw [c3p49_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_49).overflow = false
    rw [c3p49_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_49).overflow = false
    rw [c3p49_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_49).overflow = false
    rw [c3p49_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_49).overflow = false
    rw [c3p49_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_49).overflow = false
    rw [c3p49_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_49).overflow = false
    rw [c3p49_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_49).overflow = false
    rw [c3p49_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_49).overflow = false
    rw [c3p49_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_49).overflow = false
    rw [c3p49_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_49).overflow = false
    rw [c3p49_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_49).overflow = false
    rw [c3p49_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_49).overflow = false
    rw [c3p49_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_49).overflow = false
    rw [c3p49_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_49).overflow = false
    rw [c3p49_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_49).overflow = false
    rw [c3p49_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_49).overflow = false
    rw [c3p49_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_49).overflow = false
    rw [c3p49_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_49).overflow = false
    rw [c3p49_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_49).overflow = false
    rw [c3p49_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_49).overflow = false
    rw [c3p49_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_49).overflow = false
    rw [c3p49_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_49).overflow = false
    rw [c3p49_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_49).overflow = false
    rw [c3p49_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_49).overflow = false
    rw [c3p49_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_49).overflow = false
    rw [c3p49_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_49).overflow = false
    rw [c3p49_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_49).overflow = false
    rw [c3p49_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_49).overflow = false
    rw [c3p49_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_49).overflow = false
    rw [c3p49_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_49).overflow = false
    rw [c3p49_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_49).overflow = false
    rw [c3p49_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_49).overflow = false
    rw [c3p49_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_49).overflow = false
    rw [c3p49_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_49) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_49).overflow = false
    rw [c3p49_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 50. -/
def start_3_50 : Level := canon clock3 50

checkpoints c3p50 := sched3 from start_3_50

theorem period_3_50 : Period clock3 50 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_50 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p50_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_50).overflow = false
    rw [c3p50_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_50).overflow = false
    rw [c3p50_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_50).overflow = false
    rw [c3p50_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_50).overflow = false
    rw [c3p50_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_50).overflow = false
    rw [c3p50_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_50).overflow = false
    rw [c3p50_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_50).overflow = false
    rw [c3p50_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_50).overflow = false
    rw [c3p50_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_50).overflow = false
    rw [c3p50_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_50).overflow = false
    rw [c3p50_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_50).overflow = false
    rw [c3p50_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_50).overflow = false
    rw [c3p50_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_50).overflow = false
    rw [c3p50_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_50).overflow = false
    rw [c3p50_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_50).overflow = false
    rw [c3p50_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_50).overflow = false
    rw [c3p50_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_50).overflow = false
    rw [c3p50_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_50).overflow = false
    rw [c3p50_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_50).overflow = false
    rw [c3p50_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_50).overflow = false
    rw [c3p50_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_50).overflow = false
    rw [c3p50_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_50).overflow = false
    rw [c3p50_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_50).overflow = false
    rw [c3p50_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_50).overflow = false
    rw [c3p50_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_50).overflow = false
    rw [c3p50_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_50).overflow = false
    rw [c3p50_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_50).overflow = false
    rw [c3p50_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_50).overflow = false
    rw [c3p50_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_50).overflow = false
    rw [c3p50_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_50).overflow = false
    rw [c3p50_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_50).overflow = false
    rw [c3p50_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_50).overflow = false
    rw [c3p50_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_50).overflow = false
    rw [c3p50_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_50).overflow = false
    rw [c3p50_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_50) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_50).overflow = false
    rw [c3p50_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 51. -/
def start_3_51 : Level := canon clock3 51

checkpoints c3p51 := sched3 from start_3_51

theorem period_3_51 : Period clock3 51 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_51 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p51_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_51).overflow = false
    rw [c3p51_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_51).overflow = false
    rw [c3p51_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_51).overflow = false
    rw [c3p51_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_51).overflow = false
    rw [c3p51_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_51).overflow = false
    rw [c3p51_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_51).overflow = false
    rw [c3p51_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_51).overflow = false
    rw [c3p51_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_51).overflow = false
    rw [c3p51_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_51).overflow = false
    rw [c3p51_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_51).overflow = false
    rw [c3p51_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_51).overflow = false
    rw [c3p51_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_51).overflow = false
    rw [c3p51_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_51).overflow = false
    rw [c3p51_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_51).overflow = false
    rw [c3p51_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_51).overflow = false
    rw [c3p51_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_51).overflow = false
    rw [c3p51_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_51).overflow = false
    rw [c3p51_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_51).overflow = false
    rw [c3p51_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_51).overflow = false
    rw [c3p51_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_51).overflow = false
    rw [c3p51_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_51).overflow = false
    rw [c3p51_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_51).overflow = false
    rw [c3p51_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_51).overflow = false
    rw [c3p51_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_51).overflow = false
    rw [c3p51_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_51).overflow = false
    rw [c3p51_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_51).overflow = false
    rw [c3p51_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_51).overflow = false
    rw [c3p51_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_51).overflow = false
    rw [c3p51_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_51).overflow = false
    rw [c3p51_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_51).overflow = false
    rw [c3p51_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_51).overflow = false
    rw [c3p51_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_51).overflow = false
    rw [c3p51_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_51).overflow = false
    rw [c3p51_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_51).overflow = false
    rw [c3p51_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_51) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_51).overflow = false
    rw [c3p51_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 52. -/
def start_3_52 : Level := canon clock3 52

checkpoints c3p52 := sched3 from start_3_52

theorem period_3_52 : Period clock3 52 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_52 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p52_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_52).overflow = false
    rw [c3p52_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_52).overflow = false
    rw [c3p52_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_52).overflow = false
    rw [c3p52_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_52).overflow = false
    rw [c3p52_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_52).overflow = false
    rw [c3p52_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_52).overflow = false
    rw [c3p52_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_52).overflow = false
    rw [c3p52_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_52).overflow = false
    rw [c3p52_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_52).overflow = false
    rw [c3p52_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_52).overflow = false
    rw [c3p52_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_52).overflow = false
    rw [c3p52_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_52).overflow = false
    rw [c3p52_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_52).overflow = false
    rw [c3p52_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_52).overflow = false
    rw [c3p52_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_52).overflow = false
    rw [c3p52_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_52).overflow = false
    rw [c3p52_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_52).overflow = false
    rw [c3p52_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_52).overflow = false
    rw [c3p52_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_52).overflow = false
    rw [c3p52_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_52).overflow = false
    rw [c3p52_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_52).overflow = false
    rw [c3p52_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_52).overflow = false
    rw [c3p52_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_52).overflow = false
    rw [c3p52_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_52).overflow = false
    rw [c3p52_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_52).overflow = false
    rw [c3p52_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_52).overflow = false
    rw [c3p52_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_52).overflow = false
    rw [c3p52_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_52).overflow = false
    rw [c3p52_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_52).overflow = false
    rw [c3p52_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_52).overflow = false
    rw [c3p52_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_52).overflow = false
    rw [c3p52_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_52).overflow = false
    rw [c3p52_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_52).overflow = false
    rw [c3p52_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_52).overflow = false
    rw [c3p52_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_52) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_52).overflow = false
    rw [c3p52_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 53. -/
def start_3_53 : Level := canon clock3 53

checkpoints c3p53 := sched3 from start_3_53

theorem period_3_53 : Period clock3 53 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_53 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p53_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_53).overflow = false
    rw [c3p53_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_53).overflow = false
    rw [c3p53_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_53).overflow = false
    rw [c3p53_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_53).overflow = false
    rw [c3p53_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_53).overflow = false
    rw [c3p53_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_53).overflow = false
    rw [c3p53_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_53).overflow = false
    rw [c3p53_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_53).overflow = false
    rw [c3p53_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_53).overflow = false
    rw [c3p53_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_53).overflow = false
    rw [c3p53_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_53).overflow = false
    rw [c3p53_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_53).overflow = false
    rw [c3p53_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_53).overflow = false
    rw [c3p53_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_53).overflow = false
    rw [c3p53_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_53).overflow = false
    rw [c3p53_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_53).overflow = false
    rw [c3p53_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_53).overflow = false
    rw [c3p53_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_53).overflow = false
    rw [c3p53_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_53).overflow = false
    rw [c3p53_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_53).overflow = false
    rw [c3p53_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_53).overflow = false
    rw [c3p53_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_53).overflow = false
    rw [c3p53_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_53).overflow = false
    rw [c3p53_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_53).overflow = false
    rw [c3p53_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_53).overflow = false
    rw [c3p53_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_53).overflow = false
    rw [c3p53_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_53).overflow = false
    rw [c3p53_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_53).overflow = false
    rw [c3p53_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_53).overflow = false
    rw [c3p53_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_53).overflow = false
    rw [c3p53_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_53).overflow = false
    rw [c3p53_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_53).overflow = false
    rw [c3p53_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_53).overflow = false
    rw [c3p53_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_53).overflow = false
    rw [c3p53_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_53) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_53).overflow = false
    rw [c3p53_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 54. -/
def start_3_54 : Level := canon clock3 54

checkpoints c3p54 := sched3 from start_3_54

theorem period_3_54 : Period clock3 54 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_54 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p54_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_54).overflow = false
    rw [c3p54_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_54).overflow = false
    rw [c3p54_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_54).overflow = false
    rw [c3p54_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_54).overflow = false
    rw [c3p54_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_54).overflow = false
    rw [c3p54_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_54).overflow = false
    rw [c3p54_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_54).overflow = false
    rw [c3p54_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_54).overflow = false
    rw [c3p54_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_54).overflow = false
    rw [c3p54_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_54).overflow = false
    rw [c3p54_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_54).overflow = false
    rw [c3p54_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_54).overflow = false
    rw [c3p54_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_54).overflow = false
    rw [c3p54_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_54).overflow = false
    rw [c3p54_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_54).overflow = false
    rw [c3p54_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_54).overflow = false
    rw [c3p54_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_54).overflow = false
    rw [c3p54_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_54).overflow = false
    rw [c3p54_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_54).overflow = false
    rw [c3p54_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_54).overflow = false
    rw [c3p54_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_54).overflow = false
    rw [c3p54_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_54).overflow = false
    rw [c3p54_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_54).overflow = false
    rw [c3p54_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_54).overflow = false
    rw [c3p54_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_54).overflow = false
    rw [c3p54_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_54).overflow = false
    rw [c3p54_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_54).overflow = false
    rw [c3p54_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_54).overflow = false
    rw [c3p54_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_54).overflow = false
    rw [c3p54_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_54).overflow = false
    rw [c3p54_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_54).overflow = false
    rw [c3p54_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_54).overflow = false
    rw [c3p54_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_54).overflow = false
    rw [c3p54_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_54).overflow = false
    rw [c3p54_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_54) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_54).overflow = false
    rw [c3p54_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 55. -/
def start_3_55 : Level := canon clock3 55

checkpoints c3p55 := sched3 from start_3_55

theorem period_3_55 : Period clock3 55 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_55 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p55_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_55).overflow = false
    rw [c3p55_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_55).overflow = false
    rw [c3p55_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_55).overflow = false
    rw [c3p55_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_55).overflow = false
    rw [c3p55_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_55).overflow = false
    rw [c3p55_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_55).overflow = false
    rw [c3p55_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_55).overflow = false
    rw [c3p55_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_55).overflow = false
    rw [c3p55_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_55).overflow = false
    rw [c3p55_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_55).overflow = false
    rw [c3p55_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_55).overflow = false
    rw [c3p55_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_55).overflow = false
    rw [c3p55_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_55).overflow = false
    rw [c3p55_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_55).overflow = false
    rw [c3p55_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_55).overflow = false
    rw [c3p55_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_55).overflow = false
    rw [c3p55_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_55).overflow = false
    rw [c3p55_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_55).overflow = false
    rw [c3p55_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_55).overflow = false
    rw [c3p55_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_55).overflow = false
    rw [c3p55_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_55).overflow = false
    rw [c3p55_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_55).overflow = false
    rw [c3p55_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_55).overflow = false
    rw [c3p55_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_55).overflow = false
    rw [c3p55_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_55).overflow = false
    rw [c3p55_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_55).overflow = false
    rw [c3p55_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_55).overflow = false
    rw [c3p55_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_55).overflow = false
    rw [c3p55_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_55).overflow = false
    rw [c3p55_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_55).overflow = false
    rw [c3p55_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_55).overflow = false
    rw [c3p55_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_55).overflow = false
    rw [c3p55_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_55).overflow = false
    rw [c3p55_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_55).overflow = false
    rw [c3p55_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_55) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_55).overflow = false
    rw [c3p55_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 56. -/
def start_3_56 : Level := canon clock3 56

checkpoints c3p56 := sched3 from start_3_56

theorem period_3_56 : Period clock3 56 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_56 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p56_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_56).overflow = false
    rw [c3p56_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_56).overflow = false
    rw [c3p56_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_56).overflow = false
    rw [c3p56_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_56).overflow = false
    rw [c3p56_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_56).overflow = false
    rw [c3p56_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_56).overflow = false
    rw [c3p56_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_56).overflow = false
    rw [c3p56_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_56).overflow = false
    rw [c3p56_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_56).overflow = false
    rw [c3p56_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_56).overflow = false
    rw [c3p56_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_56).overflow = false
    rw [c3p56_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_56).overflow = false
    rw [c3p56_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_56).overflow = false
    rw [c3p56_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_56).overflow = false
    rw [c3p56_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_56).overflow = false
    rw [c3p56_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_56).overflow = false
    rw [c3p56_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_56).overflow = false
    rw [c3p56_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_56).overflow = false
    rw [c3p56_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_56).overflow = false
    rw [c3p56_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_56).overflow = false
    rw [c3p56_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_56).overflow = false
    rw [c3p56_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_56).overflow = false
    rw [c3p56_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_56).overflow = false
    rw [c3p56_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_56).overflow = false
    rw [c3p56_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_56).overflow = false
    rw [c3p56_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_56).overflow = false
    rw [c3p56_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_56).overflow = false
    rw [c3p56_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_56).overflow = false
    rw [c3p56_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_56).overflow = false
    rw [c3p56_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_56).overflow = false
    rw [c3p56_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_56).overflow = false
    rw [c3p56_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_56).overflow = false
    rw [c3p56_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_56).overflow = false
    rw [c3p56_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_56).overflow = false
    rw [c3p56_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_56) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_56).overflow = false
    rw [c3p56_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 57. -/
def start_3_57 : Level := canon clock3 57

checkpoints c3p57 := sched3 from start_3_57

theorem period_3_57 : Period clock3 57 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_57 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p57_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_57).overflow = false
    rw [c3p57_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_57).overflow = false
    rw [c3p57_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_57).overflow = false
    rw [c3p57_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_57).overflow = false
    rw [c3p57_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_57).overflow = false
    rw [c3p57_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_57).overflow = false
    rw [c3p57_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_57).overflow = false
    rw [c3p57_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_57).overflow = false
    rw [c3p57_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_57).overflow = false
    rw [c3p57_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_57).overflow = false
    rw [c3p57_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_57).overflow = false
    rw [c3p57_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_57).overflow = false
    rw [c3p57_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_57).overflow = false
    rw [c3p57_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_57).overflow = false
    rw [c3p57_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_57).overflow = false
    rw [c3p57_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_57).overflow = false
    rw [c3p57_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_57).overflow = false
    rw [c3p57_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_57).overflow = false
    rw [c3p57_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_57).overflow = false
    rw [c3p57_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_57).overflow = false
    rw [c3p57_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_57).overflow = false
    rw [c3p57_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_57).overflow = false
    rw [c3p57_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_57).overflow = false
    rw [c3p57_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_57).overflow = false
    rw [c3p57_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_57).overflow = false
    rw [c3p57_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_57).overflow = false
    rw [c3p57_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_57).overflow = false
    rw [c3p57_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_57).overflow = false
    rw [c3p57_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_57).overflow = false
    rw [c3p57_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_57).overflow = false
    rw [c3p57_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_57).overflow = false
    rw [c3p57_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_57).overflow = false
    rw [c3p57_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_57).overflow = false
    rw [c3p57_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_57).overflow = false
    rw [c3p57_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_57) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_57).overflow = false
    rw [c3p57_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 58. -/
def start_3_58 : Level := canon clock3 58

checkpoints c3p58 := sched3 from start_3_58

theorem period_3_58 : Period clock3 58 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_58 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p58_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_58).overflow = false
    rw [c3p58_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_58).overflow = false
    rw [c3p58_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_58).overflow = false
    rw [c3p58_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_58).overflow = false
    rw [c3p58_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_58).overflow = false
    rw [c3p58_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_58).overflow = false
    rw [c3p58_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_58).overflow = false
    rw [c3p58_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_58).overflow = false
    rw [c3p58_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_58).overflow = false
    rw [c3p58_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_58).overflow = false
    rw [c3p58_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_58).overflow = false
    rw [c3p58_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_58).overflow = false
    rw [c3p58_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_58).overflow = false
    rw [c3p58_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_58).overflow = false
    rw [c3p58_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_58).overflow = false
    rw [c3p58_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_58).overflow = false
    rw [c3p58_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_58).overflow = false
    rw [c3p58_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_58).overflow = false
    rw [c3p58_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_58).overflow = false
    rw [c3p58_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_58).overflow = false
    rw [c3p58_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_58).overflow = false
    rw [c3p58_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_58).overflow = false
    rw [c3p58_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_58).overflow = false
    rw [c3p58_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_58).overflow = false
    rw [c3p58_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_58).overflow = false
    rw [c3p58_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_58).overflow = false
    rw [c3p58_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_58).overflow = false
    rw [c3p58_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_58).overflow = false
    rw [c3p58_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_58).overflow = false
    rw [c3p58_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_58).overflow = false
    rw [c3p58_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_58).overflow = false
    rw [c3p58_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_58).overflow = false
    rw [c3p58_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_58).overflow = false
    rw [c3p58_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_58).overflow = false
    rw [c3p58_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_58) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_58).overflow = false
    rw [c3p58_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 59. -/
def start_3_59 : Level := canon clock3 59

checkpoints c3p59 := sched3 from start_3_59

theorem period_3_59 : Period clock3 59 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_59 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p59_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_59).overflow = false
    rw [c3p59_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_59).overflow = false
    rw [c3p59_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_59).overflow = false
    rw [c3p59_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_59).overflow = false
    rw [c3p59_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_59).overflow = false
    rw [c3p59_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_59).overflow = false
    rw [c3p59_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_59).overflow = false
    rw [c3p59_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_59).overflow = false
    rw [c3p59_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_59).overflow = false
    rw [c3p59_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_59).overflow = false
    rw [c3p59_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_59).overflow = false
    rw [c3p59_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_59).overflow = false
    rw [c3p59_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_59).overflow = false
    rw [c3p59_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_59).overflow = false
    rw [c3p59_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_59).overflow = false
    rw [c3p59_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_59).overflow = false
    rw [c3p59_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_59).overflow = false
    rw [c3p59_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_59).overflow = false
    rw [c3p59_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_59).overflow = false
    rw [c3p59_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_59).overflow = false
    rw [c3p59_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_59).overflow = false
    rw [c3p59_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_59).overflow = false
    rw [c3p59_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_59).overflow = false
    rw [c3p59_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_59).overflow = false
    rw [c3p59_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_59).overflow = false
    rw [c3p59_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_59).overflow = false
    rw [c3p59_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_59).overflow = false
    rw [c3p59_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_59).overflow = false
    rw [c3p59_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_59).overflow = false
    rw [c3p59_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_59).overflow = false
    rw [c3p59_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_59).overflow = false
    rw [c3p59_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_59).overflow = false
    rw [c3p59_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_59).overflow = false
    rw [c3p59_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_59).overflow = false
    rw [c3p59_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_59) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_59).overflow = false
    rw [c3p59_run_35]
    circuit_decide

theorem periods_3_48 (j : ℕ) (h1 : 48 ≤ j) (h2 : j < 60) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_48, period_3_49, period_3_50, period_3_51, period_3_52, period_3_53, period_3_54,
    period_3_55, period_3_56, period_3_57, period_3_58, period_3_59]

assert_standard_axioms periods_3_48

end Redstone.Exhaustive.HopperClock
