import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `120 ≤ j < 132` (`periods_3_120`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 120. -/
def start_3_120 : Level := canon clock3 120

checkpoints c3p120 := sched3 from start_3_120

theorem period_3_120 : Period clock3 120 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_120 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p120_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_120).overflow = false
    rw [c3p120_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_120).overflow = false
    rw [c3p120_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_120).overflow = false
    rw [c3p120_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_120).overflow = false
    rw [c3p120_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_120).overflow = false
    rw [c3p120_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_120).overflow = false
    rw [c3p120_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_120).overflow = false
    rw [c3p120_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_120).overflow = false
    rw [c3p120_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_120).overflow = false
    rw [c3p120_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_120).overflow = false
    rw [c3p120_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_120).overflow = false
    rw [c3p120_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_120).overflow = false
    rw [c3p120_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_120).overflow = false
    rw [c3p120_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_120).overflow = false
    rw [c3p120_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_120).overflow = false
    rw [c3p120_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_120).overflow = false
    rw [c3p120_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_120).overflow = false
    rw [c3p120_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_120).overflow = false
    rw [c3p120_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_120).overflow = false
    rw [c3p120_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_120).overflow = false
    rw [c3p120_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_120).overflow = false
    rw [c3p120_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_120).overflow = false
    rw [c3p120_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_120).overflow = false
    rw [c3p120_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_120).overflow = false
    rw [c3p120_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_120).overflow = false
    rw [c3p120_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_120).overflow = false
    rw [c3p120_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_120).overflow = false
    rw [c3p120_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_120).overflow = false
    rw [c3p120_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_120).overflow = false
    rw [c3p120_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_120).overflow = false
    rw [c3p120_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_120).overflow = false
    rw [c3p120_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_120).overflow = false
    rw [c3p120_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_120).overflow = false
    rw [c3p120_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_120).overflow = false
    rw [c3p120_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_120) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_120).overflow = false
    rw [c3p120_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 121. -/
def start_3_121 : Level := canon clock3 121

checkpoints c3p121 := sched3 from start_3_121

theorem period_3_121 : Period clock3 121 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_121 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p121_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_121).overflow = false
    rw [c3p121_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_121).overflow = false
    rw [c3p121_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_121).overflow = false
    rw [c3p121_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_121).overflow = false
    rw [c3p121_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_121).overflow = false
    rw [c3p121_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_121).overflow = false
    rw [c3p121_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_121).overflow = false
    rw [c3p121_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_121).overflow = false
    rw [c3p121_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_121).overflow = false
    rw [c3p121_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_121).overflow = false
    rw [c3p121_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_121).overflow = false
    rw [c3p121_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_121).overflow = false
    rw [c3p121_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_121).overflow = false
    rw [c3p121_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_121).overflow = false
    rw [c3p121_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_121).overflow = false
    rw [c3p121_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_121).overflow = false
    rw [c3p121_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_121).overflow = false
    rw [c3p121_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_121).overflow = false
    rw [c3p121_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_121).overflow = false
    rw [c3p121_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_121).overflow = false
    rw [c3p121_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_121).overflow = false
    rw [c3p121_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_121).overflow = false
    rw [c3p121_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_121).overflow = false
    rw [c3p121_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_121).overflow = false
    rw [c3p121_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_121).overflow = false
    rw [c3p121_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_121).overflow = false
    rw [c3p121_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_121).overflow = false
    rw [c3p121_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_121).overflow = false
    rw [c3p121_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_121).overflow = false
    rw [c3p121_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_121).overflow = false
    rw [c3p121_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_121).overflow = false
    rw [c3p121_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_121).overflow = false
    rw [c3p121_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_121).overflow = false
    rw [c3p121_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_121).overflow = false
    rw [c3p121_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_121) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_121).overflow = false
    rw [c3p121_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 122. -/
def start_3_122 : Level := canon clock3 122

checkpoints c3p122 := sched3 from start_3_122

theorem period_3_122 : Period clock3 122 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_122 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p122_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_122).overflow = false
    rw [c3p122_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_122).overflow = false
    rw [c3p122_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_122).overflow = false
    rw [c3p122_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_122).overflow = false
    rw [c3p122_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_122).overflow = false
    rw [c3p122_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_122).overflow = false
    rw [c3p122_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_122).overflow = false
    rw [c3p122_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_122).overflow = false
    rw [c3p122_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_122).overflow = false
    rw [c3p122_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_122).overflow = false
    rw [c3p122_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_122).overflow = false
    rw [c3p122_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_122).overflow = false
    rw [c3p122_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_122).overflow = false
    rw [c3p122_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_122).overflow = false
    rw [c3p122_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_122).overflow = false
    rw [c3p122_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_122).overflow = false
    rw [c3p122_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_122).overflow = false
    rw [c3p122_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_122).overflow = false
    rw [c3p122_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_122).overflow = false
    rw [c3p122_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_122).overflow = false
    rw [c3p122_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_122).overflow = false
    rw [c3p122_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_122).overflow = false
    rw [c3p122_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_122).overflow = false
    rw [c3p122_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_122).overflow = false
    rw [c3p122_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_122).overflow = false
    rw [c3p122_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_122).overflow = false
    rw [c3p122_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_122).overflow = false
    rw [c3p122_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_122).overflow = false
    rw [c3p122_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_122).overflow = false
    rw [c3p122_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_122).overflow = false
    rw [c3p122_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_122).overflow = false
    rw [c3p122_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_122).overflow = false
    rw [c3p122_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_122).overflow = false
    rw [c3p122_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_122).overflow = false
    rw [c3p122_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_122) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_122).overflow = false
    rw [c3p122_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 123. -/
def start_3_123 : Level := canon clock3 123

checkpoints c3p123 := sched3 from start_3_123

theorem period_3_123 : Period clock3 123 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_123 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p123_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_123).overflow = false
    rw [c3p123_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_123).overflow = false
    rw [c3p123_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_123).overflow = false
    rw [c3p123_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_123).overflow = false
    rw [c3p123_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_123).overflow = false
    rw [c3p123_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_123).overflow = false
    rw [c3p123_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_123).overflow = false
    rw [c3p123_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_123).overflow = false
    rw [c3p123_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_123).overflow = false
    rw [c3p123_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_123).overflow = false
    rw [c3p123_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_123).overflow = false
    rw [c3p123_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_123).overflow = false
    rw [c3p123_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_123).overflow = false
    rw [c3p123_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_123).overflow = false
    rw [c3p123_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_123).overflow = false
    rw [c3p123_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_123).overflow = false
    rw [c3p123_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_123).overflow = false
    rw [c3p123_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_123).overflow = false
    rw [c3p123_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_123).overflow = false
    rw [c3p123_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_123).overflow = false
    rw [c3p123_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_123).overflow = false
    rw [c3p123_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_123).overflow = false
    rw [c3p123_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_123).overflow = false
    rw [c3p123_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_123).overflow = false
    rw [c3p123_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_123).overflow = false
    rw [c3p123_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_123).overflow = false
    rw [c3p123_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_123).overflow = false
    rw [c3p123_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_123).overflow = false
    rw [c3p123_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_123).overflow = false
    rw [c3p123_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_123).overflow = false
    rw [c3p123_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_123).overflow = false
    rw [c3p123_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_123).overflow = false
    rw [c3p123_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_123).overflow = false
    rw [c3p123_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_123).overflow = false
    rw [c3p123_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_123) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_123).overflow = false
    rw [c3p123_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 124. -/
def start_3_124 : Level := canon clock3 124

checkpoints c3p124 := sched3 from start_3_124

theorem period_3_124 : Period clock3 124 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_124 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p124_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_124).overflow = false
    rw [c3p124_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_124).overflow = false
    rw [c3p124_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_124).overflow = false
    rw [c3p124_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_124).overflow = false
    rw [c3p124_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_124).overflow = false
    rw [c3p124_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_124).overflow = false
    rw [c3p124_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_124).overflow = false
    rw [c3p124_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_124).overflow = false
    rw [c3p124_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_124).overflow = false
    rw [c3p124_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_124).overflow = false
    rw [c3p124_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_124).overflow = false
    rw [c3p124_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_124).overflow = false
    rw [c3p124_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_124).overflow = false
    rw [c3p124_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_124).overflow = false
    rw [c3p124_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_124).overflow = false
    rw [c3p124_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_124).overflow = false
    rw [c3p124_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_124).overflow = false
    rw [c3p124_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_124).overflow = false
    rw [c3p124_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_124).overflow = false
    rw [c3p124_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_124).overflow = false
    rw [c3p124_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_124).overflow = false
    rw [c3p124_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_124).overflow = false
    rw [c3p124_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_124).overflow = false
    rw [c3p124_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_124).overflow = false
    rw [c3p124_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_124).overflow = false
    rw [c3p124_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_124).overflow = false
    rw [c3p124_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_124).overflow = false
    rw [c3p124_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_124).overflow = false
    rw [c3p124_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_124).overflow = false
    rw [c3p124_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_124).overflow = false
    rw [c3p124_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_124).overflow = false
    rw [c3p124_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_124).overflow = false
    rw [c3p124_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_124).overflow = false
    rw [c3p124_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_124).overflow = false
    rw [c3p124_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_124) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_124).overflow = false
    rw [c3p124_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 125. -/
def start_3_125 : Level := canon clock3 125

checkpoints c3p125 := sched3 from start_3_125

theorem period_3_125 : Period clock3 125 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_125 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p125_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_125).overflow = false
    rw [c3p125_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_125).overflow = false
    rw [c3p125_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_125).overflow = false
    rw [c3p125_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_125).overflow = false
    rw [c3p125_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_125).overflow = false
    rw [c3p125_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_125).overflow = false
    rw [c3p125_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_125).overflow = false
    rw [c3p125_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_125).overflow = false
    rw [c3p125_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_125).overflow = false
    rw [c3p125_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_125).overflow = false
    rw [c3p125_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_125).overflow = false
    rw [c3p125_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_125).overflow = false
    rw [c3p125_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_125).overflow = false
    rw [c3p125_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_125).overflow = false
    rw [c3p125_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_125).overflow = false
    rw [c3p125_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_125).overflow = false
    rw [c3p125_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_125).overflow = false
    rw [c3p125_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_125).overflow = false
    rw [c3p125_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_125).overflow = false
    rw [c3p125_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_125).overflow = false
    rw [c3p125_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_125).overflow = false
    rw [c3p125_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_125).overflow = false
    rw [c3p125_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_125).overflow = false
    rw [c3p125_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_125).overflow = false
    rw [c3p125_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_125).overflow = false
    rw [c3p125_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_125).overflow = false
    rw [c3p125_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_125).overflow = false
    rw [c3p125_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_125).overflow = false
    rw [c3p125_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_125).overflow = false
    rw [c3p125_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_125).overflow = false
    rw [c3p125_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_125).overflow = false
    rw [c3p125_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_125).overflow = false
    rw [c3p125_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_125).overflow = false
    rw [c3p125_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_125).overflow = false
    rw [c3p125_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_125) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_125).overflow = false
    rw [c3p125_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 126. -/
def start_3_126 : Level := canon clock3 126

checkpoints c3p126 := sched3 from start_3_126

theorem period_3_126 : Period clock3 126 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_126 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p126_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_126).overflow = false
    rw [c3p126_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_126).overflow = false
    rw [c3p126_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_126).overflow = false
    rw [c3p126_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_126).overflow = false
    rw [c3p126_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_126).overflow = false
    rw [c3p126_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_126).overflow = false
    rw [c3p126_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_126).overflow = false
    rw [c3p126_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_126).overflow = false
    rw [c3p126_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_126).overflow = false
    rw [c3p126_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_126).overflow = false
    rw [c3p126_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_126).overflow = false
    rw [c3p126_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_126).overflow = false
    rw [c3p126_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_126).overflow = false
    rw [c3p126_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_126).overflow = false
    rw [c3p126_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_126).overflow = false
    rw [c3p126_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_126).overflow = false
    rw [c3p126_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_126).overflow = false
    rw [c3p126_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_126).overflow = false
    rw [c3p126_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_126).overflow = false
    rw [c3p126_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_126).overflow = false
    rw [c3p126_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_126).overflow = false
    rw [c3p126_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_126).overflow = false
    rw [c3p126_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_126).overflow = false
    rw [c3p126_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_126).overflow = false
    rw [c3p126_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_126).overflow = false
    rw [c3p126_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_126).overflow = false
    rw [c3p126_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_126).overflow = false
    rw [c3p126_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_126).overflow = false
    rw [c3p126_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_126).overflow = false
    rw [c3p126_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_126).overflow = false
    rw [c3p126_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_126).overflow = false
    rw [c3p126_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_126).overflow = false
    rw [c3p126_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_126).overflow = false
    rw [c3p126_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_126).overflow = false
    rw [c3p126_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_126) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_126).overflow = false
    rw [c3p126_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 127. -/
def start_3_127 : Level := canon clock3 127

checkpoints c3p127 := sched3 from start_3_127

theorem period_3_127 : Period clock3 127 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_127 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p127_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_127).overflow = false
    rw [c3p127_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_127).overflow = false
    rw [c3p127_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_127).overflow = false
    rw [c3p127_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_127).overflow = false
    rw [c3p127_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_127).overflow = false
    rw [c3p127_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_127).overflow = false
    rw [c3p127_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_127).overflow = false
    rw [c3p127_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_127).overflow = false
    rw [c3p127_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_127).overflow = false
    rw [c3p127_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_127).overflow = false
    rw [c3p127_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_127).overflow = false
    rw [c3p127_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_127).overflow = false
    rw [c3p127_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_127).overflow = false
    rw [c3p127_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_127).overflow = false
    rw [c3p127_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_127).overflow = false
    rw [c3p127_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_127).overflow = false
    rw [c3p127_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_127).overflow = false
    rw [c3p127_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_127).overflow = false
    rw [c3p127_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_127).overflow = false
    rw [c3p127_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_127).overflow = false
    rw [c3p127_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_127).overflow = false
    rw [c3p127_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_127).overflow = false
    rw [c3p127_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_127).overflow = false
    rw [c3p127_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_127).overflow = false
    rw [c3p127_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_127).overflow = false
    rw [c3p127_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_127).overflow = false
    rw [c3p127_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_127).overflow = false
    rw [c3p127_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_127).overflow = false
    rw [c3p127_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_127).overflow = false
    rw [c3p127_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_127).overflow = false
    rw [c3p127_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_127).overflow = false
    rw [c3p127_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_127).overflow = false
    rw [c3p127_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_127).overflow = false
    rw [c3p127_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_127).overflow = false
    rw [c3p127_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_127) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_127).overflow = false
    rw [c3p127_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 128. -/
def start_3_128 : Level := canon clock3 128

checkpoints c3p128 := sched3 from start_3_128

theorem period_3_128 : Period clock3 128 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_128 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p128_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_128).overflow = false
    rw [c3p128_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_128).overflow = false
    rw [c3p128_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_128).overflow = false
    rw [c3p128_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_128).overflow = false
    rw [c3p128_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_128).overflow = false
    rw [c3p128_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_128).overflow = false
    rw [c3p128_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_128).overflow = false
    rw [c3p128_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_128).overflow = false
    rw [c3p128_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_128).overflow = false
    rw [c3p128_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_128).overflow = false
    rw [c3p128_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_128).overflow = false
    rw [c3p128_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_128).overflow = false
    rw [c3p128_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_128).overflow = false
    rw [c3p128_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_128).overflow = false
    rw [c3p128_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_128).overflow = false
    rw [c3p128_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_128).overflow = false
    rw [c3p128_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_128).overflow = false
    rw [c3p128_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_128).overflow = false
    rw [c3p128_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_128).overflow = false
    rw [c3p128_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_128).overflow = false
    rw [c3p128_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_128).overflow = false
    rw [c3p128_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_128).overflow = false
    rw [c3p128_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_128).overflow = false
    rw [c3p128_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_128).overflow = false
    rw [c3p128_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_128).overflow = false
    rw [c3p128_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_128).overflow = false
    rw [c3p128_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_128).overflow = false
    rw [c3p128_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_128).overflow = false
    rw [c3p128_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_128).overflow = false
    rw [c3p128_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_128).overflow = false
    rw [c3p128_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_128).overflow = false
    rw [c3p128_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_128).overflow = false
    rw [c3p128_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_128).overflow = false
    rw [c3p128_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_128).overflow = false
    rw [c3p128_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_128) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_128).overflow = false
    rw [c3p128_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 129. -/
def start_3_129 : Level := canon clock3 129

checkpoints c3p129 := sched3 from start_3_129

theorem period_3_129 : Period clock3 129 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_129 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p129_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_129).overflow = false
    rw [c3p129_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_129).overflow = false
    rw [c3p129_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_129).overflow = false
    rw [c3p129_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_129).overflow = false
    rw [c3p129_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_129).overflow = false
    rw [c3p129_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_129).overflow = false
    rw [c3p129_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_129).overflow = false
    rw [c3p129_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_129).overflow = false
    rw [c3p129_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_129).overflow = false
    rw [c3p129_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_129).overflow = false
    rw [c3p129_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_129).overflow = false
    rw [c3p129_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_129).overflow = false
    rw [c3p129_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_129).overflow = false
    rw [c3p129_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_129).overflow = false
    rw [c3p129_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_129).overflow = false
    rw [c3p129_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_129).overflow = false
    rw [c3p129_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_129).overflow = false
    rw [c3p129_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_129).overflow = false
    rw [c3p129_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_129).overflow = false
    rw [c3p129_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_129).overflow = false
    rw [c3p129_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_129).overflow = false
    rw [c3p129_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_129).overflow = false
    rw [c3p129_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_129).overflow = false
    rw [c3p129_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_129).overflow = false
    rw [c3p129_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_129).overflow = false
    rw [c3p129_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_129).overflow = false
    rw [c3p129_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_129).overflow = false
    rw [c3p129_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_129).overflow = false
    rw [c3p129_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_129).overflow = false
    rw [c3p129_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_129).overflow = false
    rw [c3p129_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_129).overflow = false
    rw [c3p129_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_129).overflow = false
    rw [c3p129_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_129).overflow = false
    rw [c3p129_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_129).overflow = false
    rw [c3p129_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_129) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_129).overflow = false
    rw [c3p129_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 130. -/
def start_3_130 : Level := canon clock3 130

checkpoints c3p130 := sched3 from start_3_130

theorem period_3_130 : Period clock3 130 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_130 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p130_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_130).overflow = false
    rw [c3p130_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_130).overflow = false
    rw [c3p130_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_130).overflow = false
    rw [c3p130_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_130).overflow = false
    rw [c3p130_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_130).overflow = false
    rw [c3p130_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_130).overflow = false
    rw [c3p130_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_130).overflow = false
    rw [c3p130_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_130).overflow = false
    rw [c3p130_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_130).overflow = false
    rw [c3p130_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_130).overflow = false
    rw [c3p130_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_130).overflow = false
    rw [c3p130_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_130).overflow = false
    rw [c3p130_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_130).overflow = false
    rw [c3p130_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_130).overflow = false
    rw [c3p130_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_130).overflow = false
    rw [c3p130_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_130).overflow = false
    rw [c3p130_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_130).overflow = false
    rw [c3p130_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_130).overflow = false
    rw [c3p130_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_130).overflow = false
    rw [c3p130_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_130).overflow = false
    rw [c3p130_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_130).overflow = false
    rw [c3p130_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_130).overflow = false
    rw [c3p130_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_130).overflow = false
    rw [c3p130_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_130).overflow = false
    rw [c3p130_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_130).overflow = false
    rw [c3p130_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_130).overflow = false
    rw [c3p130_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_130).overflow = false
    rw [c3p130_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_130).overflow = false
    rw [c3p130_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_130).overflow = false
    rw [c3p130_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_130).overflow = false
    rw [c3p130_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_130).overflow = false
    rw [c3p130_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_130).overflow = false
    rw [c3p130_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_130).overflow = false
    rw [c3p130_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_130).overflow = false
    rw [c3p130_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_130) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_130).overflow = false
    rw [c3p130_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 131. -/
def start_3_131 : Level := canon clock3 131

checkpoints c3p131 := sched3 from start_3_131

theorem period_3_131 : Period clock3 131 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_131 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p131_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_131).overflow = false
    rw [c3p131_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_131).overflow = false
    rw [c3p131_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_131).overflow = false
    rw [c3p131_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_131).overflow = false
    rw [c3p131_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_131).overflow = false
    rw [c3p131_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_131).overflow = false
    rw [c3p131_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_131).overflow = false
    rw [c3p131_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_131).overflow = false
    rw [c3p131_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_131).overflow = false
    rw [c3p131_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_131).overflow = false
    rw [c3p131_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_131).overflow = false
    rw [c3p131_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_131).overflow = false
    rw [c3p131_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_131).overflow = false
    rw [c3p131_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_131).overflow = false
    rw [c3p131_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_131).overflow = false
    rw [c3p131_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_131).overflow = false
    rw [c3p131_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_131).overflow = false
    rw [c3p131_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_131).overflow = false
    rw [c3p131_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_131).overflow = false
    rw [c3p131_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_131).overflow = false
    rw [c3p131_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_131).overflow = false
    rw [c3p131_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_131).overflow = false
    rw [c3p131_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_131).overflow = false
    rw [c3p131_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_131).overflow = false
    rw [c3p131_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_131).overflow = false
    rw [c3p131_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_131).overflow = false
    rw [c3p131_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_131).overflow = false
    rw [c3p131_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_131).overflow = false
    rw [c3p131_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_131).overflow = false
    rw [c3p131_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_131).overflow = false
    rw [c3p131_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_131).overflow = false
    rw [c3p131_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_131).overflow = false
    rw [c3p131_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_131).overflow = false
    rw [c3p131_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_131).overflow = false
    rw [c3p131_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_131) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_131).overflow = false
    rw [c3p131_run_35]
    circuit_decide

theorem periods_3_120 (j : ℕ) (h1 : 120 ≤ j) (h2 : j < 132) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_120, period_3_121, period_3_122, period_3_123, period_3_124, period_3_125,
    period_3_126, period_3_127, period_3_128, period_3_129, period_3_130, period_3_131]

assert_standard_axioms periods_3_120

end Redstone.Exhaustive.HopperClock
