import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `120 ≤ j < 140` (`periods_2_120`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 120. -/
def start_2_120 : Level := canon clock2 120

checkpoints c2p120 := sched2 from start_2_120

theorem period_2_120 : Period clock2 120 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_120 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p120_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_120) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_120).overflow = false
    rw [c2p120_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_120) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_120).overflow = false
    rw [c2p120_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_120) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_120).overflow = false
    rw [c2p120_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_120) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_120).overflow = false
    rw [c2p120_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_120) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_120).overflow = false
    rw [c2p120_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_120) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_120).overflow = false
    rw [c2p120_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_120) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_120).overflow = false
    rw [c2p120_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_120) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_120).overflow = false
    rw [c2p120_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_120) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_120).overflow = false
    rw [c2p120_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_120) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_120).overflow = false
    rw [c2p120_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_120) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_120).overflow = false
    rw [c2p120_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_120) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_120).overflow = false
    rw [c2p120_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_120) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_120).overflow = false
    rw [c2p120_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_120) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_120).overflow = false
    rw [c2p120_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_120) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_120).overflow = false
    rw [c2p120_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_120) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_120).overflow = false
    rw [c2p120_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_120) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_120).overflow = false
    rw [c2p120_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_120) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_120).overflow = false
    rw [c2p120_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_120) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_120).overflow = false
    rw [c2p120_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 121. -/
def start_2_121 : Level := canon clock2 121

checkpoints c2p121 := sched2 from start_2_121

theorem period_2_121 : Period clock2 121 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_121 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p121_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_121) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_121).overflow = false
    rw [c2p121_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_121) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_121).overflow = false
    rw [c2p121_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_121) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_121).overflow = false
    rw [c2p121_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_121) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_121).overflow = false
    rw [c2p121_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_121) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_121).overflow = false
    rw [c2p121_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_121) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_121).overflow = false
    rw [c2p121_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_121) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_121).overflow = false
    rw [c2p121_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_121) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_121).overflow = false
    rw [c2p121_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_121) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_121).overflow = false
    rw [c2p121_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_121) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_121).overflow = false
    rw [c2p121_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_121) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_121).overflow = false
    rw [c2p121_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_121) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_121).overflow = false
    rw [c2p121_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_121) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_121).overflow = false
    rw [c2p121_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_121) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_121).overflow = false
    rw [c2p121_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_121) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_121).overflow = false
    rw [c2p121_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_121) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_121).overflow = false
    rw [c2p121_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_121) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_121).overflow = false
    rw [c2p121_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_121) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_121).overflow = false
    rw [c2p121_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_121) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_121).overflow = false
    rw [c2p121_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 122. -/
def start_2_122 : Level := canon clock2 122

checkpoints c2p122 := sched2 from start_2_122

theorem period_2_122 : Period clock2 122 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_122 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p122_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_122) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_122).overflow = false
    rw [c2p122_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_122) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_122).overflow = false
    rw [c2p122_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_122) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_122).overflow = false
    rw [c2p122_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_122) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_122).overflow = false
    rw [c2p122_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_122) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_122).overflow = false
    rw [c2p122_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_122) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_122).overflow = false
    rw [c2p122_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_122) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_122).overflow = false
    rw [c2p122_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_122) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_122).overflow = false
    rw [c2p122_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_122) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_122).overflow = false
    rw [c2p122_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_122) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_122).overflow = false
    rw [c2p122_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_122) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_122).overflow = false
    rw [c2p122_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_122) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_122).overflow = false
    rw [c2p122_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_122) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_122).overflow = false
    rw [c2p122_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_122) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_122).overflow = false
    rw [c2p122_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_122) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_122).overflow = false
    rw [c2p122_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_122) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_122).overflow = false
    rw [c2p122_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_122) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_122).overflow = false
    rw [c2p122_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_122) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_122).overflow = false
    rw [c2p122_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_122) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_122).overflow = false
    rw [c2p122_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 123. -/
def start_2_123 : Level := canon clock2 123

checkpoints c2p123 := sched2 from start_2_123

theorem period_2_123 : Period clock2 123 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_123 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p123_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_123) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_123).overflow = false
    rw [c2p123_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_123) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_123).overflow = false
    rw [c2p123_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_123) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_123).overflow = false
    rw [c2p123_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_123) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_123).overflow = false
    rw [c2p123_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_123) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_123).overflow = false
    rw [c2p123_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_123) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_123).overflow = false
    rw [c2p123_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_123) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_123).overflow = false
    rw [c2p123_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_123) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_123).overflow = false
    rw [c2p123_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_123) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_123).overflow = false
    rw [c2p123_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_123) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_123).overflow = false
    rw [c2p123_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_123) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_123).overflow = false
    rw [c2p123_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_123) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_123).overflow = false
    rw [c2p123_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_123) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_123).overflow = false
    rw [c2p123_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_123) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_123).overflow = false
    rw [c2p123_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_123) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_123).overflow = false
    rw [c2p123_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_123) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_123).overflow = false
    rw [c2p123_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_123) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_123).overflow = false
    rw [c2p123_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_123) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_123).overflow = false
    rw [c2p123_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_123) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_123).overflow = false
    rw [c2p123_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 124. -/
def start_2_124 : Level := canon clock2 124

checkpoints c2p124 := sched2 from start_2_124

theorem period_2_124 : Period clock2 124 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_124 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p124_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_124) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_124).overflow = false
    rw [c2p124_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_124) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_124).overflow = false
    rw [c2p124_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_124) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_124).overflow = false
    rw [c2p124_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_124) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_124).overflow = false
    rw [c2p124_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_124) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_124).overflow = false
    rw [c2p124_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_124) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_124).overflow = false
    rw [c2p124_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_124) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_124).overflow = false
    rw [c2p124_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_124) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_124).overflow = false
    rw [c2p124_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_124) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_124).overflow = false
    rw [c2p124_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_124) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_124).overflow = false
    rw [c2p124_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_124) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_124).overflow = false
    rw [c2p124_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_124) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_124).overflow = false
    rw [c2p124_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_124) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_124).overflow = false
    rw [c2p124_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_124) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_124).overflow = false
    rw [c2p124_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_124) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_124).overflow = false
    rw [c2p124_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_124) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_124).overflow = false
    rw [c2p124_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_124) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_124).overflow = false
    rw [c2p124_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_124) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_124).overflow = false
    rw [c2p124_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_124) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_124).overflow = false
    rw [c2p124_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 125. -/
def start_2_125 : Level := canon clock2 125

checkpoints c2p125 := sched2 from start_2_125

theorem period_2_125 : Period clock2 125 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_125 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p125_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_125) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_125).overflow = false
    rw [c2p125_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_125) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_125).overflow = false
    rw [c2p125_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_125) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_125).overflow = false
    rw [c2p125_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_125) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_125).overflow = false
    rw [c2p125_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_125) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_125).overflow = false
    rw [c2p125_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_125) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_125).overflow = false
    rw [c2p125_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_125) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_125).overflow = false
    rw [c2p125_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_125) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_125).overflow = false
    rw [c2p125_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_125) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_125).overflow = false
    rw [c2p125_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_125) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_125).overflow = false
    rw [c2p125_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_125) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_125).overflow = false
    rw [c2p125_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_125) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_125).overflow = false
    rw [c2p125_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_125) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_125).overflow = false
    rw [c2p125_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_125) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_125).overflow = false
    rw [c2p125_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_125) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_125).overflow = false
    rw [c2p125_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_125) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_125).overflow = false
    rw [c2p125_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_125) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_125).overflow = false
    rw [c2p125_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_125) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_125).overflow = false
    rw [c2p125_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_125) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_125).overflow = false
    rw [c2p125_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 126. -/
def start_2_126 : Level := canon clock2 126

checkpoints c2p126 := sched2 from start_2_126

theorem period_2_126 : Period clock2 126 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_126 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p126_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_126) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_126).overflow = false
    rw [c2p126_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_126) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_126).overflow = false
    rw [c2p126_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_126) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_126).overflow = false
    rw [c2p126_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_126) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_126).overflow = false
    rw [c2p126_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_126) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_126).overflow = false
    rw [c2p126_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_126) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_126).overflow = false
    rw [c2p126_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_126) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_126).overflow = false
    rw [c2p126_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_126) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_126).overflow = false
    rw [c2p126_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_126) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_126).overflow = false
    rw [c2p126_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_126) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_126).overflow = false
    rw [c2p126_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_126) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_126).overflow = false
    rw [c2p126_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_126) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_126).overflow = false
    rw [c2p126_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_126) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_126).overflow = false
    rw [c2p126_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_126) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_126).overflow = false
    rw [c2p126_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_126) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_126).overflow = false
    rw [c2p126_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_126) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_126).overflow = false
    rw [c2p126_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_126) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_126).overflow = false
    rw [c2p126_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_126) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_126).overflow = false
    rw [c2p126_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_126) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_126).overflow = false
    rw [c2p126_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 127. -/
def start_2_127 : Level := canon clock2 127

checkpoints c2p127 := sched2 from start_2_127

theorem period_2_127 : Period clock2 127 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_127 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p127_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_127) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_127).overflow = false
    rw [c2p127_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_127) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_127).overflow = false
    rw [c2p127_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_127) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_127).overflow = false
    rw [c2p127_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_127) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_127).overflow = false
    rw [c2p127_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_127) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_127).overflow = false
    rw [c2p127_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_127) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_127).overflow = false
    rw [c2p127_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_127) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_127).overflow = false
    rw [c2p127_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_127) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_127).overflow = false
    rw [c2p127_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_127) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_127).overflow = false
    rw [c2p127_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_127) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_127).overflow = false
    rw [c2p127_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_127) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_127).overflow = false
    rw [c2p127_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_127) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_127).overflow = false
    rw [c2p127_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_127) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_127).overflow = false
    rw [c2p127_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_127) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_127).overflow = false
    rw [c2p127_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_127) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_127).overflow = false
    rw [c2p127_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_127) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_127).overflow = false
    rw [c2p127_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_127) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_127).overflow = false
    rw [c2p127_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_127) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_127).overflow = false
    rw [c2p127_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_127) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_127).overflow = false
    rw [c2p127_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 128. -/
def start_2_128 : Level := canon clock2 128

checkpoints c2p128 := sched2 from start_2_128

theorem period_2_128 : Period clock2 128 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_128 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p128_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_128) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_128).overflow = false
    rw [c2p128_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_128) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_128).overflow = false
    rw [c2p128_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_128) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_128).overflow = false
    rw [c2p128_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_128) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_128).overflow = false
    rw [c2p128_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_128) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_128).overflow = false
    rw [c2p128_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_128) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_128).overflow = false
    rw [c2p128_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_128) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_128).overflow = false
    rw [c2p128_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_128) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_128).overflow = false
    rw [c2p128_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_128) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_128).overflow = false
    rw [c2p128_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_128) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_128).overflow = false
    rw [c2p128_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_128) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_128).overflow = false
    rw [c2p128_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_128) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_128).overflow = false
    rw [c2p128_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_128) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_128).overflow = false
    rw [c2p128_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_128) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_128).overflow = false
    rw [c2p128_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_128) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_128).overflow = false
    rw [c2p128_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_128) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_128).overflow = false
    rw [c2p128_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_128) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_128).overflow = false
    rw [c2p128_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_128) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_128).overflow = false
    rw [c2p128_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_128) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_128).overflow = false
    rw [c2p128_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 129. -/
def start_2_129 : Level := canon clock2 129

checkpoints c2p129 := sched2 from start_2_129

theorem period_2_129 : Period clock2 129 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_129 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p129_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_129) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_129).overflow = false
    rw [c2p129_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_129) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_129).overflow = false
    rw [c2p129_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_129) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_129).overflow = false
    rw [c2p129_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_129) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_129).overflow = false
    rw [c2p129_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_129) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_129).overflow = false
    rw [c2p129_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_129) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_129).overflow = false
    rw [c2p129_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_129) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_129).overflow = false
    rw [c2p129_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_129) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_129).overflow = false
    rw [c2p129_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_129) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_129).overflow = false
    rw [c2p129_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_129) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_129).overflow = false
    rw [c2p129_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_129) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_129).overflow = false
    rw [c2p129_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_129) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_129).overflow = false
    rw [c2p129_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_129) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_129).overflow = false
    rw [c2p129_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_129) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_129).overflow = false
    rw [c2p129_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_129) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_129).overflow = false
    rw [c2p129_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_129) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_129).overflow = false
    rw [c2p129_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_129) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_129).overflow = false
    rw [c2p129_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_129) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_129).overflow = false
    rw [c2p129_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_129) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_129).overflow = false
    rw [c2p129_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 130. -/
def start_2_130 : Level := canon clock2 130

checkpoints c2p130 := sched2 from start_2_130

theorem period_2_130 : Period clock2 130 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_130 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p130_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_130) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_130).overflow = false
    rw [c2p130_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_130) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_130).overflow = false
    rw [c2p130_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_130) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_130).overflow = false
    rw [c2p130_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_130) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_130).overflow = false
    rw [c2p130_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_130) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_130).overflow = false
    rw [c2p130_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_130) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_130).overflow = false
    rw [c2p130_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_130) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_130).overflow = false
    rw [c2p130_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_130) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_130).overflow = false
    rw [c2p130_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_130) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_130).overflow = false
    rw [c2p130_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_130) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_130).overflow = false
    rw [c2p130_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_130) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_130).overflow = false
    rw [c2p130_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_130) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_130).overflow = false
    rw [c2p130_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_130) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_130).overflow = false
    rw [c2p130_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_130) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_130).overflow = false
    rw [c2p130_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_130) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_130).overflow = false
    rw [c2p130_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_130) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_130).overflow = false
    rw [c2p130_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_130) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_130).overflow = false
    rw [c2p130_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_130) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_130).overflow = false
    rw [c2p130_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_130) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_130).overflow = false
    rw [c2p130_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 131. -/
def start_2_131 : Level := canon clock2 131

checkpoints c2p131 := sched2 from start_2_131

theorem period_2_131 : Period clock2 131 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_131 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p131_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_131) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_131).overflow = false
    rw [c2p131_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_131) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_131).overflow = false
    rw [c2p131_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_131) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_131).overflow = false
    rw [c2p131_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_131) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_131).overflow = false
    rw [c2p131_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_131) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_131).overflow = false
    rw [c2p131_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_131) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_131).overflow = false
    rw [c2p131_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_131) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_131).overflow = false
    rw [c2p131_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_131) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_131).overflow = false
    rw [c2p131_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_131) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_131).overflow = false
    rw [c2p131_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_131) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_131).overflow = false
    rw [c2p131_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_131) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_131).overflow = false
    rw [c2p131_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_131) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_131).overflow = false
    rw [c2p131_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_131) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_131).overflow = false
    rw [c2p131_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_131) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_131).overflow = false
    rw [c2p131_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_131) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_131).overflow = false
    rw [c2p131_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_131) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_131).overflow = false
    rw [c2p131_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_131) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_131).overflow = false
    rw [c2p131_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_131) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_131).overflow = false
    rw [c2p131_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_131) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_131).overflow = false
    rw [c2p131_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 132. -/
def start_2_132 : Level := canon clock2 132

checkpoints c2p132 := sched2 from start_2_132

theorem period_2_132 : Period clock2 132 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_132 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p132_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_132) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_132).overflow = false
    rw [c2p132_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_132) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_132).overflow = false
    rw [c2p132_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_132) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_132).overflow = false
    rw [c2p132_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_132) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_132).overflow = false
    rw [c2p132_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_132) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_132).overflow = false
    rw [c2p132_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_132) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_132).overflow = false
    rw [c2p132_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_132) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_132).overflow = false
    rw [c2p132_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_132) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_132).overflow = false
    rw [c2p132_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_132) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_132).overflow = false
    rw [c2p132_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_132) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_132).overflow = false
    rw [c2p132_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_132) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_132).overflow = false
    rw [c2p132_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_132) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_132).overflow = false
    rw [c2p132_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_132) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_132).overflow = false
    rw [c2p132_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_132) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_132).overflow = false
    rw [c2p132_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_132) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_132).overflow = false
    rw [c2p132_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_132) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_132).overflow = false
    rw [c2p132_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_132) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_132).overflow = false
    rw [c2p132_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_132) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_132).overflow = false
    rw [c2p132_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_132) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_132).overflow = false
    rw [c2p132_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 133. -/
def start_2_133 : Level := canon clock2 133

checkpoints c2p133 := sched2 from start_2_133

theorem period_2_133 : Period clock2 133 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_133 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p133_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_133) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_133).overflow = false
    rw [c2p133_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_133) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_133).overflow = false
    rw [c2p133_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_133) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_133).overflow = false
    rw [c2p133_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_133) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_133).overflow = false
    rw [c2p133_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_133) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_133).overflow = false
    rw [c2p133_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_133) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_133).overflow = false
    rw [c2p133_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_133) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_133).overflow = false
    rw [c2p133_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_133) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_133).overflow = false
    rw [c2p133_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_133) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_133).overflow = false
    rw [c2p133_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_133) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_133).overflow = false
    rw [c2p133_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_133) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_133).overflow = false
    rw [c2p133_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_133) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_133).overflow = false
    rw [c2p133_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_133) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_133).overflow = false
    rw [c2p133_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_133) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_133).overflow = false
    rw [c2p133_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_133) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_133).overflow = false
    rw [c2p133_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_133) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_133).overflow = false
    rw [c2p133_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_133) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_133).overflow = false
    rw [c2p133_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_133) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_133).overflow = false
    rw [c2p133_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_133) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_133).overflow = false
    rw [c2p133_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 134. -/
def start_2_134 : Level := canon clock2 134

checkpoints c2p134 := sched2 from start_2_134

theorem period_2_134 : Period clock2 134 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_134 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p134_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_134) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_134).overflow = false
    rw [c2p134_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_134) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_134).overflow = false
    rw [c2p134_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_134) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_134).overflow = false
    rw [c2p134_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_134) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_134).overflow = false
    rw [c2p134_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_134) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_134).overflow = false
    rw [c2p134_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_134) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_134).overflow = false
    rw [c2p134_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_134) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_134).overflow = false
    rw [c2p134_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_134) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_134).overflow = false
    rw [c2p134_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_134) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_134).overflow = false
    rw [c2p134_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_134) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_134).overflow = false
    rw [c2p134_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_134) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_134).overflow = false
    rw [c2p134_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_134) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_134).overflow = false
    rw [c2p134_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_134) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_134).overflow = false
    rw [c2p134_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_134) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_134).overflow = false
    rw [c2p134_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_134) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_134).overflow = false
    rw [c2p134_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_134) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_134).overflow = false
    rw [c2p134_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_134) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_134).overflow = false
    rw [c2p134_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_134) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_134).overflow = false
    rw [c2p134_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_134) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_134).overflow = false
    rw [c2p134_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 135. -/
def start_2_135 : Level := canon clock2 135

checkpoints c2p135 := sched2 from start_2_135

theorem period_2_135 : Period clock2 135 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_135 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p135_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_135) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_135).overflow = false
    rw [c2p135_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_135) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_135).overflow = false
    rw [c2p135_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_135) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_135).overflow = false
    rw [c2p135_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_135) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_135).overflow = false
    rw [c2p135_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_135) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_135).overflow = false
    rw [c2p135_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_135) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_135).overflow = false
    rw [c2p135_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_135) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_135).overflow = false
    rw [c2p135_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_135) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_135).overflow = false
    rw [c2p135_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_135) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_135).overflow = false
    rw [c2p135_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_135) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_135).overflow = false
    rw [c2p135_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_135) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_135).overflow = false
    rw [c2p135_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_135) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_135).overflow = false
    rw [c2p135_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_135) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_135).overflow = false
    rw [c2p135_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_135) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_135).overflow = false
    rw [c2p135_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_135) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_135).overflow = false
    rw [c2p135_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_135) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_135).overflow = false
    rw [c2p135_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_135) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_135).overflow = false
    rw [c2p135_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_135) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_135).overflow = false
    rw [c2p135_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_135) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_135).overflow = false
    rw [c2p135_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 136. -/
def start_2_136 : Level := canon clock2 136

checkpoints c2p136 := sched2 from start_2_136

theorem period_2_136 : Period clock2 136 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_136 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p136_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_136) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_136).overflow = false
    rw [c2p136_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_136) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_136).overflow = false
    rw [c2p136_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_136) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_136).overflow = false
    rw [c2p136_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_136) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_136).overflow = false
    rw [c2p136_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_136) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_136).overflow = false
    rw [c2p136_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_136) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_136).overflow = false
    rw [c2p136_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_136) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_136).overflow = false
    rw [c2p136_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_136) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_136).overflow = false
    rw [c2p136_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_136) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_136).overflow = false
    rw [c2p136_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_136) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_136).overflow = false
    rw [c2p136_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_136) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_136).overflow = false
    rw [c2p136_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_136) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_136).overflow = false
    rw [c2p136_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_136) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_136).overflow = false
    rw [c2p136_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_136) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_136).overflow = false
    rw [c2p136_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_136) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_136).overflow = false
    rw [c2p136_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_136) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_136).overflow = false
    rw [c2p136_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_136) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_136).overflow = false
    rw [c2p136_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_136) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_136).overflow = false
    rw [c2p136_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_136) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_136).overflow = false
    rw [c2p136_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 137. -/
def start_2_137 : Level := canon clock2 137

checkpoints c2p137 := sched2 from start_2_137

theorem period_2_137 : Period clock2 137 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_137 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p137_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_137) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_137).overflow = false
    rw [c2p137_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_137) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_137).overflow = false
    rw [c2p137_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_137) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_137).overflow = false
    rw [c2p137_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_137) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_137).overflow = false
    rw [c2p137_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_137) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_137).overflow = false
    rw [c2p137_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_137) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_137).overflow = false
    rw [c2p137_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_137) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_137).overflow = false
    rw [c2p137_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_137) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_137).overflow = false
    rw [c2p137_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_137) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_137).overflow = false
    rw [c2p137_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_137) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_137).overflow = false
    rw [c2p137_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_137) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_137).overflow = false
    rw [c2p137_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_137) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_137).overflow = false
    rw [c2p137_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_137) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_137).overflow = false
    rw [c2p137_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_137) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_137).overflow = false
    rw [c2p137_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_137) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_137).overflow = false
    rw [c2p137_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_137) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_137).overflow = false
    rw [c2p137_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_137) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_137).overflow = false
    rw [c2p137_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_137) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_137).overflow = false
    rw [c2p137_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_137) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_137).overflow = false
    rw [c2p137_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 138. -/
def start_2_138 : Level := canon clock2 138

checkpoints c2p138 := sched2 from start_2_138

theorem period_2_138 : Period clock2 138 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_138 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p138_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_138) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_138).overflow = false
    rw [c2p138_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_138) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_138).overflow = false
    rw [c2p138_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_138) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_138).overflow = false
    rw [c2p138_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_138) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_138).overflow = false
    rw [c2p138_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_138) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_138).overflow = false
    rw [c2p138_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_138) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_138).overflow = false
    rw [c2p138_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_138) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_138).overflow = false
    rw [c2p138_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_138) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_138).overflow = false
    rw [c2p138_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_138) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_138).overflow = false
    rw [c2p138_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_138) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_138).overflow = false
    rw [c2p138_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_138) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_138).overflow = false
    rw [c2p138_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_138) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_138).overflow = false
    rw [c2p138_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_138) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_138).overflow = false
    rw [c2p138_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_138) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_138).overflow = false
    rw [c2p138_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_138) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_138).overflow = false
    rw [c2p138_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_138) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_138).overflow = false
    rw [c2p138_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_138) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_138).overflow = false
    rw [c2p138_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_138) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_138).overflow = false
    rw [c2p138_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_138) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_138).overflow = false
    rw [c2p138_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 139. -/
def start_2_139 : Level := canon clock2 139

checkpoints c2p139 := sched2 from start_2_139

theorem period_2_139 : Period clock2 139 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_139 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p139_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_139) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_139).overflow = false
    rw [c2p139_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_139) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_139).overflow = false
    rw [c2p139_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_139) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_139).overflow = false
    rw [c2p139_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_139) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_139).overflow = false
    rw [c2p139_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_139) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_139).overflow = false
    rw [c2p139_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_139) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_139).overflow = false
    rw [c2p139_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_139) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_139).overflow = false
    rw [c2p139_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_139) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_139).overflow = false
    rw [c2p139_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_139) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_139).overflow = false
    rw [c2p139_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_139) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_139).overflow = false
    rw [c2p139_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_139) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_139).overflow = false
    rw [c2p139_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_139) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_139).overflow = false
    rw [c2p139_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_139) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_139).overflow = false
    rw [c2p139_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_139) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_139).overflow = false
    rw [c2p139_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_139) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_139).overflow = false
    rw [c2p139_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_139) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_139).overflow = false
    rw [c2p139_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_139) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_139).overflow = false
    rw [c2p139_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_139) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_139).overflow = false
    rw [c2p139_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_139) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_139).overflow = false
    rw [c2p139_run_19]
    circuit_decide

theorem periods_2_120 (j : ℕ) (h1 : 120 ≤ j) (h2 : j < 140) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_120, period_2_121, period_2_122, period_2_123, period_2_124, period_2_125,
    period_2_126, period_2_127, period_2_128, period_2_129, period_2_130, period_2_131,
    period_2_132, period_2_133, period_2_134, period_2_135, period_2_136, period_2_137,
    period_2_138, period_2_139]

assert_standard_axioms periods_2_120

end Redstone.Exhaustive.HopperClock
