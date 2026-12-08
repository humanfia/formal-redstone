import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `120 ≤ j < 150` (`periods_1_120`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 120. -/
def start_1_120 : Level := canon clock1 120

checkpoints c1p120 := sched1 from start_1_120

theorem period_1_120 : Period clock1 120 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_120 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p120_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_120) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_120).overflow = false
    rw [c1p120_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_120) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_120).overflow = false
    rw [c1p120_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_120) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_120).overflow = false
    rw [c1p120_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_120) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_120).overflow = false
    rw [c1p120_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_120) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_120).overflow = false
    rw [c1p120_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_120) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_120).overflow = false
    rw [c1p120_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_120) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_120).overflow = false
    rw [c1p120_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_120) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_120).overflow = false
    rw [c1p120_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_120) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_120).overflow = false
    rw [c1p120_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_120) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_120).overflow = false
    rw [c1p120_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_120) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_120).overflow = false
    rw [c1p120_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_120) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_120).overflow = false
    rw [c1p120_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_120) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_120).overflow = false
    rw [c1p120_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 121. -/
def start_1_121 : Level := canon clock1 121

checkpoints c1p121 := sched1 from start_1_121

theorem period_1_121 : Period clock1 121 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_121 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p121_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_121) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_121).overflow = false
    rw [c1p121_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_121) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_121).overflow = false
    rw [c1p121_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_121) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_121).overflow = false
    rw [c1p121_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_121) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_121).overflow = false
    rw [c1p121_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_121) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_121).overflow = false
    rw [c1p121_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_121) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_121).overflow = false
    rw [c1p121_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_121) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_121).overflow = false
    rw [c1p121_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_121) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_121).overflow = false
    rw [c1p121_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_121) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_121).overflow = false
    rw [c1p121_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_121) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_121).overflow = false
    rw [c1p121_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_121) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_121).overflow = false
    rw [c1p121_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_121) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_121).overflow = false
    rw [c1p121_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_121) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_121).overflow = false
    rw [c1p121_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 122. -/
def start_1_122 : Level := canon clock1 122

checkpoints c1p122 := sched1 from start_1_122

theorem period_1_122 : Period clock1 122 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_122 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p122_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_122) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_122).overflow = false
    rw [c1p122_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_122) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_122).overflow = false
    rw [c1p122_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_122) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_122).overflow = false
    rw [c1p122_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_122) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_122).overflow = false
    rw [c1p122_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_122) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_122).overflow = false
    rw [c1p122_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_122) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_122).overflow = false
    rw [c1p122_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_122) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_122).overflow = false
    rw [c1p122_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_122) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_122).overflow = false
    rw [c1p122_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_122) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_122).overflow = false
    rw [c1p122_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_122) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_122).overflow = false
    rw [c1p122_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_122) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_122).overflow = false
    rw [c1p122_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_122) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_122).overflow = false
    rw [c1p122_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_122) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_122).overflow = false
    rw [c1p122_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 123. -/
def start_1_123 : Level := canon clock1 123

checkpoints c1p123 := sched1 from start_1_123

theorem period_1_123 : Period clock1 123 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_123 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p123_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_123) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_123).overflow = false
    rw [c1p123_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_123) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_123).overflow = false
    rw [c1p123_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_123) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_123).overflow = false
    rw [c1p123_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_123) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_123).overflow = false
    rw [c1p123_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_123) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_123).overflow = false
    rw [c1p123_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_123) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_123).overflow = false
    rw [c1p123_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_123) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_123).overflow = false
    rw [c1p123_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_123) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_123).overflow = false
    rw [c1p123_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_123) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_123).overflow = false
    rw [c1p123_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_123) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_123).overflow = false
    rw [c1p123_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_123) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_123).overflow = false
    rw [c1p123_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_123) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_123).overflow = false
    rw [c1p123_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_123) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_123).overflow = false
    rw [c1p123_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 124. -/
def start_1_124 : Level := canon clock1 124

checkpoints c1p124 := sched1 from start_1_124

theorem period_1_124 : Period clock1 124 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_124 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p124_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_124) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_124).overflow = false
    rw [c1p124_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_124) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_124).overflow = false
    rw [c1p124_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_124) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_124).overflow = false
    rw [c1p124_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_124) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_124).overflow = false
    rw [c1p124_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_124) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_124).overflow = false
    rw [c1p124_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_124) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_124).overflow = false
    rw [c1p124_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_124) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_124).overflow = false
    rw [c1p124_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_124) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_124).overflow = false
    rw [c1p124_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_124) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_124).overflow = false
    rw [c1p124_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_124) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_124).overflow = false
    rw [c1p124_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_124) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_124).overflow = false
    rw [c1p124_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_124) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_124).overflow = false
    rw [c1p124_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_124) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_124).overflow = false
    rw [c1p124_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 125. -/
def start_1_125 : Level := canon clock1 125

checkpoints c1p125 := sched1 from start_1_125

theorem period_1_125 : Period clock1 125 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_125 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p125_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_125) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_125).overflow = false
    rw [c1p125_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_125) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_125).overflow = false
    rw [c1p125_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_125) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_125).overflow = false
    rw [c1p125_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_125) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_125).overflow = false
    rw [c1p125_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_125) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_125).overflow = false
    rw [c1p125_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_125) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_125).overflow = false
    rw [c1p125_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_125) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_125).overflow = false
    rw [c1p125_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_125) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_125).overflow = false
    rw [c1p125_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_125) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_125).overflow = false
    rw [c1p125_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_125) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_125).overflow = false
    rw [c1p125_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_125) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_125).overflow = false
    rw [c1p125_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_125) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_125).overflow = false
    rw [c1p125_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_125) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_125).overflow = false
    rw [c1p125_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 126. -/
def start_1_126 : Level := canon clock1 126

checkpoints c1p126 := sched1 from start_1_126

theorem period_1_126 : Period clock1 126 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_126 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p126_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_126) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_126).overflow = false
    rw [c1p126_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_126) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_126).overflow = false
    rw [c1p126_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_126) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_126).overflow = false
    rw [c1p126_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_126) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_126).overflow = false
    rw [c1p126_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_126) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_126).overflow = false
    rw [c1p126_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_126) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_126).overflow = false
    rw [c1p126_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_126) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_126).overflow = false
    rw [c1p126_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_126) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_126).overflow = false
    rw [c1p126_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_126) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_126).overflow = false
    rw [c1p126_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_126) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_126).overflow = false
    rw [c1p126_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_126) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_126).overflow = false
    rw [c1p126_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_126) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_126).overflow = false
    rw [c1p126_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_126) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_126).overflow = false
    rw [c1p126_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 127. -/
def start_1_127 : Level := canon clock1 127

checkpoints c1p127 := sched1 from start_1_127

theorem period_1_127 : Period clock1 127 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_127 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p127_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_127) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_127).overflow = false
    rw [c1p127_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_127) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_127).overflow = false
    rw [c1p127_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_127) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_127).overflow = false
    rw [c1p127_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_127) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_127).overflow = false
    rw [c1p127_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_127) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_127).overflow = false
    rw [c1p127_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_127) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_127).overflow = false
    rw [c1p127_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_127) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_127).overflow = false
    rw [c1p127_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_127) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_127).overflow = false
    rw [c1p127_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_127) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_127).overflow = false
    rw [c1p127_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_127) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_127).overflow = false
    rw [c1p127_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_127) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_127).overflow = false
    rw [c1p127_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_127) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_127).overflow = false
    rw [c1p127_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_127) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_127).overflow = false
    rw [c1p127_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 128. -/
def start_1_128 : Level := canon clock1 128

checkpoints c1p128 := sched1 from start_1_128

theorem period_1_128 : Period clock1 128 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_128 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p128_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_128) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_128).overflow = false
    rw [c1p128_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_128) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_128).overflow = false
    rw [c1p128_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_128) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_128).overflow = false
    rw [c1p128_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_128) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_128).overflow = false
    rw [c1p128_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_128) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_128).overflow = false
    rw [c1p128_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_128) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_128).overflow = false
    rw [c1p128_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_128) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_128).overflow = false
    rw [c1p128_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_128) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_128).overflow = false
    rw [c1p128_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_128) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_128).overflow = false
    rw [c1p128_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_128) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_128).overflow = false
    rw [c1p128_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_128) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_128).overflow = false
    rw [c1p128_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_128) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_128).overflow = false
    rw [c1p128_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_128) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_128).overflow = false
    rw [c1p128_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 129. -/
def start_1_129 : Level := canon clock1 129

checkpoints c1p129 := sched1 from start_1_129

theorem period_1_129 : Period clock1 129 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_129 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p129_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_129) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_129).overflow = false
    rw [c1p129_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_129) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_129).overflow = false
    rw [c1p129_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_129) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_129).overflow = false
    rw [c1p129_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_129) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_129).overflow = false
    rw [c1p129_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_129) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_129).overflow = false
    rw [c1p129_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_129) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_129).overflow = false
    rw [c1p129_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_129) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_129).overflow = false
    rw [c1p129_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_129) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_129).overflow = false
    rw [c1p129_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_129) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_129).overflow = false
    rw [c1p129_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_129) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_129).overflow = false
    rw [c1p129_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_129) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_129).overflow = false
    rw [c1p129_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_129) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_129).overflow = false
    rw [c1p129_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_129) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_129).overflow = false
    rw [c1p129_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 130. -/
def start_1_130 : Level := canon clock1 130

checkpoints c1p130 := sched1 from start_1_130

theorem period_1_130 : Period clock1 130 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_130 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p130_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_130) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_130).overflow = false
    rw [c1p130_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_130) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_130).overflow = false
    rw [c1p130_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_130) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_130).overflow = false
    rw [c1p130_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_130) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_130).overflow = false
    rw [c1p130_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_130) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_130).overflow = false
    rw [c1p130_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_130) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_130).overflow = false
    rw [c1p130_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_130) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_130).overflow = false
    rw [c1p130_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_130) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_130).overflow = false
    rw [c1p130_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_130) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_130).overflow = false
    rw [c1p130_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_130) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_130).overflow = false
    rw [c1p130_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_130) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_130).overflow = false
    rw [c1p130_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_130) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_130).overflow = false
    rw [c1p130_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_130) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_130).overflow = false
    rw [c1p130_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 131. -/
def start_1_131 : Level := canon clock1 131

checkpoints c1p131 := sched1 from start_1_131

theorem period_1_131 : Period clock1 131 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_131 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p131_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_131) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_131).overflow = false
    rw [c1p131_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_131) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_131).overflow = false
    rw [c1p131_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_131) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_131).overflow = false
    rw [c1p131_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_131) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_131).overflow = false
    rw [c1p131_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_131) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_131).overflow = false
    rw [c1p131_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_131) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_131).overflow = false
    rw [c1p131_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_131) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_131).overflow = false
    rw [c1p131_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_131) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_131).overflow = false
    rw [c1p131_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_131) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_131).overflow = false
    rw [c1p131_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_131) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_131).overflow = false
    rw [c1p131_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_131) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_131).overflow = false
    rw [c1p131_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_131) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_131).overflow = false
    rw [c1p131_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_131) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_131).overflow = false
    rw [c1p131_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 132. -/
def start_1_132 : Level := canon clock1 132

checkpoints c1p132 := sched1 from start_1_132

theorem period_1_132 : Period clock1 132 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_132 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p132_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_132) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_132).overflow = false
    rw [c1p132_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_132) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_132).overflow = false
    rw [c1p132_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_132) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_132).overflow = false
    rw [c1p132_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_132) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_132).overflow = false
    rw [c1p132_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_132) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_132).overflow = false
    rw [c1p132_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_132) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_132).overflow = false
    rw [c1p132_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_132) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_132).overflow = false
    rw [c1p132_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_132) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_132).overflow = false
    rw [c1p132_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_132) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_132).overflow = false
    rw [c1p132_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_132) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_132).overflow = false
    rw [c1p132_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_132) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_132).overflow = false
    rw [c1p132_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_132) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_132).overflow = false
    rw [c1p132_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_132) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_132).overflow = false
    rw [c1p132_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 133. -/
def start_1_133 : Level := canon clock1 133

checkpoints c1p133 := sched1 from start_1_133

theorem period_1_133 : Period clock1 133 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_133 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p133_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_133) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_133).overflow = false
    rw [c1p133_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_133) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_133).overflow = false
    rw [c1p133_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_133) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_133).overflow = false
    rw [c1p133_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_133) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_133).overflow = false
    rw [c1p133_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_133) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_133).overflow = false
    rw [c1p133_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_133) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_133).overflow = false
    rw [c1p133_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_133) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_133).overflow = false
    rw [c1p133_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_133) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_133).overflow = false
    rw [c1p133_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_133) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_133).overflow = false
    rw [c1p133_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_133) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_133).overflow = false
    rw [c1p133_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_133) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_133).overflow = false
    rw [c1p133_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_133) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_133).overflow = false
    rw [c1p133_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_133) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_133).overflow = false
    rw [c1p133_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 134. -/
def start_1_134 : Level := canon clock1 134

checkpoints c1p134 := sched1 from start_1_134

theorem period_1_134 : Period clock1 134 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_134 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p134_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_134) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_134).overflow = false
    rw [c1p134_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_134) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_134).overflow = false
    rw [c1p134_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_134) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_134).overflow = false
    rw [c1p134_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_134) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_134).overflow = false
    rw [c1p134_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_134) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_134).overflow = false
    rw [c1p134_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_134) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_134).overflow = false
    rw [c1p134_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_134) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_134).overflow = false
    rw [c1p134_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_134) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_134).overflow = false
    rw [c1p134_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_134) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_134).overflow = false
    rw [c1p134_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_134) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_134).overflow = false
    rw [c1p134_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_134) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_134).overflow = false
    rw [c1p134_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_134) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_134).overflow = false
    rw [c1p134_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_134) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_134).overflow = false
    rw [c1p134_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 135. -/
def start_1_135 : Level := canon clock1 135

checkpoints c1p135 := sched1 from start_1_135

theorem period_1_135 : Period clock1 135 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_135 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p135_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_135) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_135).overflow = false
    rw [c1p135_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_135) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_135).overflow = false
    rw [c1p135_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_135) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_135).overflow = false
    rw [c1p135_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_135) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_135).overflow = false
    rw [c1p135_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_135) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_135).overflow = false
    rw [c1p135_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_135) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_135).overflow = false
    rw [c1p135_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_135) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_135).overflow = false
    rw [c1p135_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_135) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_135).overflow = false
    rw [c1p135_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_135) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_135).overflow = false
    rw [c1p135_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_135) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_135).overflow = false
    rw [c1p135_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_135) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_135).overflow = false
    rw [c1p135_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_135) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_135).overflow = false
    rw [c1p135_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_135) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_135).overflow = false
    rw [c1p135_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 136. -/
def start_1_136 : Level := canon clock1 136

checkpoints c1p136 := sched1 from start_1_136

theorem period_1_136 : Period clock1 136 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_136 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p136_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_136) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_136).overflow = false
    rw [c1p136_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_136) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_136).overflow = false
    rw [c1p136_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_136) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_136).overflow = false
    rw [c1p136_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_136) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_136).overflow = false
    rw [c1p136_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_136) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_136).overflow = false
    rw [c1p136_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_136) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_136).overflow = false
    rw [c1p136_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_136) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_136).overflow = false
    rw [c1p136_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_136) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_136).overflow = false
    rw [c1p136_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_136) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_136).overflow = false
    rw [c1p136_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_136) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_136).overflow = false
    rw [c1p136_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_136) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_136).overflow = false
    rw [c1p136_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_136) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_136).overflow = false
    rw [c1p136_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_136) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_136).overflow = false
    rw [c1p136_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 137. -/
def start_1_137 : Level := canon clock1 137

checkpoints c1p137 := sched1 from start_1_137

theorem period_1_137 : Period clock1 137 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_137 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p137_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_137) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_137).overflow = false
    rw [c1p137_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_137) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_137).overflow = false
    rw [c1p137_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_137) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_137).overflow = false
    rw [c1p137_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_137) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_137).overflow = false
    rw [c1p137_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_137) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_137).overflow = false
    rw [c1p137_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_137) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_137).overflow = false
    rw [c1p137_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_137) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_137).overflow = false
    rw [c1p137_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_137) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_137).overflow = false
    rw [c1p137_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_137) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_137).overflow = false
    rw [c1p137_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_137) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_137).overflow = false
    rw [c1p137_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_137) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_137).overflow = false
    rw [c1p137_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_137) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_137).overflow = false
    rw [c1p137_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_137) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_137).overflow = false
    rw [c1p137_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 138. -/
def start_1_138 : Level := canon clock1 138

checkpoints c1p138 := sched1 from start_1_138

theorem period_1_138 : Period clock1 138 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_138 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p138_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_138) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_138).overflow = false
    rw [c1p138_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_138) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_138).overflow = false
    rw [c1p138_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_138) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_138).overflow = false
    rw [c1p138_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_138) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_138).overflow = false
    rw [c1p138_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_138) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_138).overflow = false
    rw [c1p138_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_138) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_138).overflow = false
    rw [c1p138_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_138) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_138).overflow = false
    rw [c1p138_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_138) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_138).overflow = false
    rw [c1p138_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_138) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_138).overflow = false
    rw [c1p138_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_138) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_138).overflow = false
    rw [c1p138_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_138) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_138).overflow = false
    rw [c1p138_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_138) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_138).overflow = false
    rw [c1p138_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_138) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_138).overflow = false
    rw [c1p138_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 139. -/
def start_1_139 : Level := canon clock1 139

checkpoints c1p139 := sched1 from start_1_139

theorem period_1_139 : Period clock1 139 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_139 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p139_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_139) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_139).overflow = false
    rw [c1p139_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_139) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_139).overflow = false
    rw [c1p139_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_139) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_139).overflow = false
    rw [c1p139_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_139) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_139).overflow = false
    rw [c1p139_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_139) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_139).overflow = false
    rw [c1p139_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_139) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_139).overflow = false
    rw [c1p139_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_139) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_139).overflow = false
    rw [c1p139_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_139) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_139).overflow = false
    rw [c1p139_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_139) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_139).overflow = false
    rw [c1p139_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_139) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_139).overflow = false
    rw [c1p139_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_139) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_139).overflow = false
    rw [c1p139_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_139) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_139).overflow = false
    rw [c1p139_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_139) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_139).overflow = false
    rw [c1p139_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 140. -/
def start_1_140 : Level := canon clock1 140

checkpoints c1p140 := sched1 from start_1_140

theorem period_1_140 : Period clock1 140 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_140 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p140_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_140) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_140).overflow = false
    rw [c1p140_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_140) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_140).overflow = false
    rw [c1p140_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_140) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_140).overflow = false
    rw [c1p140_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_140) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_140).overflow = false
    rw [c1p140_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_140) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_140).overflow = false
    rw [c1p140_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_140) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_140).overflow = false
    rw [c1p140_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_140) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_140).overflow = false
    rw [c1p140_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_140) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_140).overflow = false
    rw [c1p140_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_140) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_140).overflow = false
    rw [c1p140_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_140) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_140).overflow = false
    rw [c1p140_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_140) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_140).overflow = false
    rw [c1p140_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_140) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_140).overflow = false
    rw [c1p140_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_140) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_140).overflow = false
    rw [c1p140_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 141. -/
def start_1_141 : Level := canon clock1 141

checkpoints c1p141 := sched1 from start_1_141

theorem period_1_141 : Period clock1 141 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_141 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p141_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_141) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_141).overflow = false
    rw [c1p141_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_141) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_141).overflow = false
    rw [c1p141_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_141) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_141).overflow = false
    rw [c1p141_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_141) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_141).overflow = false
    rw [c1p141_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_141) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_141).overflow = false
    rw [c1p141_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_141) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_141).overflow = false
    rw [c1p141_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_141) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_141).overflow = false
    rw [c1p141_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_141) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_141).overflow = false
    rw [c1p141_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_141) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_141).overflow = false
    rw [c1p141_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_141) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_141).overflow = false
    rw [c1p141_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_141) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_141).overflow = false
    rw [c1p141_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_141) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_141).overflow = false
    rw [c1p141_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_141) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_141).overflow = false
    rw [c1p141_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 142. -/
def start_1_142 : Level := canon clock1 142

checkpoints c1p142 := sched1 from start_1_142

theorem period_1_142 : Period clock1 142 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_142 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p142_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_142) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_142).overflow = false
    rw [c1p142_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_142) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_142).overflow = false
    rw [c1p142_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_142) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_142).overflow = false
    rw [c1p142_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_142) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_142).overflow = false
    rw [c1p142_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_142) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_142).overflow = false
    rw [c1p142_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_142) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_142).overflow = false
    rw [c1p142_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_142) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_142).overflow = false
    rw [c1p142_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_142) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_142).overflow = false
    rw [c1p142_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_142) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_142).overflow = false
    rw [c1p142_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_142) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_142).overflow = false
    rw [c1p142_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_142) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_142).overflow = false
    rw [c1p142_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_142) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_142).overflow = false
    rw [c1p142_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_142) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_142).overflow = false
    rw [c1p142_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 143. -/
def start_1_143 : Level := canon clock1 143

checkpoints c1p143 := sched1 from start_1_143

theorem period_1_143 : Period clock1 143 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_143 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p143_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_143) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_143).overflow = false
    rw [c1p143_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_143) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_143).overflow = false
    rw [c1p143_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_143) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_143).overflow = false
    rw [c1p143_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_143) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_143).overflow = false
    rw [c1p143_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_143) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_143).overflow = false
    rw [c1p143_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_143) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_143).overflow = false
    rw [c1p143_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_143) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_143).overflow = false
    rw [c1p143_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_143) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_143).overflow = false
    rw [c1p143_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_143) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_143).overflow = false
    rw [c1p143_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_143) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_143).overflow = false
    rw [c1p143_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_143) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_143).overflow = false
    rw [c1p143_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_143) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_143).overflow = false
    rw [c1p143_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_143) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_143).overflow = false
    rw [c1p143_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 144. -/
def start_1_144 : Level := canon clock1 144

checkpoints c1p144 := sched1 from start_1_144

theorem period_1_144 : Period clock1 144 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_144 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p144_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_144) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_144).overflow = false
    rw [c1p144_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_144) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_144).overflow = false
    rw [c1p144_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_144) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_144).overflow = false
    rw [c1p144_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_144) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_144).overflow = false
    rw [c1p144_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_144) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_144).overflow = false
    rw [c1p144_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_144) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_144).overflow = false
    rw [c1p144_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_144) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_144).overflow = false
    rw [c1p144_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_144) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_144).overflow = false
    rw [c1p144_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_144) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_144).overflow = false
    rw [c1p144_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_144) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_144).overflow = false
    rw [c1p144_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_144) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_144).overflow = false
    rw [c1p144_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_144) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_144).overflow = false
    rw [c1p144_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_144) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_144).overflow = false
    rw [c1p144_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 145. -/
def start_1_145 : Level := canon clock1 145

checkpoints c1p145 := sched1 from start_1_145

theorem period_1_145 : Period clock1 145 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_145 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p145_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_145) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_145).overflow = false
    rw [c1p145_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_145) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_145).overflow = false
    rw [c1p145_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_145) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_145).overflow = false
    rw [c1p145_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_145) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_145).overflow = false
    rw [c1p145_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_145) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_145).overflow = false
    rw [c1p145_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_145) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_145).overflow = false
    rw [c1p145_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_145) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_145).overflow = false
    rw [c1p145_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_145) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_145).overflow = false
    rw [c1p145_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_145) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_145).overflow = false
    rw [c1p145_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_145) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_145).overflow = false
    rw [c1p145_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_145) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_145).overflow = false
    rw [c1p145_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_145) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_145).overflow = false
    rw [c1p145_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_145) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_145).overflow = false
    rw [c1p145_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 146. -/
def start_1_146 : Level := canon clock1 146

checkpoints c1p146 := sched1 from start_1_146

theorem period_1_146 : Period clock1 146 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_146 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p146_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_146) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_146).overflow = false
    rw [c1p146_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_146) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_146).overflow = false
    rw [c1p146_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_146) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_146).overflow = false
    rw [c1p146_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_146) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_146).overflow = false
    rw [c1p146_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_146) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_146).overflow = false
    rw [c1p146_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_146) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_146).overflow = false
    rw [c1p146_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_146) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_146).overflow = false
    rw [c1p146_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_146) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_146).overflow = false
    rw [c1p146_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_146) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_146).overflow = false
    rw [c1p146_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_146) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_146).overflow = false
    rw [c1p146_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_146) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_146).overflow = false
    rw [c1p146_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_146) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_146).overflow = false
    rw [c1p146_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_146) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_146).overflow = false
    rw [c1p146_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 147. -/
def start_1_147 : Level := canon clock1 147

checkpoints c1p147 := sched1 from start_1_147

theorem period_1_147 : Period clock1 147 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_147 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p147_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_147) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_147).overflow = false
    rw [c1p147_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_147) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_147).overflow = false
    rw [c1p147_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_147) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_147).overflow = false
    rw [c1p147_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_147) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_147).overflow = false
    rw [c1p147_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_147) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_147).overflow = false
    rw [c1p147_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_147) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_147).overflow = false
    rw [c1p147_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_147) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_147).overflow = false
    rw [c1p147_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_147) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_147).overflow = false
    rw [c1p147_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_147) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_147).overflow = false
    rw [c1p147_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_147) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_147).overflow = false
    rw [c1p147_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_147) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_147).overflow = false
    rw [c1p147_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_147) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_147).overflow = false
    rw [c1p147_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_147) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_147).overflow = false
    rw [c1p147_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 148. -/
def start_1_148 : Level := canon clock1 148

checkpoints c1p148 := sched1 from start_1_148

theorem period_1_148 : Period clock1 148 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_148 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p148_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_148) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_148).overflow = false
    rw [c1p148_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_148) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_148).overflow = false
    rw [c1p148_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_148) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_148).overflow = false
    rw [c1p148_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_148) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_148).overflow = false
    rw [c1p148_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_148) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_148).overflow = false
    rw [c1p148_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_148) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_148).overflow = false
    rw [c1p148_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_148) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_148).overflow = false
    rw [c1p148_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_148) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_148).overflow = false
    rw [c1p148_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_148) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_148).overflow = false
    rw [c1p148_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_148) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_148).overflow = false
    rw [c1p148_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_148) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_148).overflow = false
    rw [c1p148_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_148) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_148).overflow = false
    rw [c1p148_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_148) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_148).overflow = false
    rw [c1p148_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 149. -/
def start_1_149 : Level := canon clock1 149

checkpoints c1p149 := sched1 from start_1_149

theorem period_1_149 : Period clock1 149 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_149 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p149_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_149) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_149).overflow = false
    rw [c1p149_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_149) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_149).overflow = false
    rw [c1p149_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_149) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_149).overflow = false
    rw [c1p149_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_149) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_149).overflow = false
    rw [c1p149_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_149) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_149).overflow = false
    rw [c1p149_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_149) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_149).overflow = false
    rw [c1p149_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_149) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_149).overflow = false
    rw [c1p149_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_149) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_149).overflow = false
    rw [c1p149_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_149) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_149).overflow = false
    rw [c1p149_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_149) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_149).overflow = false
    rw [c1p149_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_149) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_149).overflow = false
    rw [c1p149_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_149) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_149).overflow = false
    rw [c1p149_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_149) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_149).overflow = false
    rw [c1p149_run_13]
    circuit_decide

theorem periods_1_120 (j : ℕ) (h1 : 120 ≤ j) (h2 : j < 150) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_120, period_1_121, period_1_122, period_1_123, period_1_124, period_1_125,
    period_1_126, period_1_127, period_1_128, period_1_129, period_1_130, period_1_131,
    period_1_132, period_1_133, period_1_134, period_1_135, period_1_136, period_1_137,
    period_1_138, period_1_139, period_1_140, period_1_141, period_1_142, period_1_143,
    period_1_144, period_1_145, period_1_146, period_1_147, period_1_148, period_1_149]

assert_standard_axioms periods_1_120

end Redstone.Exhaustive.HopperClock
