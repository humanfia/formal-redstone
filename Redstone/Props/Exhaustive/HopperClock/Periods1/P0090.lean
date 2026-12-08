import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `90 ≤ j < 120` (`periods_1_90`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 90. -/
def start_1_90 : Level := canon clock1 90

checkpoints c1p90 := sched1 from start_1_90

theorem period_1_90 : Period clock1 90 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_90 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p90_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_90) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_90).overflow = false
    rw [c1p90_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_90) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_90).overflow = false
    rw [c1p90_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_90) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_90).overflow = false
    rw [c1p90_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_90) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_90).overflow = false
    rw [c1p90_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_90) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_90).overflow = false
    rw [c1p90_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_90) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_90).overflow = false
    rw [c1p90_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_90) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_90).overflow = false
    rw [c1p90_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_90) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_90).overflow = false
    rw [c1p90_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_90) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_90).overflow = false
    rw [c1p90_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_90) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_90).overflow = false
    rw [c1p90_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_90) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_90).overflow = false
    rw [c1p90_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_90) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_90).overflow = false
    rw [c1p90_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_90) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_90).overflow = false
    rw [c1p90_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 91. -/
def start_1_91 : Level := canon clock1 91

checkpoints c1p91 := sched1 from start_1_91

theorem period_1_91 : Period clock1 91 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_91 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p91_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_91) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_91).overflow = false
    rw [c1p91_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_91) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_91).overflow = false
    rw [c1p91_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_91) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_91).overflow = false
    rw [c1p91_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_91) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_91).overflow = false
    rw [c1p91_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_91) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_91).overflow = false
    rw [c1p91_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_91) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_91).overflow = false
    rw [c1p91_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_91) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_91).overflow = false
    rw [c1p91_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_91) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_91).overflow = false
    rw [c1p91_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_91) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_91).overflow = false
    rw [c1p91_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_91) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_91).overflow = false
    rw [c1p91_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_91) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_91).overflow = false
    rw [c1p91_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_91) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_91).overflow = false
    rw [c1p91_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_91) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_91).overflow = false
    rw [c1p91_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 92. -/
def start_1_92 : Level := canon clock1 92

checkpoints c1p92 := sched1 from start_1_92

theorem period_1_92 : Period clock1 92 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_92 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p92_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_92) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_92).overflow = false
    rw [c1p92_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_92) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_92).overflow = false
    rw [c1p92_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_92) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_92).overflow = false
    rw [c1p92_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_92) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_92).overflow = false
    rw [c1p92_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_92) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_92).overflow = false
    rw [c1p92_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_92) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_92).overflow = false
    rw [c1p92_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_92) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_92).overflow = false
    rw [c1p92_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_92) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_92).overflow = false
    rw [c1p92_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_92) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_92).overflow = false
    rw [c1p92_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_92) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_92).overflow = false
    rw [c1p92_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_92) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_92).overflow = false
    rw [c1p92_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_92) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_92).overflow = false
    rw [c1p92_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_92) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_92).overflow = false
    rw [c1p92_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 93. -/
def start_1_93 : Level := canon clock1 93

checkpoints c1p93 := sched1 from start_1_93

theorem period_1_93 : Period clock1 93 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_93 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p93_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_93) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_93).overflow = false
    rw [c1p93_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_93) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_93).overflow = false
    rw [c1p93_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_93) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_93).overflow = false
    rw [c1p93_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_93) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_93).overflow = false
    rw [c1p93_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_93) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_93).overflow = false
    rw [c1p93_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_93) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_93).overflow = false
    rw [c1p93_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_93) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_93).overflow = false
    rw [c1p93_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_93) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_93).overflow = false
    rw [c1p93_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_93) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_93).overflow = false
    rw [c1p93_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_93) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_93).overflow = false
    rw [c1p93_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_93) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_93).overflow = false
    rw [c1p93_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_93) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_93).overflow = false
    rw [c1p93_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_93) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_93).overflow = false
    rw [c1p93_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 94. -/
def start_1_94 : Level := canon clock1 94

checkpoints c1p94 := sched1 from start_1_94

theorem period_1_94 : Period clock1 94 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_94 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p94_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_94) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_94).overflow = false
    rw [c1p94_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_94) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_94).overflow = false
    rw [c1p94_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_94) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_94).overflow = false
    rw [c1p94_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_94) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_94).overflow = false
    rw [c1p94_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_94) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_94).overflow = false
    rw [c1p94_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_94) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_94).overflow = false
    rw [c1p94_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_94) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_94).overflow = false
    rw [c1p94_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_94) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_94).overflow = false
    rw [c1p94_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_94) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_94).overflow = false
    rw [c1p94_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_94) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_94).overflow = false
    rw [c1p94_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_94) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_94).overflow = false
    rw [c1p94_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_94) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_94).overflow = false
    rw [c1p94_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_94) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_94).overflow = false
    rw [c1p94_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 95. -/
def start_1_95 : Level := canon clock1 95

checkpoints c1p95 := sched1 from start_1_95

theorem period_1_95 : Period clock1 95 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_95 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p95_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_95) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_95).overflow = false
    rw [c1p95_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_95) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_95).overflow = false
    rw [c1p95_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_95) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_95).overflow = false
    rw [c1p95_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_95) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_95).overflow = false
    rw [c1p95_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_95) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_95).overflow = false
    rw [c1p95_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_95) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_95).overflow = false
    rw [c1p95_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_95) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_95).overflow = false
    rw [c1p95_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_95) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_95).overflow = false
    rw [c1p95_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_95) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_95).overflow = false
    rw [c1p95_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_95) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_95).overflow = false
    rw [c1p95_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_95) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_95).overflow = false
    rw [c1p95_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_95) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_95).overflow = false
    rw [c1p95_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_95) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_95).overflow = false
    rw [c1p95_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 96. -/
def start_1_96 : Level := canon clock1 96

checkpoints c1p96 := sched1 from start_1_96

theorem period_1_96 : Period clock1 96 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_96 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p96_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_96) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_96).overflow = false
    rw [c1p96_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_96) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_96).overflow = false
    rw [c1p96_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_96) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_96).overflow = false
    rw [c1p96_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_96) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_96).overflow = false
    rw [c1p96_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_96) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_96).overflow = false
    rw [c1p96_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_96) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_96).overflow = false
    rw [c1p96_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_96) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_96).overflow = false
    rw [c1p96_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_96) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_96).overflow = false
    rw [c1p96_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_96) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_96).overflow = false
    rw [c1p96_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_96) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_96).overflow = false
    rw [c1p96_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_96) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_96).overflow = false
    rw [c1p96_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_96) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_96).overflow = false
    rw [c1p96_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_96) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_96).overflow = false
    rw [c1p96_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 97. -/
def start_1_97 : Level := canon clock1 97

checkpoints c1p97 := sched1 from start_1_97

theorem period_1_97 : Period clock1 97 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_97 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p97_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_97) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_97).overflow = false
    rw [c1p97_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_97) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_97).overflow = false
    rw [c1p97_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_97) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_97).overflow = false
    rw [c1p97_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_97) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_97).overflow = false
    rw [c1p97_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_97) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_97).overflow = false
    rw [c1p97_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_97) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_97).overflow = false
    rw [c1p97_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_97) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_97).overflow = false
    rw [c1p97_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_97) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_97).overflow = false
    rw [c1p97_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_97) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_97).overflow = false
    rw [c1p97_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_97) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_97).overflow = false
    rw [c1p97_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_97) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_97).overflow = false
    rw [c1p97_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_97) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_97).overflow = false
    rw [c1p97_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_97) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_97).overflow = false
    rw [c1p97_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 98. -/
def start_1_98 : Level := canon clock1 98

checkpoints c1p98 := sched1 from start_1_98

theorem period_1_98 : Period clock1 98 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_98 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p98_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_98) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_98).overflow = false
    rw [c1p98_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_98) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_98).overflow = false
    rw [c1p98_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_98) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_98).overflow = false
    rw [c1p98_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_98) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_98).overflow = false
    rw [c1p98_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_98) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_98).overflow = false
    rw [c1p98_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_98) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_98).overflow = false
    rw [c1p98_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_98) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_98).overflow = false
    rw [c1p98_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_98) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_98).overflow = false
    rw [c1p98_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_98) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_98).overflow = false
    rw [c1p98_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_98) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_98).overflow = false
    rw [c1p98_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_98) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_98).overflow = false
    rw [c1p98_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_98) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_98).overflow = false
    rw [c1p98_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_98) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_98).overflow = false
    rw [c1p98_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 99. -/
def start_1_99 : Level := canon clock1 99

checkpoints c1p99 := sched1 from start_1_99

theorem period_1_99 : Period clock1 99 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_99 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p99_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_99) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_99).overflow = false
    rw [c1p99_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_99) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_99).overflow = false
    rw [c1p99_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_99) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_99).overflow = false
    rw [c1p99_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_99) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_99).overflow = false
    rw [c1p99_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_99) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_99).overflow = false
    rw [c1p99_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_99) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_99).overflow = false
    rw [c1p99_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_99) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_99).overflow = false
    rw [c1p99_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_99) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_99).overflow = false
    rw [c1p99_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_99) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_99).overflow = false
    rw [c1p99_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_99) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_99).overflow = false
    rw [c1p99_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_99) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_99).overflow = false
    rw [c1p99_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_99) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_99).overflow = false
    rw [c1p99_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_99) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_99).overflow = false
    rw [c1p99_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 100. -/
def start_1_100 : Level := canon clock1 100

checkpoints c1p100 := sched1 from start_1_100

theorem period_1_100 : Period clock1 100 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_100 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p100_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_100) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_100).overflow = false
    rw [c1p100_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_100) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_100).overflow = false
    rw [c1p100_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_100) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_100).overflow = false
    rw [c1p100_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_100) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_100).overflow = false
    rw [c1p100_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_100) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_100).overflow = false
    rw [c1p100_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_100) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_100).overflow = false
    rw [c1p100_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_100) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_100).overflow = false
    rw [c1p100_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_100) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_100).overflow = false
    rw [c1p100_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_100) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_100).overflow = false
    rw [c1p100_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_100) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_100).overflow = false
    rw [c1p100_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_100) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_100).overflow = false
    rw [c1p100_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_100) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_100).overflow = false
    rw [c1p100_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_100) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_100).overflow = false
    rw [c1p100_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 101. -/
def start_1_101 : Level := canon clock1 101

checkpoints c1p101 := sched1 from start_1_101

theorem period_1_101 : Period clock1 101 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_101 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p101_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_101) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_101).overflow = false
    rw [c1p101_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_101) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_101).overflow = false
    rw [c1p101_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_101) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_101).overflow = false
    rw [c1p101_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_101) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_101).overflow = false
    rw [c1p101_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_101) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_101).overflow = false
    rw [c1p101_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_101) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_101).overflow = false
    rw [c1p101_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_101) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_101).overflow = false
    rw [c1p101_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_101) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_101).overflow = false
    rw [c1p101_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_101) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_101).overflow = false
    rw [c1p101_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_101) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_101).overflow = false
    rw [c1p101_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_101) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_101).overflow = false
    rw [c1p101_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_101) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_101).overflow = false
    rw [c1p101_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_101) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_101).overflow = false
    rw [c1p101_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 102. -/
def start_1_102 : Level := canon clock1 102

checkpoints c1p102 := sched1 from start_1_102

theorem period_1_102 : Period clock1 102 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_102 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p102_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_102) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_102).overflow = false
    rw [c1p102_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_102) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_102).overflow = false
    rw [c1p102_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_102) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_102).overflow = false
    rw [c1p102_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_102) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_102).overflow = false
    rw [c1p102_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_102) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_102).overflow = false
    rw [c1p102_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_102) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_102).overflow = false
    rw [c1p102_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_102) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_102).overflow = false
    rw [c1p102_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_102) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_102).overflow = false
    rw [c1p102_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_102) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_102).overflow = false
    rw [c1p102_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_102) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_102).overflow = false
    rw [c1p102_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_102) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_102).overflow = false
    rw [c1p102_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_102) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_102).overflow = false
    rw [c1p102_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_102) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_102).overflow = false
    rw [c1p102_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 103. -/
def start_1_103 : Level := canon clock1 103

checkpoints c1p103 := sched1 from start_1_103

theorem period_1_103 : Period clock1 103 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_103 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p103_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_103) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_103).overflow = false
    rw [c1p103_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_103) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_103).overflow = false
    rw [c1p103_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_103) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_103).overflow = false
    rw [c1p103_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_103) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_103).overflow = false
    rw [c1p103_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_103) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_103).overflow = false
    rw [c1p103_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_103) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_103).overflow = false
    rw [c1p103_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_103) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_103).overflow = false
    rw [c1p103_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_103) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_103).overflow = false
    rw [c1p103_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_103) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_103).overflow = false
    rw [c1p103_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_103) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_103).overflow = false
    rw [c1p103_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_103) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_103).overflow = false
    rw [c1p103_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_103) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_103).overflow = false
    rw [c1p103_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_103) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_103).overflow = false
    rw [c1p103_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 104. -/
def start_1_104 : Level := canon clock1 104

checkpoints c1p104 := sched1 from start_1_104

theorem period_1_104 : Period clock1 104 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_104 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p104_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_104) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_104).overflow = false
    rw [c1p104_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_104) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_104).overflow = false
    rw [c1p104_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_104) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_104).overflow = false
    rw [c1p104_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_104) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_104).overflow = false
    rw [c1p104_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_104) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_104).overflow = false
    rw [c1p104_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_104) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_104).overflow = false
    rw [c1p104_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_104) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_104).overflow = false
    rw [c1p104_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_104) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_104).overflow = false
    rw [c1p104_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_104) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_104).overflow = false
    rw [c1p104_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_104) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_104).overflow = false
    rw [c1p104_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_104) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_104).overflow = false
    rw [c1p104_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_104) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_104).overflow = false
    rw [c1p104_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_104) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_104).overflow = false
    rw [c1p104_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 105. -/
def start_1_105 : Level := canon clock1 105

checkpoints c1p105 := sched1 from start_1_105

theorem period_1_105 : Period clock1 105 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_105 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p105_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_105) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_105).overflow = false
    rw [c1p105_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_105) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_105).overflow = false
    rw [c1p105_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_105) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_105).overflow = false
    rw [c1p105_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_105) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_105).overflow = false
    rw [c1p105_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_105) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_105).overflow = false
    rw [c1p105_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_105) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_105).overflow = false
    rw [c1p105_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_105) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_105).overflow = false
    rw [c1p105_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_105) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_105).overflow = false
    rw [c1p105_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_105) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_105).overflow = false
    rw [c1p105_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_105) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_105).overflow = false
    rw [c1p105_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_105) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_105).overflow = false
    rw [c1p105_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_105) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_105).overflow = false
    rw [c1p105_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_105) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_105).overflow = false
    rw [c1p105_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 106. -/
def start_1_106 : Level := canon clock1 106

checkpoints c1p106 := sched1 from start_1_106

theorem period_1_106 : Period clock1 106 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_106 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p106_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_106) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_106).overflow = false
    rw [c1p106_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_106) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_106).overflow = false
    rw [c1p106_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_106) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_106).overflow = false
    rw [c1p106_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_106) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_106).overflow = false
    rw [c1p106_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_106) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_106).overflow = false
    rw [c1p106_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_106) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_106).overflow = false
    rw [c1p106_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_106) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_106).overflow = false
    rw [c1p106_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_106) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_106).overflow = false
    rw [c1p106_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_106) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_106).overflow = false
    rw [c1p106_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_106) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_106).overflow = false
    rw [c1p106_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_106) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_106).overflow = false
    rw [c1p106_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_106) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_106).overflow = false
    rw [c1p106_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_106) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_106).overflow = false
    rw [c1p106_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 107. -/
def start_1_107 : Level := canon clock1 107

checkpoints c1p107 := sched1 from start_1_107

theorem period_1_107 : Period clock1 107 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_107 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p107_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_107) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_107).overflow = false
    rw [c1p107_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_107) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_107).overflow = false
    rw [c1p107_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_107) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_107).overflow = false
    rw [c1p107_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_107) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_107).overflow = false
    rw [c1p107_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_107) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_107).overflow = false
    rw [c1p107_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_107) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_107).overflow = false
    rw [c1p107_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_107) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_107).overflow = false
    rw [c1p107_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_107) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_107).overflow = false
    rw [c1p107_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_107) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_107).overflow = false
    rw [c1p107_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_107) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_107).overflow = false
    rw [c1p107_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_107) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_107).overflow = false
    rw [c1p107_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_107) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_107).overflow = false
    rw [c1p107_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_107) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_107).overflow = false
    rw [c1p107_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 108. -/
def start_1_108 : Level := canon clock1 108

checkpoints c1p108 := sched1 from start_1_108

theorem period_1_108 : Period clock1 108 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_108 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p108_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_108) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_108).overflow = false
    rw [c1p108_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_108) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_108).overflow = false
    rw [c1p108_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_108) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_108).overflow = false
    rw [c1p108_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_108) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_108).overflow = false
    rw [c1p108_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_108) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_108).overflow = false
    rw [c1p108_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_108) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_108).overflow = false
    rw [c1p108_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_108) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_108).overflow = false
    rw [c1p108_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_108) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_108).overflow = false
    rw [c1p108_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_108) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_108).overflow = false
    rw [c1p108_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_108) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_108).overflow = false
    rw [c1p108_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_108) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_108).overflow = false
    rw [c1p108_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_108) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_108).overflow = false
    rw [c1p108_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_108) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_108).overflow = false
    rw [c1p108_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 109. -/
def start_1_109 : Level := canon clock1 109

checkpoints c1p109 := sched1 from start_1_109

theorem period_1_109 : Period clock1 109 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_109 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p109_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_109) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_109).overflow = false
    rw [c1p109_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_109) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_109).overflow = false
    rw [c1p109_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_109) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_109).overflow = false
    rw [c1p109_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_109) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_109).overflow = false
    rw [c1p109_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_109) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_109).overflow = false
    rw [c1p109_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_109) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_109).overflow = false
    rw [c1p109_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_109) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_109).overflow = false
    rw [c1p109_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_109) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_109).overflow = false
    rw [c1p109_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_109) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_109).overflow = false
    rw [c1p109_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_109) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_109).overflow = false
    rw [c1p109_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_109) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_109).overflow = false
    rw [c1p109_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_109) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_109).overflow = false
    rw [c1p109_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_109) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_109).overflow = false
    rw [c1p109_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 110. -/
def start_1_110 : Level := canon clock1 110

checkpoints c1p110 := sched1 from start_1_110

theorem period_1_110 : Period clock1 110 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_110 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p110_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_110) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_110).overflow = false
    rw [c1p110_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_110) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_110).overflow = false
    rw [c1p110_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_110) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_110).overflow = false
    rw [c1p110_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_110) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_110).overflow = false
    rw [c1p110_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_110) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_110).overflow = false
    rw [c1p110_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_110) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_110).overflow = false
    rw [c1p110_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_110) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_110).overflow = false
    rw [c1p110_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_110) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_110).overflow = false
    rw [c1p110_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_110) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_110).overflow = false
    rw [c1p110_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_110) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_110).overflow = false
    rw [c1p110_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_110) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_110).overflow = false
    rw [c1p110_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_110) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_110).overflow = false
    rw [c1p110_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_110) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_110).overflow = false
    rw [c1p110_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 111. -/
def start_1_111 : Level := canon clock1 111

checkpoints c1p111 := sched1 from start_1_111

theorem period_1_111 : Period clock1 111 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_111 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p111_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_111) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_111).overflow = false
    rw [c1p111_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_111) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_111).overflow = false
    rw [c1p111_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_111) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_111).overflow = false
    rw [c1p111_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_111) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_111).overflow = false
    rw [c1p111_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_111) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_111).overflow = false
    rw [c1p111_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_111) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_111).overflow = false
    rw [c1p111_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_111) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_111).overflow = false
    rw [c1p111_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_111) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_111).overflow = false
    rw [c1p111_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_111) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_111).overflow = false
    rw [c1p111_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_111) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_111).overflow = false
    rw [c1p111_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_111) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_111).overflow = false
    rw [c1p111_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_111) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_111).overflow = false
    rw [c1p111_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_111) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_111).overflow = false
    rw [c1p111_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 112. -/
def start_1_112 : Level := canon clock1 112

checkpoints c1p112 := sched1 from start_1_112

theorem period_1_112 : Period clock1 112 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_112 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p112_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_112) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_112).overflow = false
    rw [c1p112_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_112) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_112).overflow = false
    rw [c1p112_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_112) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_112).overflow = false
    rw [c1p112_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_112) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_112).overflow = false
    rw [c1p112_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_112) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_112).overflow = false
    rw [c1p112_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_112) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_112).overflow = false
    rw [c1p112_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_112) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_112).overflow = false
    rw [c1p112_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_112) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_112).overflow = false
    rw [c1p112_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_112) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_112).overflow = false
    rw [c1p112_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_112) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_112).overflow = false
    rw [c1p112_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_112) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_112).overflow = false
    rw [c1p112_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_112) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_112).overflow = false
    rw [c1p112_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_112) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_112).overflow = false
    rw [c1p112_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 113. -/
def start_1_113 : Level := canon clock1 113

checkpoints c1p113 := sched1 from start_1_113

theorem period_1_113 : Period clock1 113 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_113 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p113_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_113) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_113).overflow = false
    rw [c1p113_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_113) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_113).overflow = false
    rw [c1p113_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_113) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_113).overflow = false
    rw [c1p113_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_113) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_113).overflow = false
    rw [c1p113_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_113) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_113).overflow = false
    rw [c1p113_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_113) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_113).overflow = false
    rw [c1p113_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_113) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_113).overflow = false
    rw [c1p113_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_113) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_113).overflow = false
    rw [c1p113_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_113) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_113).overflow = false
    rw [c1p113_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_113) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_113).overflow = false
    rw [c1p113_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_113) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_113).overflow = false
    rw [c1p113_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_113) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_113).overflow = false
    rw [c1p113_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_113) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_113).overflow = false
    rw [c1p113_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 114. -/
def start_1_114 : Level := canon clock1 114

checkpoints c1p114 := sched1 from start_1_114

theorem period_1_114 : Period clock1 114 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_114 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p114_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_114) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_114).overflow = false
    rw [c1p114_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_114) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_114).overflow = false
    rw [c1p114_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_114) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_114).overflow = false
    rw [c1p114_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_114) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_114).overflow = false
    rw [c1p114_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_114) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_114).overflow = false
    rw [c1p114_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_114) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_114).overflow = false
    rw [c1p114_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_114) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_114).overflow = false
    rw [c1p114_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_114) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_114).overflow = false
    rw [c1p114_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_114) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_114).overflow = false
    rw [c1p114_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_114) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_114).overflow = false
    rw [c1p114_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_114) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_114).overflow = false
    rw [c1p114_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_114) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_114).overflow = false
    rw [c1p114_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_114) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_114).overflow = false
    rw [c1p114_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 115. -/
def start_1_115 : Level := canon clock1 115

checkpoints c1p115 := sched1 from start_1_115

theorem period_1_115 : Period clock1 115 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_115 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p115_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_115) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_115).overflow = false
    rw [c1p115_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_115) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_115).overflow = false
    rw [c1p115_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_115) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_115).overflow = false
    rw [c1p115_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_115) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_115).overflow = false
    rw [c1p115_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_115) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_115).overflow = false
    rw [c1p115_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_115) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_115).overflow = false
    rw [c1p115_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_115) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_115).overflow = false
    rw [c1p115_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_115) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_115).overflow = false
    rw [c1p115_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_115) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_115).overflow = false
    rw [c1p115_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_115) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_115).overflow = false
    rw [c1p115_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_115) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_115).overflow = false
    rw [c1p115_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_115) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_115).overflow = false
    rw [c1p115_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_115) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_115).overflow = false
    rw [c1p115_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 116. -/
def start_1_116 : Level := canon clock1 116

checkpoints c1p116 := sched1 from start_1_116

theorem period_1_116 : Period clock1 116 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_116 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p116_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_116) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_116).overflow = false
    rw [c1p116_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_116) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_116).overflow = false
    rw [c1p116_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_116) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_116).overflow = false
    rw [c1p116_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_116) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_116).overflow = false
    rw [c1p116_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_116) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_116).overflow = false
    rw [c1p116_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_116) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_116).overflow = false
    rw [c1p116_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_116) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_116).overflow = false
    rw [c1p116_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_116) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_116).overflow = false
    rw [c1p116_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_116) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_116).overflow = false
    rw [c1p116_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_116) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_116).overflow = false
    rw [c1p116_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_116) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_116).overflow = false
    rw [c1p116_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_116) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_116).overflow = false
    rw [c1p116_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_116) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_116).overflow = false
    rw [c1p116_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 117. -/
def start_1_117 : Level := canon clock1 117

checkpoints c1p117 := sched1 from start_1_117

theorem period_1_117 : Period clock1 117 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_117 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p117_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_117) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_117).overflow = false
    rw [c1p117_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_117) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_117).overflow = false
    rw [c1p117_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_117) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_117).overflow = false
    rw [c1p117_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_117) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_117).overflow = false
    rw [c1p117_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_117) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_117).overflow = false
    rw [c1p117_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_117) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_117).overflow = false
    rw [c1p117_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_117) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_117).overflow = false
    rw [c1p117_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_117) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_117).overflow = false
    rw [c1p117_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_117) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_117).overflow = false
    rw [c1p117_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_117) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_117).overflow = false
    rw [c1p117_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_117) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_117).overflow = false
    rw [c1p117_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_117) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_117).overflow = false
    rw [c1p117_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_117) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_117).overflow = false
    rw [c1p117_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 118. -/
def start_1_118 : Level := canon clock1 118

checkpoints c1p118 := sched1 from start_1_118

theorem period_1_118 : Period clock1 118 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_118 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p118_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_118) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_118).overflow = false
    rw [c1p118_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_118) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_118).overflow = false
    rw [c1p118_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_118) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_118).overflow = false
    rw [c1p118_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_118) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_118).overflow = false
    rw [c1p118_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_118) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_118).overflow = false
    rw [c1p118_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_118) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_118).overflow = false
    rw [c1p118_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_118) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_118).overflow = false
    rw [c1p118_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_118) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_118).overflow = false
    rw [c1p118_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_118) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_118).overflow = false
    rw [c1p118_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_118) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_118).overflow = false
    rw [c1p118_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_118) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_118).overflow = false
    rw [c1p118_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_118) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_118).overflow = false
    rw [c1p118_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_118) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_118).overflow = false
    rw [c1p118_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 119. -/
def start_1_119 : Level := canon clock1 119

checkpoints c1p119 := sched1 from start_1_119

theorem period_1_119 : Period clock1 119 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_119 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p119_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_119) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_119).overflow = false
    rw [c1p119_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_119) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_119).overflow = false
    rw [c1p119_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_119) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_119).overflow = false
    rw [c1p119_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_119) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_119).overflow = false
    rw [c1p119_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_119) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_119).overflow = false
    rw [c1p119_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_119) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_119).overflow = false
    rw [c1p119_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_119) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_119).overflow = false
    rw [c1p119_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_119) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_119).overflow = false
    rw [c1p119_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_119) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_119).overflow = false
    rw [c1p119_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_119) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_119).overflow = false
    rw [c1p119_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_119) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_119).overflow = false
    rw [c1p119_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_119) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_119).overflow = false
    rw [c1p119_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_119) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_119).overflow = false
    rw [c1p119_run_13]
    circuit_decide

theorem periods_1_90 (j : ℕ) (h1 : 90 ≤ j) (h2 : j < 120) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_90, period_1_91, period_1_92, period_1_93, period_1_94, period_1_95, period_1_96,
    period_1_97, period_1_98, period_1_99, period_1_100, period_1_101, period_1_102, period_1_103,
    period_1_104, period_1_105, period_1_106, period_1_107, period_1_108, period_1_109,
    period_1_110, period_1_111, period_1_112, period_1_113, period_1_114, period_1_115,
    period_1_116, period_1_117, period_1_118, period_1_119]

assert_standard_axioms periods_1_90

end Redstone.Exhaustive.HopperClock
