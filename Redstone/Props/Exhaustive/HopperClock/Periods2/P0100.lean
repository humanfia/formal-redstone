import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `100 ≤ j < 120` (`periods_2_100`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 100. -/
def start_2_100 : Level := canon clock2 100

checkpoints c2p100 := sched2 from start_2_100

theorem period_2_100 : Period clock2 100 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_100 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p100_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_100) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_100).overflow = false
    rw [c2p100_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_100) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_100).overflow = false
    rw [c2p100_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_100) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_100).overflow = false
    rw [c2p100_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_100) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_100).overflow = false
    rw [c2p100_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_100) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_100).overflow = false
    rw [c2p100_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_100) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_100).overflow = false
    rw [c2p100_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_100) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_100).overflow = false
    rw [c2p100_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_100) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_100).overflow = false
    rw [c2p100_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_100) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_100).overflow = false
    rw [c2p100_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_100) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_100).overflow = false
    rw [c2p100_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_100) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_100).overflow = false
    rw [c2p100_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_100) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_100).overflow = false
    rw [c2p100_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_100) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_100).overflow = false
    rw [c2p100_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_100) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_100).overflow = false
    rw [c2p100_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_100) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_100).overflow = false
    rw [c2p100_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_100) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_100).overflow = false
    rw [c2p100_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_100) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_100).overflow = false
    rw [c2p100_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_100) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_100).overflow = false
    rw [c2p100_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_100) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_100).overflow = false
    rw [c2p100_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 101. -/
def start_2_101 : Level := canon clock2 101

checkpoints c2p101 := sched2 from start_2_101

theorem period_2_101 : Period clock2 101 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_101 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p101_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_101) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_101).overflow = false
    rw [c2p101_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_101) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_101).overflow = false
    rw [c2p101_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_101) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_101).overflow = false
    rw [c2p101_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_101) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_101).overflow = false
    rw [c2p101_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_101) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_101).overflow = false
    rw [c2p101_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_101) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_101).overflow = false
    rw [c2p101_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_101) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_101).overflow = false
    rw [c2p101_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_101) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_101).overflow = false
    rw [c2p101_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_101) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_101).overflow = false
    rw [c2p101_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_101) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_101).overflow = false
    rw [c2p101_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_101) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_101).overflow = false
    rw [c2p101_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_101) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_101).overflow = false
    rw [c2p101_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_101) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_101).overflow = false
    rw [c2p101_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_101) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_101).overflow = false
    rw [c2p101_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_101) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_101).overflow = false
    rw [c2p101_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_101) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_101).overflow = false
    rw [c2p101_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_101) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_101).overflow = false
    rw [c2p101_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_101) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_101).overflow = false
    rw [c2p101_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_101) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_101).overflow = false
    rw [c2p101_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 102. -/
def start_2_102 : Level := canon clock2 102

checkpoints c2p102 := sched2 from start_2_102

theorem period_2_102 : Period clock2 102 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_102 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p102_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_102) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_102).overflow = false
    rw [c2p102_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_102) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_102).overflow = false
    rw [c2p102_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_102) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_102).overflow = false
    rw [c2p102_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_102) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_102).overflow = false
    rw [c2p102_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_102) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_102).overflow = false
    rw [c2p102_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_102) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_102).overflow = false
    rw [c2p102_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_102) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_102).overflow = false
    rw [c2p102_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_102) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_102).overflow = false
    rw [c2p102_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_102) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_102).overflow = false
    rw [c2p102_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_102) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_102).overflow = false
    rw [c2p102_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_102) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_102).overflow = false
    rw [c2p102_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_102) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_102).overflow = false
    rw [c2p102_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_102) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_102).overflow = false
    rw [c2p102_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_102) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_102).overflow = false
    rw [c2p102_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_102) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_102).overflow = false
    rw [c2p102_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_102) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_102).overflow = false
    rw [c2p102_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_102) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_102).overflow = false
    rw [c2p102_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_102) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_102).overflow = false
    rw [c2p102_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_102) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_102).overflow = false
    rw [c2p102_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 103. -/
def start_2_103 : Level := canon clock2 103

checkpoints c2p103 := sched2 from start_2_103

theorem period_2_103 : Period clock2 103 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_103 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p103_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_103) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_103).overflow = false
    rw [c2p103_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_103) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_103).overflow = false
    rw [c2p103_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_103) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_103).overflow = false
    rw [c2p103_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_103) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_103).overflow = false
    rw [c2p103_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_103) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_103).overflow = false
    rw [c2p103_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_103) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_103).overflow = false
    rw [c2p103_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_103) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_103).overflow = false
    rw [c2p103_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_103) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_103).overflow = false
    rw [c2p103_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_103) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_103).overflow = false
    rw [c2p103_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_103) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_103).overflow = false
    rw [c2p103_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_103) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_103).overflow = false
    rw [c2p103_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_103) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_103).overflow = false
    rw [c2p103_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_103) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_103).overflow = false
    rw [c2p103_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_103) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_103).overflow = false
    rw [c2p103_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_103) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_103).overflow = false
    rw [c2p103_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_103) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_103).overflow = false
    rw [c2p103_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_103) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_103).overflow = false
    rw [c2p103_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_103) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_103).overflow = false
    rw [c2p103_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_103) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_103).overflow = false
    rw [c2p103_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 104. -/
def start_2_104 : Level := canon clock2 104

checkpoints c2p104 := sched2 from start_2_104

theorem period_2_104 : Period clock2 104 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_104 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p104_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_104) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_104).overflow = false
    rw [c2p104_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_104) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_104).overflow = false
    rw [c2p104_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_104) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_104).overflow = false
    rw [c2p104_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_104) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_104).overflow = false
    rw [c2p104_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_104) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_104).overflow = false
    rw [c2p104_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_104) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_104).overflow = false
    rw [c2p104_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_104) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_104).overflow = false
    rw [c2p104_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_104) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_104).overflow = false
    rw [c2p104_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_104) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_104).overflow = false
    rw [c2p104_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_104) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_104).overflow = false
    rw [c2p104_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_104) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_104).overflow = false
    rw [c2p104_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_104) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_104).overflow = false
    rw [c2p104_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_104) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_104).overflow = false
    rw [c2p104_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_104) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_104).overflow = false
    rw [c2p104_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_104) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_104).overflow = false
    rw [c2p104_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_104) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_104).overflow = false
    rw [c2p104_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_104) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_104).overflow = false
    rw [c2p104_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_104) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_104).overflow = false
    rw [c2p104_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_104) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_104).overflow = false
    rw [c2p104_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 105. -/
def start_2_105 : Level := canon clock2 105

checkpoints c2p105 := sched2 from start_2_105

theorem period_2_105 : Period clock2 105 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_105 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p105_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_105) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_105).overflow = false
    rw [c2p105_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_105) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_105).overflow = false
    rw [c2p105_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_105) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_105).overflow = false
    rw [c2p105_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_105) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_105).overflow = false
    rw [c2p105_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_105) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_105).overflow = false
    rw [c2p105_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_105) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_105).overflow = false
    rw [c2p105_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_105) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_105).overflow = false
    rw [c2p105_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_105) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_105).overflow = false
    rw [c2p105_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_105) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_105).overflow = false
    rw [c2p105_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_105) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_105).overflow = false
    rw [c2p105_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_105) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_105).overflow = false
    rw [c2p105_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_105) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_105).overflow = false
    rw [c2p105_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_105) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_105).overflow = false
    rw [c2p105_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_105) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_105).overflow = false
    rw [c2p105_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_105) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_105).overflow = false
    rw [c2p105_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_105) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_105).overflow = false
    rw [c2p105_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_105) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_105).overflow = false
    rw [c2p105_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_105) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_105).overflow = false
    rw [c2p105_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_105) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_105).overflow = false
    rw [c2p105_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 106. -/
def start_2_106 : Level := canon clock2 106

checkpoints c2p106 := sched2 from start_2_106

theorem period_2_106 : Period clock2 106 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_106 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p106_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_106) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_106).overflow = false
    rw [c2p106_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_106) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_106).overflow = false
    rw [c2p106_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_106) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_106).overflow = false
    rw [c2p106_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_106) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_106).overflow = false
    rw [c2p106_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_106) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_106).overflow = false
    rw [c2p106_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_106) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_106).overflow = false
    rw [c2p106_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_106) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_106).overflow = false
    rw [c2p106_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_106) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_106).overflow = false
    rw [c2p106_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_106) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_106).overflow = false
    rw [c2p106_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_106) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_106).overflow = false
    rw [c2p106_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_106) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_106).overflow = false
    rw [c2p106_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_106) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_106).overflow = false
    rw [c2p106_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_106) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_106).overflow = false
    rw [c2p106_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_106) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_106).overflow = false
    rw [c2p106_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_106) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_106).overflow = false
    rw [c2p106_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_106) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_106).overflow = false
    rw [c2p106_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_106) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_106).overflow = false
    rw [c2p106_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_106) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_106).overflow = false
    rw [c2p106_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_106) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_106).overflow = false
    rw [c2p106_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 107. -/
def start_2_107 : Level := canon clock2 107

checkpoints c2p107 := sched2 from start_2_107

theorem period_2_107 : Period clock2 107 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_107 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p107_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_107) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_107).overflow = false
    rw [c2p107_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_107) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_107).overflow = false
    rw [c2p107_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_107) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_107).overflow = false
    rw [c2p107_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_107) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_107).overflow = false
    rw [c2p107_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_107) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_107).overflow = false
    rw [c2p107_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_107) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_107).overflow = false
    rw [c2p107_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_107) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_107).overflow = false
    rw [c2p107_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_107) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_107).overflow = false
    rw [c2p107_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_107) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_107).overflow = false
    rw [c2p107_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_107) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_107).overflow = false
    rw [c2p107_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_107) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_107).overflow = false
    rw [c2p107_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_107) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_107).overflow = false
    rw [c2p107_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_107) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_107).overflow = false
    rw [c2p107_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_107) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_107).overflow = false
    rw [c2p107_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_107) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_107).overflow = false
    rw [c2p107_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_107) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_107).overflow = false
    rw [c2p107_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_107) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_107).overflow = false
    rw [c2p107_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_107) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_107).overflow = false
    rw [c2p107_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_107) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_107).overflow = false
    rw [c2p107_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 108. -/
def start_2_108 : Level := canon clock2 108

checkpoints c2p108 := sched2 from start_2_108

theorem period_2_108 : Period clock2 108 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_108 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p108_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_108) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_108).overflow = false
    rw [c2p108_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_108) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_108).overflow = false
    rw [c2p108_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_108) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_108).overflow = false
    rw [c2p108_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_108) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_108).overflow = false
    rw [c2p108_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_108) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_108).overflow = false
    rw [c2p108_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_108) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_108).overflow = false
    rw [c2p108_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_108) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_108).overflow = false
    rw [c2p108_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_108) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_108).overflow = false
    rw [c2p108_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_108) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_108).overflow = false
    rw [c2p108_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_108) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_108).overflow = false
    rw [c2p108_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_108) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_108).overflow = false
    rw [c2p108_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_108) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_108).overflow = false
    rw [c2p108_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_108) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_108).overflow = false
    rw [c2p108_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_108) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_108).overflow = false
    rw [c2p108_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_108) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_108).overflow = false
    rw [c2p108_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_108) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_108).overflow = false
    rw [c2p108_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_108) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_108).overflow = false
    rw [c2p108_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_108) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_108).overflow = false
    rw [c2p108_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_108) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_108).overflow = false
    rw [c2p108_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 109. -/
def start_2_109 : Level := canon clock2 109

checkpoints c2p109 := sched2 from start_2_109

theorem period_2_109 : Period clock2 109 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_109 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p109_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_109) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_109).overflow = false
    rw [c2p109_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_109) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_109).overflow = false
    rw [c2p109_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_109) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_109).overflow = false
    rw [c2p109_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_109) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_109).overflow = false
    rw [c2p109_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_109) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_109).overflow = false
    rw [c2p109_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_109) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_109).overflow = false
    rw [c2p109_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_109) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_109).overflow = false
    rw [c2p109_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_109) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_109).overflow = false
    rw [c2p109_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_109) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_109).overflow = false
    rw [c2p109_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_109) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_109).overflow = false
    rw [c2p109_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_109) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_109).overflow = false
    rw [c2p109_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_109) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_109).overflow = false
    rw [c2p109_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_109) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_109).overflow = false
    rw [c2p109_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_109) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_109).overflow = false
    rw [c2p109_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_109) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_109).overflow = false
    rw [c2p109_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_109) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_109).overflow = false
    rw [c2p109_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_109) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_109).overflow = false
    rw [c2p109_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_109) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_109).overflow = false
    rw [c2p109_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_109) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_109).overflow = false
    rw [c2p109_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 110. -/
def start_2_110 : Level := canon clock2 110

checkpoints c2p110 := sched2 from start_2_110

theorem period_2_110 : Period clock2 110 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_110 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p110_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_110) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_110).overflow = false
    rw [c2p110_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_110) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_110).overflow = false
    rw [c2p110_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_110) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_110).overflow = false
    rw [c2p110_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_110) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_110).overflow = false
    rw [c2p110_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_110) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_110).overflow = false
    rw [c2p110_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_110) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_110).overflow = false
    rw [c2p110_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_110) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_110).overflow = false
    rw [c2p110_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_110) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_110).overflow = false
    rw [c2p110_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_110) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_110).overflow = false
    rw [c2p110_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_110) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_110).overflow = false
    rw [c2p110_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_110) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_110).overflow = false
    rw [c2p110_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_110) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_110).overflow = false
    rw [c2p110_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_110) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_110).overflow = false
    rw [c2p110_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_110) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_110).overflow = false
    rw [c2p110_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_110) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_110).overflow = false
    rw [c2p110_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_110) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_110).overflow = false
    rw [c2p110_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_110) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_110).overflow = false
    rw [c2p110_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_110) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_110).overflow = false
    rw [c2p110_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_110) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_110).overflow = false
    rw [c2p110_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 111. -/
def start_2_111 : Level := canon clock2 111

checkpoints c2p111 := sched2 from start_2_111

theorem period_2_111 : Period clock2 111 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_111 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p111_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_111) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_111).overflow = false
    rw [c2p111_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_111) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_111).overflow = false
    rw [c2p111_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_111) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_111).overflow = false
    rw [c2p111_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_111) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_111).overflow = false
    rw [c2p111_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_111) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_111).overflow = false
    rw [c2p111_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_111) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_111).overflow = false
    rw [c2p111_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_111) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_111).overflow = false
    rw [c2p111_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_111) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_111).overflow = false
    rw [c2p111_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_111) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_111).overflow = false
    rw [c2p111_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_111) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_111).overflow = false
    rw [c2p111_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_111) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_111).overflow = false
    rw [c2p111_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_111) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_111).overflow = false
    rw [c2p111_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_111) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_111).overflow = false
    rw [c2p111_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_111) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_111).overflow = false
    rw [c2p111_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_111) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_111).overflow = false
    rw [c2p111_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_111) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_111).overflow = false
    rw [c2p111_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_111) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_111).overflow = false
    rw [c2p111_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_111) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_111).overflow = false
    rw [c2p111_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_111) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_111).overflow = false
    rw [c2p111_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 112. -/
def start_2_112 : Level := canon clock2 112

checkpoints c2p112 := sched2 from start_2_112

theorem period_2_112 : Period clock2 112 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_112 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p112_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_112) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_112).overflow = false
    rw [c2p112_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_112) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_112).overflow = false
    rw [c2p112_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_112) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_112).overflow = false
    rw [c2p112_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_112) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_112).overflow = false
    rw [c2p112_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_112) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_112).overflow = false
    rw [c2p112_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_112) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_112).overflow = false
    rw [c2p112_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_112) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_112).overflow = false
    rw [c2p112_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_112) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_112).overflow = false
    rw [c2p112_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_112) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_112).overflow = false
    rw [c2p112_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_112) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_112).overflow = false
    rw [c2p112_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_112) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_112).overflow = false
    rw [c2p112_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_112) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_112).overflow = false
    rw [c2p112_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_112) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_112).overflow = false
    rw [c2p112_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_112) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_112).overflow = false
    rw [c2p112_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_112) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_112).overflow = false
    rw [c2p112_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_112) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_112).overflow = false
    rw [c2p112_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_112) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_112).overflow = false
    rw [c2p112_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_112) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_112).overflow = false
    rw [c2p112_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_112) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_112).overflow = false
    rw [c2p112_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 113. -/
def start_2_113 : Level := canon clock2 113

checkpoints c2p113 := sched2 from start_2_113

theorem period_2_113 : Period clock2 113 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_113 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p113_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_113) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_113).overflow = false
    rw [c2p113_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_113) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_113).overflow = false
    rw [c2p113_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_113) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_113).overflow = false
    rw [c2p113_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_113) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_113).overflow = false
    rw [c2p113_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_113) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_113).overflow = false
    rw [c2p113_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_113) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_113).overflow = false
    rw [c2p113_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_113) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_113).overflow = false
    rw [c2p113_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_113) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_113).overflow = false
    rw [c2p113_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_113) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_113).overflow = false
    rw [c2p113_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_113) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_113).overflow = false
    rw [c2p113_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_113) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_113).overflow = false
    rw [c2p113_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_113) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_113).overflow = false
    rw [c2p113_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_113) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_113).overflow = false
    rw [c2p113_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_113) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_113).overflow = false
    rw [c2p113_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_113) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_113).overflow = false
    rw [c2p113_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_113) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_113).overflow = false
    rw [c2p113_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_113) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_113).overflow = false
    rw [c2p113_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_113) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_113).overflow = false
    rw [c2p113_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_113) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_113).overflow = false
    rw [c2p113_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 114. -/
def start_2_114 : Level := canon clock2 114

checkpoints c2p114 := sched2 from start_2_114

theorem period_2_114 : Period clock2 114 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_114 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p114_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_114) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_114).overflow = false
    rw [c2p114_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_114) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_114).overflow = false
    rw [c2p114_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_114) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_114).overflow = false
    rw [c2p114_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_114) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_114).overflow = false
    rw [c2p114_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_114) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_114).overflow = false
    rw [c2p114_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_114) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_114).overflow = false
    rw [c2p114_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_114) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_114).overflow = false
    rw [c2p114_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_114) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_114).overflow = false
    rw [c2p114_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_114) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_114).overflow = false
    rw [c2p114_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_114) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_114).overflow = false
    rw [c2p114_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_114) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_114).overflow = false
    rw [c2p114_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_114) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_114).overflow = false
    rw [c2p114_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_114) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_114).overflow = false
    rw [c2p114_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_114) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_114).overflow = false
    rw [c2p114_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_114) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_114).overflow = false
    rw [c2p114_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_114) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_114).overflow = false
    rw [c2p114_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_114) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_114).overflow = false
    rw [c2p114_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_114) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_114).overflow = false
    rw [c2p114_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_114) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_114).overflow = false
    rw [c2p114_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 115. -/
def start_2_115 : Level := canon clock2 115

checkpoints c2p115 := sched2 from start_2_115

theorem period_2_115 : Period clock2 115 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_115 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p115_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_115) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_115).overflow = false
    rw [c2p115_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_115) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_115).overflow = false
    rw [c2p115_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_115) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_115).overflow = false
    rw [c2p115_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_115) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_115).overflow = false
    rw [c2p115_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_115) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_115).overflow = false
    rw [c2p115_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_115) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_115).overflow = false
    rw [c2p115_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_115) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_115).overflow = false
    rw [c2p115_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_115) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_115).overflow = false
    rw [c2p115_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_115) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_115).overflow = false
    rw [c2p115_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_115) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_115).overflow = false
    rw [c2p115_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_115) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_115).overflow = false
    rw [c2p115_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_115) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_115).overflow = false
    rw [c2p115_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_115) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_115).overflow = false
    rw [c2p115_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_115) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_115).overflow = false
    rw [c2p115_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_115) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_115).overflow = false
    rw [c2p115_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_115) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_115).overflow = false
    rw [c2p115_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_115) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_115).overflow = false
    rw [c2p115_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_115) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_115).overflow = false
    rw [c2p115_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_115) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_115).overflow = false
    rw [c2p115_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 116. -/
def start_2_116 : Level := canon clock2 116

checkpoints c2p116 := sched2 from start_2_116

theorem period_2_116 : Period clock2 116 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_116 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p116_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_116) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_116).overflow = false
    rw [c2p116_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_116) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_116).overflow = false
    rw [c2p116_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_116) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_116).overflow = false
    rw [c2p116_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_116) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_116).overflow = false
    rw [c2p116_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_116) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_116).overflow = false
    rw [c2p116_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_116) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_116).overflow = false
    rw [c2p116_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_116) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_116).overflow = false
    rw [c2p116_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_116) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_116).overflow = false
    rw [c2p116_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_116) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_116).overflow = false
    rw [c2p116_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_116) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_116).overflow = false
    rw [c2p116_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_116) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_116).overflow = false
    rw [c2p116_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_116) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_116).overflow = false
    rw [c2p116_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_116) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_116).overflow = false
    rw [c2p116_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_116) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_116).overflow = false
    rw [c2p116_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_116) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_116).overflow = false
    rw [c2p116_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_116) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_116).overflow = false
    rw [c2p116_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_116) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_116).overflow = false
    rw [c2p116_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_116) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_116).overflow = false
    rw [c2p116_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_116) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_116).overflow = false
    rw [c2p116_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 117. -/
def start_2_117 : Level := canon clock2 117

checkpoints c2p117 := sched2 from start_2_117

theorem period_2_117 : Period clock2 117 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_117 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p117_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_117) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_117).overflow = false
    rw [c2p117_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_117) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_117).overflow = false
    rw [c2p117_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_117) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_117).overflow = false
    rw [c2p117_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_117) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_117).overflow = false
    rw [c2p117_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_117) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_117).overflow = false
    rw [c2p117_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_117) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_117).overflow = false
    rw [c2p117_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_117) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_117).overflow = false
    rw [c2p117_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_117) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_117).overflow = false
    rw [c2p117_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_117) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_117).overflow = false
    rw [c2p117_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_117) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_117).overflow = false
    rw [c2p117_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_117) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_117).overflow = false
    rw [c2p117_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_117) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_117).overflow = false
    rw [c2p117_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_117) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_117).overflow = false
    rw [c2p117_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_117) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_117).overflow = false
    rw [c2p117_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_117) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_117).overflow = false
    rw [c2p117_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_117) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_117).overflow = false
    rw [c2p117_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_117) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_117).overflow = false
    rw [c2p117_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_117) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_117).overflow = false
    rw [c2p117_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_117) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_117).overflow = false
    rw [c2p117_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 118. -/
def start_2_118 : Level := canon clock2 118

checkpoints c2p118 := sched2 from start_2_118

theorem period_2_118 : Period clock2 118 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_118 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p118_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_118) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_118).overflow = false
    rw [c2p118_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_118) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_118).overflow = false
    rw [c2p118_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_118) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_118).overflow = false
    rw [c2p118_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_118) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_118).overflow = false
    rw [c2p118_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_118) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_118).overflow = false
    rw [c2p118_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_118) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_118).overflow = false
    rw [c2p118_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_118) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_118).overflow = false
    rw [c2p118_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_118) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_118).overflow = false
    rw [c2p118_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_118) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_118).overflow = false
    rw [c2p118_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_118) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_118).overflow = false
    rw [c2p118_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_118) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_118).overflow = false
    rw [c2p118_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_118) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_118).overflow = false
    rw [c2p118_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_118) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_118).overflow = false
    rw [c2p118_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_118) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_118).overflow = false
    rw [c2p118_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_118) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_118).overflow = false
    rw [c2p118_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_118) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_118).overflow = false
    rw [c2p118_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_118) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_118).overflow = false
    rw [c2p118_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_118) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_118).overflow = false
    rw [c2p118_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_118) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_118).overflow = false
    rw [c2p118_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 119. -/
def start_2_119 : Level := canon clock2 119

checkpoints c2p119 := sched2 from start_2_119

theorem period_2_119 : Period clock2 119 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_119 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p119_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_119) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_119).overflow = false
    rw [c2p119_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_119) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_119).overflow = false
    rw [c2p119_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_119) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_119).overflow = false
    rw [c2p119_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_119) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_119).overflow = false
    rw [c2p119_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_119) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_119).overflow = false
    rw [c2p119_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_119) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_119).overflow = false
    rw [c2p119_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_119) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_119).overflow = false
    rw [c2p119_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_119) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_119).overflow = false
    rw [c2p119_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_119) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_119).overflow = false
    rw [c2p119_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_119) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_119).overflow = false
    rw [c2p119_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_119) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_119).overflow = false
    rw [c2p119_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_119) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_119).overflow = false
    rw [c2p119_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_119) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_119).overflow = false
    rw [c2p119_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_119) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_119).overflow = false
    rw [c2p119_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_119) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_119).overflow = false
    rw [c2p119_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_119) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_119).overflow = false
    rw [c2p119_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_119) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_119).overflow = false
    rw [c2p119_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_119) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_119).overflow = false
    rw [c2p119_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_119) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_119).overflow = false
    rw [c2p119_run_19]
    circuit_decide

theorem periods_2_100 (j : ℕ) (h1 : 100 ≤ j) (h2 : j < 120) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_100, period_2_101, period_2_102, period_2_103, period_2_104, period_2_105,
    period_2_106, period_2_107, period_2_108, period_2_109, period_2_110, period_2_111,
    period_2_112, period_2_113, period_2_114, period_2_115, period_2_116, period_2_117,
    period_2_118, period_2_119]

assert_standard_axioms periods_2_100

end Redstone.Exhaustive.HopperClock
