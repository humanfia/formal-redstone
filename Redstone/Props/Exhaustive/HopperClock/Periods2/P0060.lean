import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `60 ≤ j < 80` (`periods_2_60`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 60. -/
def start_2_60 : Level := canon clock2 60

checkpoints c2p60 := sched2 from start_2_60

theorem period_2_60 : Period clock2 60 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_60 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p60_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_60) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_60).overflow = false
    rw [c2p60_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_60) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_60).overflow = false
    rw [c2p60_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_60) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_60).overflow = false
    rw [c2p60_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_60) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_60).overflow = false
    rw [c2p60_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_60) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_60).overflow = false
    rw [c2p60_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_60) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_60).overflow = false
    rw [c2p60_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_60) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_60).overflow = false
    rw [c2p60_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_60) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_60).overflow = false
    rw [c2p60_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_60) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_60).overflow = false
    rw [c2p60_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_60) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_60).overflow = false
    rw [c2p60_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_60) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_60).overflow = false
    rw [c2p60_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_60) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_60).overflow = false
    rw [c2p60_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_60) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_60).overflow = false
    rw [c2p60_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_60) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_60).overflow = false
    rw [c2p60_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_60) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_60).overflow = false
    rw [c2p60_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_60) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_60).overflow = false
    rw [c2p60_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_60) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_60).overflow = false
    rw [c2p60_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_60) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_60).overflow = false
    rw [c2p60_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_60) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_60).overflow = false
    rw [c2p60_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 61. -/
def start_2_61 : Level := canon clock2 61

checkpoints c2p61 := sched2 from start_2_61

theorem period_2_61 : Period clock2 61 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_61 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p61_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_61) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_61).overflow = false
    rw [c2p61_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_61) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_61).overflow = false
    rw [c2p61_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_61) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_61).overflow = false
    rw [c2p61_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_61) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_61).overflow = false
    rw [c2p61_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_61) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_61).overflow = false
    rw [c2p61_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_61) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_61).overflow = false
    rw [c2p61_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_61) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_61).overflow = false
    rw [c2p61_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_61) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_61).overflow = false
    rw [c2p61_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_61) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_61).overflow = false
    rw [c2p61_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_61) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_61).overflow = false
    rw [c2p61_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_61) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_61).overflow = false
    rw [c2p61_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_61) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_61).overflow = false
    rw [c2p61_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_61) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_61).overflow = false
    rw [c2p61_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_61) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_61).overflow = false
    rw [c2p61_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_61) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_61).overflow = false
    rw [c2p61_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_61) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_61).overflow = false
    rw [c2p61_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_61) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_61).overflow = false
    rw [c2p61_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_61) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_61).overflow = false
    rw [c2p61_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_61) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_61).overflow = false
    rw [c2p61_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 62. -/
def start_2_62 : Level := canon clock2 62

checkpoints c2p62 := sched2 from start_2_62

theorem period_2_62 : Period clock2 62 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_62 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p62_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_62) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_62).overflow = false
    rw [c2p62_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_62) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_62).overflow = false
    rw [c2p62_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_62) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_62).overflow = false
    rw [c2p62_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_62) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_62).overflow = false
    rw [c2p62_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_62) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_62).overflow = false
    rw [c2p62_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_62) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_62).overflow = false
    rw [c2p62_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_62) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_62).overflow = false
    rw [c2p62_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_62) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_62).overflow = false
    rw [c2p62_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_62) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_62).overflow = false
    rw [c2p62_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_62) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_62).overflow = false
    rw [c2p62_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_62) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_62).overflow = false
    rw [c2p62_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_62) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_62).overflow = false
    rw [c2p62_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_62) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_62).overflow = false
    rw [c2p62_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_62) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_62).overflow = false
    rw [c2p62_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_62) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_62).overflow = false
    rw [c2p62_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_62) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_62).overflow = false
    rw [c2p62_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_62) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_62).overflow = false
    rw [c2p62_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_62) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_62).overflow = false
    rw [c2p62_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_62) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_62).overflow = false
    rw [c2p62_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 63. -/
def start_2_63 : Level := canon clock2 63

checkpoints c2p63 := sched2 from start_2_63

theorem period_2_63 : Period clock2 63 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_63 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p63_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_63) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_63).overflow = false
    rw [c2p63_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_63) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_63).overflow = false
    rw [c2p63_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_63) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_63).overflow = false
    rw [c2p63_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_63) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_63).overflow = false
    rw [c2p63_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_63) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_63).overflow = false
    rw [c2p63_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_63) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_63).overflow = false
    rw [c2p63_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_63) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_63).overflow = false
    rw [c2p63_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_63) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_63).overflow = false
    rw [c2p63_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_63) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_63).overflow = false
    rw [c2p63_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_63) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_63).overflow = false
    rw [c2p63_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_63) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_63).overflow = false
    rw [c2p63_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_63) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_63).overflow = false
    rw [c2p63_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_63) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_63).overflow = false
    rw [c2p63_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_63) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_63).overflow = false
    rw [c2p63_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_63) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_63).overflow = false
    rw [c2p63_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_63) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_63).overflow = false
    rw [c2p63_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_63) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_63).overflow = false
    rw [c2p63_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_63) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_63).overflow = false
    rw [c2p63_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_63) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_63).overflow = false
    rw [c2p63_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 64. -/
def start_2_64 : Level := canon clock2 64

checkpoints c2p64 := sched2 from start_2_64

theorem period_2_64 : Period clock2 64 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_64 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p64_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_64) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_64).overflow = false
    rw [c2p64_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_64) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_64).overflow = false
    rw [c2p64_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_64) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_64).overflow = false
    rw [c2p64_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_64) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_64).overflow = false
    rw [c2p64_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_64) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_64).overflow = false
    rw [c2p64_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_64) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_64).overflow = false
    rw [c2p64_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_64) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_64).overflow = false
    rw [c2p64_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_64) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_64).overflow = false
    rw [c2p64_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_64) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_64).overflow = false
    rw [c2p64_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_64) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_64).overflow = false
    rw [c2p64_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_64) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_64).overflow = false
    rw [c2p64_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_64) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_64).overflow = false
    rw [c2p64_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_64) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_64).overflow = false
    rw [c2p64_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_64) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_64).overflow = false
    rw [c2p64_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_64) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_64).overflow = false
    rw [c2p64_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_64) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_64).overflow = false
    rw [c2p64_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_64) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_64).overflow = false
    rw [c2p64_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_64) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_64).overflow = false
    rw [c2p64_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_64) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_64).overflow = false
    rw [c2p64_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 65. -/
def start_2_65 : Level := canon clock2 65

checkpoints c2p65 := sched2 from start_2_65

theorem period_2_65 : Period clock2 65 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_65 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p65_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_65) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_65).overflow = false
    rw [c2p65_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_65) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_65).overflow = false
    rw [c2p65_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_65) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_65).overflow = false
    rw [c2p65_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_65) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_65).overflow = false
    rw [c2p65_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_65) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_65).overflow = false
    rw [c2p65_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_65) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_65).overflow = false
    rw [c2p65_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_65) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_65).overflow = false
    rw [c2p65_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_65) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_65).overflow = false
    rw [c2p65_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_65) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_65).overflow = false
    rw [c2p65_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_65) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_65).overflow = false
    rw [c2p65_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_65) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_65).overflow = false
    rw [c2p65_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_65) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_65).overflow = false
    rw [c2p65_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_65) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_65).overflow = false
    rw [c2p65_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_65) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_65).overflow = false
    rw [c2p65_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_65) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_65).overflow = false
    rw [c2p65_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_65) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_65).overflow = false
    rw [c2p65_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_65) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_65).overflow = false
    rw [c2p65_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_65) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_65).overflow = false
    rw [c2p65_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_65) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_65).overflow = false
    rw [c2p65_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 66. -/
def start_2_66 : Level := canon clock2 66

checkpoints c2p66 := sched2 from start_2_66

theorem period_2_66 : Period clock2 66 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_66 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p66_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_66) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_66).overflow = false
    rw [c2p66_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_66) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_66).overflow = false
    rw [c2p66_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_66) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_66).overflow = false
    rw [c2p66_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_66) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_66).overflow = false
    rw [c2p66_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_66) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_66).overflow = false
    rw [c2p66_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_66) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_66).overflow = false
    rw [c2p66_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_66) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_66).overflow = false
    rw [c2p66_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_66) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_66).overflow = false
    rw [c2p66_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_66) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_66).overflow = false
    rw [c2p66_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_66) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_66).overflow = false
    rw [c2p66_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_66) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_66).overflow = false
    rw [c2p66_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_66) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_66).overflow = false
    rw [c2p66_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_66) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_66).overflow = false
    rw [c2p66_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_66) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_66).overflow = false
    rw [c2p66_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_66) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_66).overflow = false
    rw [c2p66_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_66) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_66).overflow = false
    rw [c2p66_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_66) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_66).overflow = false
    rw [c2p66_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_66) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_66).overflow = false
    rw [c2p66_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_66) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_66).overflow = false
    rw [c2p66_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 67. -/
def start_2_67 : Level := canon clock2 67

checkpoints c2p67 := sched2 from start_2_67

theorem period_2_67 : Period clock2 67 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_67 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p67_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_67) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_67).overflow = false
    rw [c2p67_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_67) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_67).overflow = false
    rw [c2p67_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_67) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_67).overflow = false
    rw [c2p67_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_67) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_67).overflow = false
    rw [c2p67_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_67) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_67).overflow = false
    rw [c2p67_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_67) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_67).overflow = false
    rw [c2p67_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_67) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_67).overflow = false
    rw [c2p67_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_67) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_67).overflow = false
    rw [c2p67_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_67) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_67).overflow = false
    rw [c2p67_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_67) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_67).overflow = false
    rw [c2p67_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_67) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_67).overflow = false
    rw [c2p67_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_67) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_67).overflow = false
    rw [c2p67_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_67) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_67).overflow = false
    rw [c2p67_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_67) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_67).overflow = false
    rw [c2p67_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_67) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_67).overflow = false
    rw [c2p67_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_67) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_67).overflow = false
    rw [c2p67_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_67) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_67).overflow = false
    rw [c2p67_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_67) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_67).overflow = false
    rw [c2p67_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_67) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_67).overflow = false
    rw [c2p67_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 68. -/
def start_2_68 : Level := canon clock2 68

checkpoints c2p68 := sched2 from start_2_68

theorem period_2_68 : Period clock2 68 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_68 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p68_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_68) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_68).overflow = false
    rw [c2p68_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_68) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_68).overflow = false
    rw [c2p68_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_68) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_68).overflow = false
    rw [c2p68_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_68) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_68).overflow = false
    rw [c2p68_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_68) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_68).overflow = false
    rw [c2p68_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_68) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_68).overflow = false
    rw [c2p68_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_68) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_68).overflow = false
    rw [c2p68_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_68) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_68).overflow = false
    rw [c2p68_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_68) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_68).overflow = false
    rw [c2p68_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_68) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_68).overflow = false
    rw [c2p68_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_68) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_68).overflow = false
    rw [c2p68_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_68) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_68).overflow = false
    rw [c2p68_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_68) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_68).overflow = false
    rw [c2p68_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_68) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_68).overflow = false
    rw [c2p68_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_68) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_68).overflow = false
    rw [c2p68_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_68) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_68).overflow = false
    rw [c2p68_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_68) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_68).overflow = false
    rw [c2p68_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_68) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_68).overflow = false
    rw [c2p68_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_68) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_68).overflow = false
    rw [c2p68_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 69. -/
def start_2_69 : Level := canon clock2 69

checkpoints c2p69 := sched2 from start_2_69

theorem period_2_69 : Period clock2 69 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_69 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p69_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_69) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_69).overflow = false
    rw [c2p69_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_69) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_69).overflow = false
    rw [c2p69_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_69) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_69).overflow = false
    rw [c2p69_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_69) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_69).overflow = false
    rw [c2p69_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_69) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_69).overflow = false
    rw [c2p69_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_69) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_69).overflow = false
    rw [c2p69_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_69) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_69).overflow = false
    rw [c2p69_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_69) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_69).overflow = false
    rw [c2p69_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_69) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_69).overflow = false
    rw [c2p69_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_69) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_69).overflow = false
    rw [c2p69_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_69) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_69).overflow = false
    rw [c2p69_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_69) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_69).overflow = false
    rw [c2p69_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_69) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_69).overflow = false
    rw [c2p69_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_69) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_69).overflow = false
    rw [c2p69_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_69) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_69).overflow = false
    rw [c2p69_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_69) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_69).overflow = false
    rw [c2p69_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_69) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_69).overflow = false
    rw [c2p69_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_69) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_69).overflow = false
    rw [c2p69_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_69) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_69).overflow = false
    rw [c2p69_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 70. -/
def start_2_70 : Level := canon clock2 70

checkpoints c2p70 := sched2 from start_2_70

theorem period_2_70 : Period clock2 70 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_70 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p70_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_70) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_70).overflow = false
    rw [c2p70_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_70) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_70).overflow = false
    rw [c2p70_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_70) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_70).overflow = false
    rw [c2p70_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_70) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_70).overflow = false
    rw [c2p70_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_70) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_70).overflow = false
    rw [c2p70_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_70) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_70).overflow = false
    rw [c2p70_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_70) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_70).overflow = false
    rw [c2p70_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_70) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_70).overflow = false
    rw [c2p70_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_70) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_70).overflow = false
    rw [c2p70_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_70) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_70).overflow = false
    rw [c2p70_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_70) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_70).overflow = false
    rw [c2p70_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_70) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_70).overflow = false
    rw [c2p70_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_70) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_70).overflow = false
    rw [c2p70_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_70) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_70).overflow = false
    rw [c2p70_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_70) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_70).overflow = false
    rw [c2p70_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_70) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_70).overflow = false
    rw [c2p70_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_70) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_70).overflow = false
    rw [c2p70_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_70) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_70).overflow = false
    rw [c2p70_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_70) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_70).overflow = false
    rw [c2p70_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 71. -/
def start_2_71 : Level := canon clock2 71

checkpoints c2p71 := sched2 from start_2_71

theorem period_2_71 : Period clock2 71 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_71 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p71_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_71) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_71).overflow = false
    rw [c2p71_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_71) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_71).overflow = false
    rw [c2p71_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_71) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_71).overflow = false
    rw [c2p71_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_71) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_71).overflow = false
    rw [c2p71_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_71) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_71).overflow = false
    rw [c2p71_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_71) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_71).overflow = false
    rw [c2p71_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_71) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_71).overflow = false
    rw [c2p71_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_71) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_71).overflow = false
    rw [c2p71_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_71) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_71).overflow = false
    rw [c2p71_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_71) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_71).overflow = false
    rw [c2p71_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_71) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_71).overflow = false
    rw [c2p71_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_71) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_71).overflow = false
    rw [c2p71_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_71) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_71).overflow = false
    rw [c2p71_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_71) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_71).overflow = false
    rw [c2p71_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_71) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_71).overflow = false
    rw [c2p71_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_71) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_71).overflow = false
    rw [c2p71_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_71) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_71).overflow = false
    rw [c2p71_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_71) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_71).overflow = false
    rw [c2p71_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_71) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_71).overflow = false
    rw [c2p71_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 72. -/
def start_2_72 : Level := canon clock2 72

checkpoints c2p72 := sched2 from start_2_72

theorem period_2_72 : Period clock2 72 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_72 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p72_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_72) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_72).overflow = false
    rw [c2p72_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_72) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_72).overflow = false
    rw [c2p72_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_72) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_72).overflow = false
    rw [c2p72_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_72) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_72).overflow = false
    rw [c2p72_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_72) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_72).overflow = false
    rw [c2p72_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_72) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_72).overflow = false
    rw [c2p72_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_72) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_72).overflow = false
    rw [c2p72_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_72) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_72).overflow = false
    rw [c2p72_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_72) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_72).overflow = false
    rw [c2p72_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_72) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_72).overflow = false
    rw [c2p72_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_72) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_72).overflow = false
    rw [c2p72_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_72) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_72).overflow = false
    rw [c2p72_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_72) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_72).overflow = false
    rw [c2p72_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_72) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_72).overflow = false
    rw [c2p72_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_72) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_72).overflow = false
    rw [c2p72_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_72) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_72).overflow = false
    rw [c2p72_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_72) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_72).overflow = false
    rw [c2p72_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_72) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_72).overflow = false
    rw [c2p72_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_72) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_72).overflow = false
    rw [c2p72_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 73. -/
def start_2_73 : Level := canon clock2 73

checkpoints c2p73 := sched2 from start_2_73

theorem period_2_73 : Period clock2 73 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_73 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p73_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_73) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_73).overflow = false
    rw [c2p73_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_73) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_73).overflow = false
    rw [c2p73_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_73) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_73).overflow = false
    rw [c2p73_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_73) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_73).overflow = false
    rw [c2p73_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_73) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_73).overflow = false
    rw [c2p73_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_73) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_73).overflow = false
    rw [c2p73_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_73) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_73).overflow = false
    rw [c2p73_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_73) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_73).overflow = false
    rw [c2p73_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_73) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_73).overflow = false
    rw [c2p73_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_73) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_73).overflow = false
    rw [c2p73_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_73) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_73).overflow = false
    rw [c2p73_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_73) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_73).overflow = false
    rw [c2p73_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_73) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_73).overflow = false
    rw [c2p73_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_73) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_73).overflow = false
    rw [c2p73_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_73) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_73).overflow = false
    rw [c2p73_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_73) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_73).overflow = false
    rw [c2p73_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_73) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_73).overflow = false
    rw [c2p73_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_73) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_73).overflow = false
    rw [c2p73_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_73) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_73).overflow = false
    rw [c2p73_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 74. -/
def start_2_74 : Level := canon clock2 74

checkpoints c2p74 := sched2 from start_2_74

theorem period_2_74 : Period clock2 74 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_74 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p74_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_74) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_74).overflow = false
    rw [c2p74_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_74) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_74).overflow = false
    rw [c2p74_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_74) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_74).overflow = false
    rw [c2p74_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_74) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_74).overflow = false
    rw [c2p74_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_74) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_74).overflow = false
    rw [c2p74_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_74) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_74).overflow = false
    rw [c2p74_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_74) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_74).overflow = false
    rw [c2p74_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_74) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_74).overflow = false
    rw [c2p74_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_74) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_74).overflow = false
    rw [c2p74_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_74) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_74).overflow = false
    rw [c2p74_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_74) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_74).overflow = false
    rw [c2p74_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_74) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_74).overflow = false
    rw [c2p74_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_74) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_74).overflow = false
    rw [c2p74_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_74) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_74).overflow = false
    rw [c2p74_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_74) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_74).overflow = false
    rw [c2p74_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_74) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_74).overflow = false
    rw [c2p74_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_74) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_74).overflow = false
    rw [c2p74_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_74) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_74).overflow = false
    rw [c2p74_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_74) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_74).overflow = false
    rw [c2p74_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 75. -/
def start_2_75 : Level := canon clock2 75

checkpoints c2p75 := sched2 from start_2_75

theorem period_2_75 : Period clock2 75 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_75 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p75_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_75) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_75).overflow = false
    rw [c2p75_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_75) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_75).overflow = false
    rw [c2p75_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_75) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_75).overflow = false
    rw [c2p75_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_75) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_75).overflow = false
    rw [c2p75_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_75) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_75).overflow = false
    rw [c2p75_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_75) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_75).overflow = false
    rw [c2p75_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_75) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_75).overflow = false
    rw [c2p75_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_75) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_75).overflow = false
    rw [c2p75_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_75) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_75).overflow = false
    rw [c2p75_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_75) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_75).overflow = false
    rw [c2p75_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_75) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_75).overflow = false
    rw [c2p75_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_75) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_75).overflow = false
    rw [c2p75_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_75) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_75).overflow = false
    rw [c2p75_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_75) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_75).overflow = false
    rw [c2p75_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_75) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_75).overflow = false
    rw [c2p75_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_75) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_75).overflow = false
    rw [c2p75_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_75) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_75).overflow = false
    rw [c2p75_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_75) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_75).overflow = false
    rw [c2p75_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_75) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_75).overflow = false
    rw [c2p75_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 76. -/
def start_2_76 : Level := canon clock2 76

checkpoints c2p76 := sched2 from start_2_76

theorem period_2_76 : Period clock2 76 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_76 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p76_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_76) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_76).overflow = false
    rw [c2p76_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_76) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_76).overflow = false
    rw [c2p76_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_76) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_76).overflow = false
    rw [c2p76_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_76) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_76).overflow = false
    rw [c2p76_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_76) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_76).overflow = false
    rw [c2p76_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_76) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_76).overflow = false
    rw [c2p76_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_76) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_76).overflow = false
    rw [c2p76_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_76) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_76).overflow = false
    rw [c2p76_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_76) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_76).overflow = false
    rw [c2p76_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_76) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_76).overflow = false
    rw [c2p76_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_76) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_76).overflow = false
    rw [c2p76_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_76) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_76).overflow = false
    rw [c2p76_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_76) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_76).overflow = false
    rw [c2p76_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_76) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_76).overflow = false
    rw [c2p76_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_76) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_76).overflow = false
    rw [c2p76_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_76) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_76).overflow = false
    rw [c2p76_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_76) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_76).overflow = false
    rw [c2p76_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_76) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_76).overflow = false
    rw [c2p76_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_76) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_76).overflow = false
    rw [c2p76_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 77. -/
def start_2_77 : Level := canon clock2 77

checkpoints c2p77 := sched2 from start_2_77

theorem period_2_77 : Period clock2 77 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_77 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p77_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_77) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_77).overflow = false
    rw [c2p77_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_77) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_77).overflow = false
    rw [c2p77_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_77) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_77).overflow = false
    rw [c2p77_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_77) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_77).overflow = false
    rw [c2p77_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_77) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_77).overflow = false
    rw [c2p77_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_77) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_77).overflow = false
    rw [c2p77_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_77) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_77).overflow = false
    rw [c2p77_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_77) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_77).overflow = false
    rw [c2p77_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_77) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_77).overflow = false
    rw [c2p77_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_77) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_77).overflow = false
    rw [c2p77_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_77) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_77).overflow = false
    rw [c2p77_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_77) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_77).overflow = false
    rw [c2p77_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_77) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_77).overflow = false
    rw [c2p77_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_77) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_77).overflow = false
    rw [c2p77_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_77) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_77).overflow = false
    rw [c2p77_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_77) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_77).overflow = false
    rw [c2p77_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_77) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_77).overflow = false
    rw [c2p77_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_77) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_77).overflow = false
    rw [c2p77_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_77) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_77).overflow = false
    rw [c2p77_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 78. -/
def start_2_78 : Level := canon clock2 78

checkpoints c2p78 := sched2 from start_2_78

theorem period_2_78 : Period clock2 78 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_78 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p78_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_78) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_78).overflow = false
    rw [c2p78_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_78) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_78).overflow = false
    rw [c2p78_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_78) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_78).overflow = false
    rw [c2p78_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_78) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_78).overflow = false
    rw [c2p78_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_78) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_78).overflow = false
    rw [c2p78_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_78) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_78).overflow = false
    rw [c2p78_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_78) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_78).overflow = false
    rw [c2p78_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_78) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_78).overflow = false
    rw [c2p78_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_78) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_78).overflow = false
    rw [c2p78_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_78) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_78).overflow = false
    rw [c2p78_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_78) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_78).overflow = false
    rw [c2p78_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_78) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_78).overflow = false
    rw [c2p78_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_78) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_78).overflow = false
    rw [c2p78_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_78) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_78).overflow = false
    rw [c2p78_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_78) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_78).overflow = false
    rw [c2p78_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_78) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_78).overflow = false
    rw [c2p78_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_78) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_78).overflow = false
    rw [c2p78_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_78) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_78).overflow = false
    rw [c2p78_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_78) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_78).overflow = false
    rw [c2p78_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 79. -/
def start_2_79 : Level := canon clock2 79

checkpoints c2p79 := sched2 from start_2_79

theorem period_2_79 : Period clock2 79 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_79 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p79_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_79) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_79).overflow = false
    rw [c2p79_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_79) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_79).overflow = false
    rw [c2p79_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_79) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_79).overflow = false
    rw [c2p79_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_79) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_79).overflow = false
    rw [c2p79_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_79) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_79).overflow = false
    rw [c2p79_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_79) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_79).overflow = false
    rw [c2p79_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_79) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_79).overflow = false
    rw [c2p79_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_79) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_79).overflow = false
    rw [c2p79_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_79) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_79).overflow = false
    rw [c2p79_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_79) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_79).overflow = false
    rw [c2p79_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_79) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_79).overflow = false
    rw [c2p79_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_79) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_79).overflow = false
    rw [c2p79_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_79) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_79).overflow = false
    rw [c2p79_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_79) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_79).overflow = false
    rw [c2p79_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_79) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_79).overflow = false
    rw [c2p79_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_79) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_79).overflow = false
    rw [c2p79_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_79) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_79).overflow = false
    rw [c2p79_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_79) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_79).overflow = false
    rw [c2p79_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_79) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_79).overflow = false
    rw [c2p79_run_19]
    circuit_decide

theorem periods_2_60 (j : ℕ) (h1 : 60 ≤ j) (h2 : j < 80) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_60, period_2_61, period_2_62, period_2_63, period_2_64, period_2_65, period_2_66,
    period_2_67, period_2_68, period_2_69, period_2_70, period_2_71, period_2_72, period_2_73,
    period_2_74, period_2_75, period_2_76, period_2_77, period_2_78, period_2_79]

assert_standard_axioms periods_2_60

end Redstone.Exhaustive.HopperClock
