import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `60 ≤ j < 90` (`periods_1_60`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 60. -/
def start_1_60 : Level := canon clock1 60

checkpoints c1p60 := sched1 from start_1_60

theorem period_1_60 : Period clock1 60 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_60 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p60_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_60) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_60).overflow = false
    rw [c1p60_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_60) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_60).overflow = false
    rw [c1p60_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_60) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_60).overflow = false
    rw [c1p60_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_60) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_60).overflow = false
    rw [c1p60_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_60) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_60).overflow = false
    rw [c1p60_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_60) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_60).overflow = false
    rw [c1p60_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_60) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_60).overflow = false
    rw [c1p60_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_60) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_60).overflow = false
    rw [c1p60_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_60) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_60).overflow = false
    rw [c1p60_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_60) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_60).overflow = false
    rw [c1p60_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_60) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_60).overflow = false
    rw [c1p60_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_60) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_60).overflow = false
    rw [c1p60_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_60) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_60).overflow = false
    rw [c1p60_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 61. -/
def start_1_61 : Level := canon clock1 61

checkpoints c1p61 := sched1 from start_1_61

theorem period_1_61 : Period clock1 61 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_61 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p61_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_61) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_61).overflow = false
    rw [c1p61_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_61) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_61).overflow = false
    rw [c1p61_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_61) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_61).overflow = false
    rw [c1p61_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_61) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_61).overflow = false
    rw [c1p61_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_61) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_61).overflow = false
    rw [c1p61_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_61) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_61).overflow = false
    rw [c1p61_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_61) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_61).overflow = false
    rw [c1p61_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_61) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_61).overflow = false
    rw [c1p61_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_61) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_61).overflow = false
    rw [c1p61_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_61) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_61).overflow = false
    rw [c1p61_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_61) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_61).overflow = false
    rw [c1p61_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_61) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_61).overflow = false
    rw [c1p61_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_61) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_61).overflow = false
    rw [c1p61_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 62. -/
def start_1_62 : Level := canon clock1 62

checkpoints c1p62 := sched1 from start_1_62

theorem period_1_62 : Period clock1 62 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_62 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p62_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_62) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_62).overflow = false
    rw [c1p62_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_62) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_62).overflow = false
    rw [c1p62_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_62) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_62).overflow = false
    rw [c1p62_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_62) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_62).overflow = false
    rw [c1p62_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_62) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_62).overflow = false
    rw [c1p62_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_62) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_62).overflow = false
    rw [c1p62_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_62) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_62).overflow = false
    rw [c1p62_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_62) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_62).overflow = false
    rw [c1p62_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_62) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_62).overflow = false
    rw [c1p62_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_62) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_62).overflow = false
    rw [c1p62_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_62) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_62).overflow = false
    rw [c1p62_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_62) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_62).overflow = false
    rw [c1p62_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_62) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_62).overflow = false
    rw [c1p62_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 63. -/
def start_1_63 : Level := canon clock1 63

checkpoints c1p63 := sched1 from start_1_63

theorem period_1_63 : Period clock1 63 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_63 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p63_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_63) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_63).overflow = false
    rw [c1p63_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_63) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_63).overflow = false
    rw [c1p63_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_63) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_63).overflow = false
    rw [c1p63_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_63) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_63).overflow = false
    rw [c1p63_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_63) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_63).overflow = false
    rw [c1p63_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_63) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_63).overflow = false
    rw [c1p63_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_63) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_63).overflow = false
    rw [c1p63_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_63) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_63).overflow = false
    rw [c1p63_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_63) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_63).overflow = false
    rw [c1p63_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_63) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_63).overflow = false
    rw [c1p63_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_63) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_63).overflow = false
    rw [c1p63_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_63) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_63).overflow = false
    rw [c1p63_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_63) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_63).overflow = false
    rw [c1p63_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 64. -/
def start_1_64 : Level := canon clock1 64

checkpoints c1p64 := sched1 from start_1_64

theorem period_1_64 : Period clock1 64 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_64 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p64_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_64) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_64).overflow = false
    rw [c1p64_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_64) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_64).overflow = false
    rw [c1p64_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_64) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_64).overflow = false
    rw [c1p64_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_64) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_64).overflow = false
    rw [c1p64_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_64) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_64).overflow = false
    rw [c1p64_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_64) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_64).overflow = false
    rw [c1p64_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_64) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_64).overflow = false
    rw [c1p64_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_64) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_64).overflow = false
    rw [c1p64_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_64) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_64).overflow = false
    rw [c1p64_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_64) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_64).overflow = false
    rw [c1p64_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_64) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_64).overflow = false
    rw [c1p64_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_64) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_64).overflow = false
    rw [c1p64_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_64) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_64).overflow = false
    rw [c1p64_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 65. -/
def start_1_65 : Level := canon clock1 65

checkpoints c1p65 := sched1 from start_1_65

theorem period_1_65 : Period clock1 65 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_65 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p65_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_65) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_65).overflow = false
    rw [c1p65_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_65) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_65).overflow = false
    rw [c1p65_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_65) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_65).overflow = false
    rw [c1p65_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_65) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_65).overflow = false
    rw [c1p65_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_65) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_65).overflow = false
    rw [c1p65_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_65) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_65).overflow = false
    rw [c1p65_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_65) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_65).overflow = false
    rw [c1p65_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_65) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_65).overflow = false
    rw [c1p65_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_65) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_65).overflow = false
    rw [c1p65_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_65) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_65).overflow = false
    rw [c1p65_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_65) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_65).overflow = false
    rw [c1p65_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_65) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_65).overflow = false
    rw [c1p65_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_65) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_65).overflow = false
    rw [c1p65_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 66. -/
def start_1_66 : Level := canon clock1 66

checkpoints c1p66 := sched1 from start_1_66

theorem period_1_66 : Period clock1 66 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_66 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p66_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_66) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_66).overflow = false
    rw [c1p66_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_66) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_66).overflow = false
    rw [c1p66_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_66) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_66).overflow = false
    rw [c1p66_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_66) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_66).overflow = false
    rw [c1p66_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_66) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_66).overflow = false
    rw [c1p66_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_66) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_66).overflow = false
    rw [c1p66_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_66) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_66).overflow = false
    rw [c1p66_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_66) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_66).overflow = false
    rw [c1p66_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_66) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_66).overflow = false
    rw [c1p66_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_66) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_66).overflow = false
    rw [c1p66_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_66) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_66).overflow = false
    rw [c1p66_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_66) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_66).overflow = false
    rw [c1p66_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_66) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_66).overflow = false
    rw [c1p66_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 67. -/
def start_1_67 : Level := canon clock1 67

checkpoints c1p67 := sched1 from start_1_67

theorem period_1_67 : Period clock1 67 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_67 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p67_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_67) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_67).overflow = false
    rw [c1p67_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_67) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_67).overflow = false
    rw [c1p67_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_67) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_67).overflow = false
    rw [c1p67_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_67) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_67).overflow = false
    rw [c1p67_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_67) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_67).overflow = false
    rw [c1p67_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_67) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_67).overflow = false
    rw [c1p67_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_67) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_67).overflow = false
    rw [c1p67_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_67) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_67).overflow = false
    rw [c1p67_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_67) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_67).overflow = false
    rw [c1p67_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_67) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_67).overflow = false
    rw [c1p67_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_67) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_67).overflow = false
    rw [c1p67_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_67) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_67).overflow = false
    rw [c1p67_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_67) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_67).overflow = false
    rw [c1p67_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 68. -/
def start_1_68 : Level := canon clock1 68

checkpoints c1p68 := sched1 from start_1_68

theorem period_1_68 : Period clock1 68 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_68 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p68_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_68) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_68).overflow = false
    rw [c1p68_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_68) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_68).overflow = false
    rw [c1p68_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_68) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_68).overflow = false
    rw [c1p68_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_68) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_68).overflow = false
    rw [c1p68_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_68) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_68).overflow = false
    rw [c1p68_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_68) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_68).overflow = false
    rw [c1p68_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_68) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_68).overflow = false
    rw [c1p68_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_68) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_68).overflow = false
    rw [c1p68_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_68) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_68).overflow = false
    rw [c1p68_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_68) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_68).overflow = false
    rw [c1p68_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_68) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_68).overflow = false
    rw [c1p68_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_68) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_68).overflow = false
    rw [c1p68_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_68) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_68).overflow = false
    rw [c1p68_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 69. -/
def start_1_69 : Level := canon clock1 69

checkpoints c1p69 := sched1 from start_1_69

theorem period_1_69 : Period clock1 69 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_69 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p69_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_69) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_69).overflow = false
    rw [c1p69_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_69) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_69).overflow = false
    rw [c1p69_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_69) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_69).overflow = false
    rw [c1p69_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_69) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_69).overflow = false
    rw [c1p69_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_69) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_69).overflow = false
    rw [c1p69_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_69) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_69).overflow = false
    rw [c1p69_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_69) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_69).overflow = false
    rw [c1p69_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_69) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_69).overflow = false
    rw [c1p69_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_69) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_69).overflow = false
    rw [c1p69_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_69) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_69).overflow = false
    rw [c1p69_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_69) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_69).overflow = false
    rw [c1p69_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_69) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_69).overflow = false
    rw [c1p69_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_69) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_69).overflow = false
    rw [c1p69_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 70. -/
def start_1_70 : Level := canon clock1 70

checkpoints c1p70 := sched1 from start_1_70

theorem period_1_70 : Period clock1 70 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_70 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p70_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_70) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_70).overflow = false
    rw [c1p70_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_70) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_70).overflow = false
    rw [c1p70_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_70) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_70).overflow = false
    rw [c1p70_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_70) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_70).overflow = false
    rw [c1p70_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_70) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_70).overflow = false
    rw [c1p70_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_70) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_70).overflow = false
    rw [c1p70_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_70) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_70).overflow = false
    rw [c1p70_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_70) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_70).overflow = false
    rw [c1p70_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_70) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_70).overflow = false
    rw [c1p70_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_70) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_70).overflow = false
    rw [c1p70_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_70) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_70).overflow = false
    rw [c1p70_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_70) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_70).overflow = false
    rw [c1p70_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_70) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_70).overflow = false
    rw [c1p70_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 71. -/
def start_1_71 : Level := canon clock1 71

checkpoints c1p71 := sched1 from start_1_71

theorem period_1_71 : Period clock1 71 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_71 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p71_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_71) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_71).overflow = false
    rw [c1p71_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_71) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_71).overflow = false
    rw [c1p71_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_71) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_71).overflow = false
    rw [c1p71_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_71) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_71).overflow = false
    rw [c1p71_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_71) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_71).overflow = false
    rw [c1p71_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_71) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_71).overflow = false
    rw [c1p71_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_71) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_71).overflow = false
    rw [c1p71_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_71) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_71).overflow = false
    rw [c1p71_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_71) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_71).overflow = false
    rw [c1p71_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_71) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_71).overflow = false
    rw [c1p71_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_71) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_71).overflow = false
    rw [c1p71_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_71) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_71).overflow = false
    rw [c1p71_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_71) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_71).overflow = false
    rw [c1p71_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 72. -/
def start_1_72 : Level := canon clock1 72

checkpoints c1p72 := sched1 from start_1_72

theorem period_1_72 : Period clock1 72 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_72 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p72_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_72) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_72).overflow = false
    rw [c1p72_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_72) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_72).overflow = false
    rw [c1p72_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_72) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_72).overflow = false
    rw [c1p72_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_72) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_72).overflow = false
    rw [c1p72_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_72) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_72).overflow = false
    rw [c1p72_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_72) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_72).overflow = false
    rw [c1p72_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_72) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_72).overflow = false
    rw [c1p72_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_72) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_72).overflow = false
    rw [c1p72_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_72) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_72).overflow = false
    rw [c1p72_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_72) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_72).overflow = false
    rw [c1p72_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_72) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_72).overflow = false
    rw [c1p72_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_72) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_72).overflow = false
    rw [c1p72_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_72) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_72).overflow = false
    rw [c1p72_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 73. -/
def start_1_73 : Level := canon clock1 73

checkpoints c1p73 := sched1 from start_1_73

theorem period_1_73 : Period clock1 73 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_73 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p73_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_73) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_73).overflow = false
    rw [c1p73_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_73) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_73).overflow = false
    rw [c1p73_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_73) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_73).overflow = false
    rw [c1p73_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_73) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_73).overflow = false
    rw [c1p73_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_73) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_73).overflow = false
    rw [c1p73_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_73) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_73).overflow = false
    rw [c1p73_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_73) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_73).overflow = false
    rw [c1p73_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_73) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_73).overflow = false
    rw [c1p73_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_73) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_73).overflow = false
    rw [c1p73_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_73) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_73).overflow = false
    rw [c1p73_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_73) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_73).overflow = false
    rw [c1p73_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_73) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_73).overflow = false
    rw [c1p73_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_73) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_73).overflow = false
    rw [c1p73_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 74. -/
def start_1_74 : Level := canon clock1 74

checkpoints c1p74 := sched1 from start_1_74

theorem period_1_74 : Period clock1 74 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_74 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p74_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_74) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_74).overflow = false
    rw [c1p74_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_74) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_74).overflow = false
    rw [c1p74_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_74) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_74).overflow = false
    rw [c1p74_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_74) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_74).overflow = false
    rw [c1p74_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_74) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_74).overflow = false
    rw [c1p74_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_74) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_74).overflow = false
    rw [c1p74_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_74) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_74).overflow = false
    rw [c1p74_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_74) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_74).overflow = false
    rw [c1p74_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_74) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_74).overflow = false
    rw [c1p74_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_74) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_74).overflow = false
    rw [c1p74_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_74) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_74).overflow = false
    rw [c1p74_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_74) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_74).overflow = false
    rw [c1p74_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_74) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_74).overflow = false
    rw [c1p74_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 75. -/
def start_1_75 : Level := canon clock1 75

checkpoints c1p75 := sched1 from start_1_75

theorem period_1_75 : Period clock1 75 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_75 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p75_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_75) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_75).overflow = false
    rw [c1p75_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_75) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_75).overflow = false
    rw [c1p75_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_75) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_75).overflow = false
    rw [c1p75_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_75) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_75).overflow = false
    rw [c1p75_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_75) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_75).overflow = false
    rw [c1p75_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_75) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_75).overflow = false
    rw [c1p75_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_75) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_75).overflow = false
    rw [c1p75_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_75) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_75).overflow = false
    rw [c1p75_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_75) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_75).overflow = false
    rw [c1p75_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_75) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_75).overflow = false
    rw [c1p75_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_75) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_75).overflow = false
    rw [c1p75_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_75) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_75).overflow = false
    rw [c1p75_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_75) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_75).overflow = false
    rw [c1p75_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 76. -/
def start_1_76 : Level := canon clock1 76

checkpoints c1p76 := sched1 from start_1_76

theorem period_1_76 : Period clock1 76 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_76 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p76_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_76) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_76).overflow = false
    rw [c1p76_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_76) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_76).overflow = false
    rw [c1p76_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_76) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_76).overflow = false
    rw [c1p76_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_76) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_76).overflow = false
    rw [c1p76_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_76) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_76).overflow = false
    rw [c1p76_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_76) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_76).overflow = false
    rw [c1p76_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_76) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_76).overflow = false
    rw [c1p76_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_76) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_76).overflow = false
    rw [c1p76_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_76) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_76).overflow = false
    rw [c1p76_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_76) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_76).overflow = false
    rw [c1p76_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_76) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_76).overflow = false
    rw [c1p76_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_76) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_76).overflow = false
    rw [c1p76_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_76) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_76).overflow = false
    rw [c1p76_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 77. -/
def start_1_77 : Level := canon clock1 77

checkpoints c1p77 := sched1 from start_1_77

theorem period_1_77 : Period clock1 77 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_77 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p77_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_77) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_77).overflow = false
    rw [c1p77_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_77) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_77).overflow = false
    rw [c1p77_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_77) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_77).overflow = false
    rw [c1p77_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_77) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_77).overflow = false
    rw [c1p77_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_77) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_77).overflow = false
    rw [c1p77_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_77) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_77).overflow = false
    rw [c1p77_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_77) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_77).overflow = false
    rw [c1p77_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_77) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_77).overflow = false
    rw [c1p77_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_77) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_77).overflow = false
    rw [c1p77_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_77) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_77).overflow = false
    rw [c1p77_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_77) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_77).overflow = false
    rw [c1p77_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_77) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_77).overflow = false
    rw [c1p77_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_77) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_77).overflow = false
    rw [c1p77_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 78. -/
def start_1_78 : Level := canon clock1 78

checkpoints c1p78 := sched1 from start_1_78

theorem period_1_78 : Period clock1 78 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_78 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p78_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_78) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_78).overflow = false
    rw [c1p78_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_78) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_78).overflow = false
    rw [c1p78_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_78) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_78).overflow = false
    rw [c1p78_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_78) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_78).overflow = false
    rw [c1p78_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_78) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_78).overflow = false
    rw [c1p78_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_78) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_78).overflow = false
    rw [c1p78_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_78) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_78).overflow = false
    rw [c1p78_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_78) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_78).overflow = false
    rw [c1p78_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_78) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_78).overflow = false
    rw [c1p78_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_78) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_78).overflow = false
    rw [c1p78_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_78) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_78).overflow = false
    rw [c1p78_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_78) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_78).overflow = false
    rw [c1p78_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_78) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_78).overflow = false
    rw [c1p78_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 79. -/
def start_1_79 : Level := canon clock1 79

checkpoints c1p79 := sched1 from start_1_79

theorem period_1_79 : Period clock1 79 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_79 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p79_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_79) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_79).overflow = false
    rw [c1p79_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_79) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_79).overflow = false
    rw [c1p79_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_79) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_79).overflow = false
    rw [c1p79_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_79) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_79).overflow = false
    rw [c1p79_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_79) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_79).overflow = false
    rw [c1p79_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_79) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_79).overflow = false
    rw [c1p79_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_79) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_79).overflow = false
    rw [c1p79_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_79) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_79).overflow = false
    rw [c1p79_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_79) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_79).overflow = false
    rw [c1p79_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_79) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_79).overflow = false
    rw [c1p79_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_79) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_79).overflow = false
    rw [c1p79_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_79) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_79).overflow = false
    rw [c1p79_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_79) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_79).overflow = false
    rw [c1p79_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 80. -/
def start_1_80 : Level := canon clock1 80

checkpoints c1p80 := sched1 from start_1_80

theorem period_1_80 : Period clock1 80 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_80 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p80_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_80) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_80).overflow = false
    rw [c1p80_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_80) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_80).overflow = false
    rw [c1p80_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_80) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_80).overflow = false
    rw [c1p80_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_80) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_80).overflow = false
    rw [c1p80_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_80) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_80).overflow = false
    rw [c1p80_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_80) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_80).overflow = false
    rw [c1p80_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_80) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_80).overflow = false
    rw [c1p80_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_80) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_80).overflow = false
    rw [c1p80_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_80) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_80).overflow = false
    rw [c1p80_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_80) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_80).overflow = false
    rw [c1p80_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_80) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_80).overflow = false
    rw [c1p80_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_80) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_80).overflow = false
    rw [c1p80_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_80) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_80).overflow = false
    rw [c1p80_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 81. -/
def start_1_81 : Level := canon clock1 81

checkpoints c1p81 := sched1 from start_1_81

theorem period_1_81 : Period clock1 81 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_81 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p81_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_81) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_81).overflow = false
    rw [c1p81_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_81) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_81).overflow = false
    rw [c1p81_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_81) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_81).overflow = false
    rw [c1p81_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_81) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_81).overflow = false
    rw [c1p81_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_81) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_81).overflow = false
    rw [c1p81_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_81) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_81).overflow = false
    rw [c1p81_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_81) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_81).overflow = false
    rw [c1p81_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_81) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_81).overflow = false
    rw [c1p81_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_81) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_81).overflow = false
    rw [c1p81_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_81) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_81).overflow = false
    rw [c1p81_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_81) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_81).overflow = false
    rw [c1p81_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_81) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_81).overflow = false
    rw [c1p81_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_81) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_81).overflow = false
    rw [c1p81_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 82. -/
def start_1_82 : Level := canon clock1 82

checkpoints c1p82 := sched1 from start_1_82

theorem period_1_82 : Period clock1 82 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_82 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p82_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_82) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_82).overflow = false
    rw [c1p82_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_82) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_82).overflow = false
    rw [c1p82_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_82) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_82).overflow = false
    rw [c1p82_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_82) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_82).overflow = false
    rw [c1p82_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_82) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_82).overflow = false
    rw [c1p82_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_82) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_82).overflow = false
    rw [c1p82_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_82) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_82).overflow = false
    rw [c1p82_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_82) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_82).overflow = false
    rw [c1p82_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_82) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_82).overflow = false
    rw [c1p82_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_82) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_82).overflow = false
    rw [c1p82_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_82) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_82).overflow = false
    rw [c1p82_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_82) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_82).overflow = false
    rw [c1p82_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_82) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_82).overflow = false
    rw [c1p82_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 83. -/
def start_1_83 : Level := canon clock1 83

checkpoints c1p83 := sched1 from start_1_83

theorem period_1_83 : Period clock1 83 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_83 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p83_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_83) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_83).overflow = false
    rw [c1p83_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_83) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_83).overflow = false
    rw [c1p83_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_83) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_83).overflow = false
    rw [c1p83_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_83) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_83).overflow = false
    rw [c1p83_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_83) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_83).overflow = false
    rw [c1p83_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_83) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_83).overflow = false
    rw [c1p83_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_83) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_83).overflow = false
    rw [c1p83_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_83) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_83).overflow = false
    rw [c1p83_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_83) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_83).overflow = false
    rw [c1p83_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_83) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_83).overflow = false
    rw [c1p83_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_83) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_83).overflow = false
    rw [c1p83_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_83) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_83).overflow = false
    rw [c1p83_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_83) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_83).overflow = false
    rw [c1p83_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 84. -/
def start_1_84 : Level := canon clock1 84

checkpoints c1p84 := sched1 from start_1_84

theorem period_1_84 : Period clock1 84 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_84 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p84_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_84) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_84).overflow = false
    rw [c1p84_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_84) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_84).overflow = false
    rw [c1p84_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_84) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_84).overflow = false
    rw [c1p84_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_84) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_84).overflow = false
    rw [c1p84_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_84) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_84).overflow = false
    rw [c1p84_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_84) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_84).overflow = false
    rw [c1p84_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_84) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_84).overflow = false
    rw [c1p84_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_84) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_84).overflow = false
    rw [c1p84_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_84) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_84).overflow = false
    rw [c1p84_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_84) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_84).overflow = false
    rw [c1p84_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_84) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_84).overflow = false
    rw [c1p84_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_84) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_84).overflow = false
    rw [c1p84_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_84) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_84).overflow = false
    rw [c1p84_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 85. -/
def start_1_85 : Level := canon clock1 85

checkpoints c1p85 := sched1 from start_1_85

theorem period_1_85 : Period clock1 85 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_85 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p85_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_85) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_85).overflow = false
    rw [c1p85_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_85) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_85).overflow = false
    rw [c1p85_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_85) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_85).overflow = false
    rw [c1p85_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_85) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_85).overflow = false
    rw [c1p85_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_85) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_85).overflow = false
    rw [c1p85_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_85) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_85).overflow = false
    rw [c1p85_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_85) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_85).overflow = false
    rw [c1p85_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_85) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_85).overflow = false
    rw [c1p85_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_85) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_85).overflow = false
    rw [c1p85_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_85) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_85).overflow = false
    rw [c1p85_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_85) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_85).overflow = false
    rw [c1p85_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_85) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_85).overflow = false
    rw [c1p85_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_85) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_85).overflow = false
    rw [c1p85_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 86. -/
def start_1_86 : Level := canon clock1 86

checkpoints c1p86 := sched1 from start_1_86

theorem period_1_86 : Period clock1 86 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_86 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p86_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_86) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_86).overflow = false
    rw [c1p86_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_86) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_86).overflow = false
    rw [c1p86_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_86) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_86).overflow = false
    rw [c1p86_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_86) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_86).overflow = false
    rw [c1p86_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_86) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_86).overflow = false
    rw [c1p86_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_86) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_86).overflow = false
    rw [c1p86_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_86) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_86).overflow = false
    rw [c1p86_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_86) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_86).overflow = false
    rw [c1p86_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_86) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_86).overflow = false
    rw [c1p86_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_86) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_86).overflow = false
    rw [c1p86_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_86) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_86).overflow = false
    rw [c1p86_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_86) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_86).overflow = false
    rw [c1p86_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_86) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_86).overflow = false
    rw [c1p86_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 87. -/
def start_1_87 : Level := canon clock1 87

checkpoints c1p87 := sched1 from start_1_87

theorem period_1_87 : Period clock1 87 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_87 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p87_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_87) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_87).overflow = false
    rw [c1p87_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_87) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_87).overflow = false
    rw [c1p87_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_87) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_87).overflow = false
    rw [c1p87_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_87) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_87).overflow = false
    rw [c1p87_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_87) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_87).overflow = false
    rw [c1p87_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_87) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_87).overflow = false
    rw [c1p87_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_87) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_87).overflow = false
    rw [c1p87_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_87) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_87).overflow = false
    rw [c1p87_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_87) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_87).overflow = false
    rw [c1p87_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_87) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_87).overflow = false
    rw [c1p87_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_87) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_87).overflow = false
    rw [c1p87_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_87) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_87).overflow = false
    rw [c1p87_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_87) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_87).overflow = false
    rw [c1p87_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 88. -/
def start_1_88 : Level := canon clock1 88

checkpoints c1p88 := sched1 from start_1_88

theorem period_1_88 : Period clock1 88 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_88 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p88_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_88) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_88).overflow = false
    rw [c1p88_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_88) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_88).overflow = false
    rw [c1p88_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_88) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_88).overflow = false
    rw [c1p88_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_88) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_88).overflow = false
    rw [c1p88_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_88) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_88).overflow = false
    rw [c1p88_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_88) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_88).overflow = false
    rw [c1p88_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_88) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_88).overflow = false
    rw [c1p88_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_88) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_88).overflow = false
    rw [c1p88_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_88) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_88).overflow = false
    rw [c1p88_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_88) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_88).overflow = false
    rw [c1p88_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_88) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_88).overflow = false
    rw [c1p88_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_88) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_88).overflow = false
    rw [c1p88_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_88) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_88).overflow = false
    rw [c1p88_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 89. -/
def start_1_89 : Level := canon clock1 89

checkpoints c1p89 := sched1 from start_1_89

theorem period_1_89 : Period clock1 89 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_89 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p89_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_89) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_89).overflow = false
    rw [c1p89_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_89) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_89).overflow = false
    rw [c1p89_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_89) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_89).overflow = false
    rw [c1p89_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_89) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_89).overflow = false
    rw [c1p89_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_89) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_89).overflow = false
    rw [c1p89_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_89) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_89).overflow = false
    rw [c1p89_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_89) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_89).overflow = false
    rw [c1p89_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_89) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_89).overflow = false
    rw [c1p89_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_89) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_89).overflow = false
    rw [c1p89_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_89) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_89).overflow = false
    rw [c1p89_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_89) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_89).overflow = false
    rw [c1p89_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_89) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_89).overflow = false
    rw [c1p89_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_89) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_89).overflow = false
    rw [c1p89_run_13]
    circuit_decide

theorem periods_1_60 (j : ℕ) (h1 : 60 ≤ j) (h2 : j < 90) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_60, period_1_61, period_1_62, period_1_63, period_1_64, period_1_65, period_1_66,
    period_1_67, period_1_68, period_1_69, period_1_70, period_1_71, period_1_72, period_1_73,
    period_1_74, period_1_75, period_1_76, period_1_77, period_1_78, period_1_79, period_1_80,
    period_1_81, period_1_82, period_1_83, period_1_84, period_1_85, period_1_86, period_1_87,
    period_1_88, period_1_89]

assert_standard_axioms periods_1_60

end Redstone.Exhaustive.HopperClock
