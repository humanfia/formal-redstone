import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `40 ≤ j < 60` (`periods_2_40`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 40. -/
def start_2_40 : Level := canon clock2 40

checkpoints c2p40 := sched2 from start_2_40

theorem period_2_40 : Period clock2 40 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_40 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p40_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_40) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_40).overflow = false
    rw [c2p40_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_40) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_40).overflow = false
    rw [c2p40_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_40) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_40).overflow = false
    rw [c2p40_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_40) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_40).overflow = false
    rw [c2p40_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_40) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_40).overflow = false
    rw [c2p40_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_40) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_40).overflow = false
    rw [c2p40_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_40) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_40).overflow = false
    rw [c2p40_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_40) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_40).overflow = false
    rw [c2p40_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_40) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_40).overflow = false
    rw [c2p40_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_40) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_40).overflow = false
    rw [c2p40_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_40) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_40).overflow = false
    rw [c2p40_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_40) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_40).overflow = false
    rw [c2p40_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_40) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_40).overflow = false
    rw [c2p40_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_40) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_40).overflow = false
    rw [c2p40_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_40) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_40).overflow = false
    rw [c2p40_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_40) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_40).overflow = false
    rw [c2p40_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_40) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_40).overflow = false
    rw [c2p40_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_40) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_40).overflow = false
    rw [c2p40_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_40) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_40).overflow = false
    rw [c2p40_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 41. -/
def start_2_41 : Level := canon clock2 41

checkpoints c2p41 := sched2 from start_2_41

theorem period_2_41 : Period clock2 41 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_41 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p41_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_41) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_41).overflow = false
    rw [c2p41_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_41) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_41).overflow = false
    rw [c2p41_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_41) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_41).overflow = false
    rw [c2p41_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_41) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_41).overflow = false
    rw [c2p41_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_41) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_41).overflow = false
    rw [c2p41_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_41) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_41).overflow = false
    rw [c2p41_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_41) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_41).overflow = false
    rw [c2p41_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_41) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_41).overflow = false
    rw [c2p41_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_41) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_41).overflow = false
    rw [c2p41_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_41) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_41).overflow = false
    rw [c2p41_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_41) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_41).overflow = false
    rw [c2p41_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_41) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_41).overflow = false
    rw [c2p41_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_41) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_41).overflow = false
    rw [c2p41_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_41) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_41).overflow = false
    rw [c2p41_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_41) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_41).overflow = false
    rw [c2p41_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_41) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_41).overflow = false
    rw [c2p41_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_41) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_41).overflow = false
    rw [c2p41_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_41) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_41).overflow = false
    rw [c2p41_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_41) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_41).overflow = false
    rw [c2p41_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 42. -/
def start_2_42 : Level := canon clock2 42

checkpoints c2p42 := sched2 from start_2_42

theorem period_2_42 : Period clock2 42 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_42 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p42_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_42) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_42).overflow = false
    rw [c2p42_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_42) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_42).overflow = false
    rw [c2p42_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_42) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_42).overflow = false
    rw [c2p42_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_42) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_42).overflow = false
    rw [c2p42_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_42) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_42).overflow = false
    rw [c2p42_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_42) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_42).overflow = false
    rw [c2p42_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_42) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_42).overflow = false
    rw [c2p42_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_42) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_42).overflow = false
    rw [c2p42_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_42) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_42).overflow = false
    rw [c2p42_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_42) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_42).overflow = false
    rw [c2p42_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_42) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_42).overflow = false
    rw [c2p42_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_42) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_42).overflow = false
    rw [c2p42_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_42) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_42).overflow = false
    rw [c2p42_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_42) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_42).overflow = false
    rw [c2p42_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_42) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_42).overflow = false
    rw [c2p42_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_42) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_42).overflow = false
    rw [c2p42_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_42) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_42).overflow = false
    rw [c2p42_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_42) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_42).overflow = false
    rw [c2p42_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_42) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_42).overflow = false
    rw [c2p42_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 43. -/
def start_2_43 : Level := canon clock2 43

checkpoints c2p43 := sched2 from start_2_43

theorem period_2_43 : Period clock2 43 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_43 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p43_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_43) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_43).overflow = false
    rw [c2p43_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_43) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_43).overflow = false
    rw [c2p43_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_43) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_43).overflow = false
    rw [c2p43_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_43) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_43).overflow = false
    rw [c2p43_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_43) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_43).overflow = false
    rw [c2p43_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_43) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_43).overflow = false
    rw [c2p43_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_43) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_43).overflow = false
    rw [c2p43_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_43) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_43).overflow = false
    rw [c2p43_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_43) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_43).overflow = false
    rw [c2p43_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_43) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_43).overflow = false
    rw [c2p43_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_43) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_43).overflow = false
    rw [c2p43_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_43) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_43).overflow = false
    rw [c2p43_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_43) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_43).overflow = false
    rw [c2p43_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_43) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_43).overflow = false
    rw [c2p43_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_43) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_43).overflow = false
    rw [c2p43_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_43) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_43).overflow = false
    rw [c2p43_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_43) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_43).overflow = false
    rw [c2p43_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_43) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_43).overflow = false
    rw [c2p43_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_43) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_43).overflow = false
    rw [c2p43_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 44. -/
def start_2_44 : Level := canon clock2 44

checkpoints c2p44 := sched2 from start_2_44

theorem period_2_44 : Period clock2 44 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_44 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p44_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_44) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_44).overflow = false
    rw [c2p44_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_44) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_44).overflow = false
    rw [c2p44_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_44) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_44).overflow = false
    rw [c2p44_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_44) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_44).overflow = false
    rw [c2p44_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_44) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_44).overflow = false
    rw [c2p44_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_44) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_44).overflow = false
    rw [c2p44_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_44) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_44).overflow = false
    rw [c2p44_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_44) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_44).overflow = false
    rw [c2p44_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_44) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_44).overflow = false
    rw [c2p44_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_44) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_44).overflow = false
    rw [c2p44_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_44) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_44).overflow = false
    rw [c2p44_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_44) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_44).overflow = false
    rw [c2p44_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_44) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_44).overflow = false
    rw [c2p44_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_44) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_44).overflow = false
    rw [c2p44_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_44) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_44).overflow = false
    rw [c2p44_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_44) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_44).overflow = false
    rw [c2p44_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_44) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_44).overflow = false
    rw [c2p44_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_44) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_44).overflow = false
    rw [c2p44_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_44) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_44).overflow = false
    rw [c2p44_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 45. -/
def start_2_45 : Level := canon clock2 45

checkpoints c2p45 := sched2 from start_2_45

theorem period_2_45 : Period clock2 45 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_45 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p45_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_45) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_45).overflow = false
    rw [c2p45_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_45) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_45).overflow = false
    rw [c2p45_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_45) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_45).overflow = false
    rw [c2p45_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_45) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_45).overflow = false
    rw [c2p45_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_45) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_45).overflow = false
    rw [c2p45_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_45) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_45).overflow = false
    rw [c2p45_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_45) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_45).overflow = false
    rw [c2p45_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_45) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_45).overflow = false
    rw [c2p45_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_45) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_45).overflow = false
    rw [c2p45_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_45) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_45).overflow = false
    rw [c2p45_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_45) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_45).overflow = false
    rw [c2p45_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_45) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_45).overflow = false
    rw [c2p45_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_45) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_45).overflow = false
    rw [c2p45_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_45) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_45).overflow = false
    rw [c2p45_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_45) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_45).overflow = false
    rw [c2p45_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_45) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_45).overflow = false
    rw [c2p45_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_45) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_45).overflow = false
    rw [c2p45_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_45) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_45).overflow = false
    rw [c2p45_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_45) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_45).overflow = false
    rw [c2p45_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 46. -/
def start_2_46 : Level := canon clock2 46

checkpoints c2p46 := sched2 from start_2_46

theorem period_2_46 : Period clock2 46 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_46 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p46_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_46) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_46).overflow = false
    rw [c2p46_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_46) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_46).overflow = false
    rw [c2p46_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_46) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_46).overflow = false
    rw [c2p46_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_46) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_46).overflow = false
    rw [c2p46_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_46) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_46).overflow = false
    rw [c2p46_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_46) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_46).overflow = false
    rw [c2p46_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_46) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_46).overflow = false
    rw [c2p46_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_46) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_46).overflow = false
    rw [c2p46_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_46) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_46).overflow = false
    rw [c2p46_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_46) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_46).overflow = false
    rw [c2p46_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_46) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_46).overflow = false
    rw [c2p46_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_46) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_46).overflow = false
    rw [c2p46_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_46) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_46).overflow = false
    rw [c2p46_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_46) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_46).overflow = false
    rw [c2p46_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_46) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_46).overflow = false
    rw [c2p46_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_46) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_46).overflow = false
    rw [c2p46_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_46) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_46).overflow = false
    rw [c2p46_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_46) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_46).overflow = false
    rw [c2p46_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_46) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_46).overflow = false
    rw [c2p46_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 47. -/
def start_2_47 : Level := canon clock2 47

checkpoints c2p47 := sched2 from start_2_47

theorem period_2_47 : Period clock2 47 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_47 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p47_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_47) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_47).overflow = false
    rw [c2p47_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_47) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_47).overflow = false
    rw [c2p47_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_47) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_47).overflow = false
    rw [c2p47_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_47) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_47).overflow = false
    rw [c2p47_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_47) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_47).overflow = false
    rw [c2p47_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_47) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_47).overflow = false
    rw [c2p47_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_47) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_47).overflow = false
    rw [c2p47_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_47) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_47).overflow = false
    rw [c2p47_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_47) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_47).overflow = false
    rw [c2p47_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_47) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_47).overflow = false
    rw [c2p47_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_47) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_47).overflow = false
    rw [c2p47_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_47) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_47).overflow = false
    rw [c2p47_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_47) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_47).overflow = false
    rw [c2p47_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_47) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_47).overflow = false
    rw [c2p47_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_47) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_47).overflow = false
    rw [c2p47_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_47) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_47).overflow = false
    rw [c2p47_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_47) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_47).overflow = false
    rw [c2p47_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_47) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_47).overflow = false
    rw [c2p47_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_47) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_47).overflow = false
    rw [c2p47_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 48. -/
def start_2_48 : Level := canon clock2 48

checkpoints c2p48 := sched2 from start_2_48

theorem period_2_48 : Period clock2 48 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_48 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p48_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_48) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_48).overflow = false
    rw [c2p48_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_48) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_48).overflow = false
    rw [c2p48_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_48) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_48).overflow = false
    rw [c2p48_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_48) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_48).overflow = false
    rw [c2p48_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_48) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_48).overflow = false
    rw [c2p48_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_48) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_48).overflow = false
    rw [c2p48_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_48) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_48).overflow = false
    rw [c2p48_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_48) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_48).overflow = false
    rw [c2p48_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_48) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_48).overflow = false
    rw [c2p48_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_48) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_48).overflow = false
    rw [c2p48_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_48) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_48).overflow = false
    rw [c2p48_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_48) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_48).overflow = false
    rw [c2p48_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_48) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_48).overflow = false
    rw [c2p48_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_48) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_48).overflow = false
    rw [c2p48_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_48) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_48).overflow = false
    rw [c2p48_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_48) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_48).overflow = false
    rw [c2p48_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_48) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_48).overflow = false
    rw [c2p48_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_48) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_48).overflow = false
    rw [c2p48_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_48) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_48).overflow = false
    rw [c2p48_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 49. -/
def start_2_49 : Level := canon clock2 49

checkpoints c2p49 := sched2 from start_2_49

theorem period_2_49 : Period clock2 49 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_49 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p49_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_49) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_49).overflow = false
    rw [c2p49_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_49) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_49).overflow = false
    rw [c2p49_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_49) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_49).overflow = false
    rw [c2p49_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_49) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_49).overflow = false
    rw [c2p49_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_49) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_49).overflow = false
    rw [c2p49_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_49) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_49).overflow = false
    rw [c2p49_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_49) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_49).overflow = false
    rw [c2p49_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_49) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_49).overflow = false
    rw [c2p49_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_49) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_49).overflow = false
    rw [c2p49_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_49) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_49).overflow = false
    rw [c2p49_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_49) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_49).overflow = false
    rw [c2p49_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_49) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_49).overflow = false
    rw [c2p49_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_49) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_49).overflow = false
    rw [c2p49_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_49) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_49).overflow = false
    rw [c2p49_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_49) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_49).overflow = false
    rw [c2p49_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_49) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_49).overflow = false
    rw [c2p49_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_49) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_49).overflow = false
    rw [c2p49_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_49) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_49).overflow = false
    rw [c2p49_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_49) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_49).overflow = false
    rw [c2p49_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 50. -/
def start_2_50 : Level := canon clock2 50

checkpoints c2p50 := sched2 from start_2_50

theorem period_2_50 : Period clock2 50 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_50 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p50_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_50) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_50).overflow = false
    rw [c2p50_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_50) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_50).overflow = false
    rw [c2p50_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_50) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_50).overflow = false
    rw [c2p50_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_50) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_50).overflow = false
    rw [c2p50_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_50) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_50).overflow = false
    rw [c2p50_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_50) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_50).overflow = false
    rw [c2p50_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_50) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_50).overflow = false
    rw [c2p50_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_50) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_50).overflow = false
    rw [c2p50_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_50) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_50).overflow = false
    rw [c2p50_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_50) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_50).overflow = false
    rw [c2p50_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_50) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_50).overflow = false
    rw [c2p50_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_50) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_50).overflow = false
    rw [c2p50_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_50) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_50).overflow = false
    rw [c2p50_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_50) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_50).overflow = false
    rw [c2p50_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_50) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_50).overflow = false
    rw [c2p50_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_50) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_50).overflow = false
    rw [c2p50_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_50) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_50).overflow = false
    rw [c2p50_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_50) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_50).overflow = false
    rw [c2p50_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_50) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_50).overflow = false
    rw [c2p50_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 51. -/
def start_2_51 : Level := canon clock2 51

checkpoints c2p51 := sched2 from start_2_51

theorem period_2_51 : Period clock2 51 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_51 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p51_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_51) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_51).overflow = false
    rw [c2p51_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_51) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_51).overflow = false
    rw [c2p51_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_51) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_51).overflow = false
    rw [c2p51_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_51) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_51).overflow = false
    rw [c2p51_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_51) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_51).overflow = false
    rw [c2p51_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_51) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_51).overflow = false
    rw [c2p51_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_51) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_51).overflow = false
    rw [c2p51_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_51) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_51).overflow = false
    rw [c2p51_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_51) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_51).overflow = false
    rw [c2p51_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_51) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_51).overflow = false
    rw [c2p51_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_51) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_51).overflow = false
    rw [c2p51_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_51) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_51).overflow = false
    rw [c2p51_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_51) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_51).overflow = false
    rw [c2p51_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_51) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_51).overflow = false
    rw [c2p51_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_51) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_51).overflow = false
    rw [c2p51_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_51) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_51).overflow = false
    rw [c2p51_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_51) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_51).overflow = false
    rw [c2p51_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_51) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_51).overflow = false
    rw [c2p51_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_51) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_51).overflow = false
    rw [c2p51_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 52. -/
def start_2_52 : Level := canon clock2 52

checkpoints c2p52 := sched2 from start_2_52

theorem period_2_52 : Period clock2 52 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_52 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p52_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_52) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_52).overflow = false
    rw [c2p52_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_52) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_52).overflow = false
    rw [c2p52_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_52) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_52).overflow = false
    rw [c2p52_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_52) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_52).overflow = false
    rw [c2p52_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_52) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_52).overflow = false
    rw [c2p52_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_52) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_52).overflow = false
    rw [c2p52_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_52) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_52).overflow = false
    rw [c2p52_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_52) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_52).overflow = false
    rw [c2p52_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_52) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_52).overflow = false
    rw [c2p52_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_52) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_52).overflow = false
    rw [c2p52_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_52) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_52).overflow = false
    rw [c2p52_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_52) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_52).overflow = false
    rw [c2p52_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_52) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_52).overflow = false
    rw [c2p52_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_52) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_52).overflow = false
    rw [c2p52_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_52) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_52).overflow = false
    rw [c2p52_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_52) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_52).overflow = false
    rw [c2p52_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_52) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_52).overflow = false
    rw [c2p52_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_52) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_52).overflow = false
    rw [c2p52_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_52) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_52).overflow = false
    rw [c2p52_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 53. -/
def start_2_53 : Level := canon clock2 53

checkpoints c2p53 := sched2 from start_2_53

theorem period_2_53 : Period clock2 53 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_53 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p53_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_53) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_53).overflow = false
    rw [c2p53_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_53) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_53).overflow = false
    rw [c2p53_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_53) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_53).overflow = false
    rw [c2p53_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_53) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_53).overflow = false
    rw [c2p53_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_53) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_53).overflow = false
    rw [c2p53_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_53) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_53).overflow = false
    rw [c2p53_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_53) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_53).overflow = false
    rw [c2p53_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_53) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_53).overflow = false
    rw [c2p53_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_53) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_53).overflow = false
    rw [c2p53_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_53) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_53).overflow = false
    rw [c2p53_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_53) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_53).overflow = false
    rw [c2p53_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_53) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_53).overflow = false
    rw [c2p53_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_53) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_53).overflow = false
    rw [c2p53_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_53) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_53).overflow = false
    rw [c2p53_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_53) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_53).overflow = false
    rw [c2p53_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_53) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_53).overflow = false
    rw [c2p53_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_53) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_53).overflow = false
    rw [c2p53_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_53) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_53).overflow = false
    rw [c2p53_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_53) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_53).overflow = false
    rw [c2p53_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 54. -/
def start_2_54 : Level := canon clock2 54

checkpoints c2p54 := sched2 from start_2_54

theorem period_2_54 : Period clock2 54 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_54 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p54_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_54) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_54).overflow = false
    rw [c2p54_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_54) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_54).overflow = false
    rw [c2p54_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_54) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_54).overflow = false
    rw [c2p54_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_54) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_54).overflow = false
    rw [c2p54_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_54) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_54).overflow = false
    rw [c2p54_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_54) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_54).overflow = false
    rw [c2p54_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_54) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_54).overflow = false
    rw [c2p54_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_54) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_54).overflow = false
    rw [c2p54_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_54) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_54).overflow = false
    rw [c2p54_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_54) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_54).overflow = false
    rw [c2p54_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_54) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_54).overflow = false
    rw [c2p54_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_54) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_54).overflow = false
    rw [c2p54_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_54) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_54).overflow = false
    rw [c2p54_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_54) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_54).overflow = false
    rw [c2p54_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_54) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_54).overflow = false
    rw [c2p54_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_54) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_54).overflow = false
    rw [c2p54_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_54) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_54).overflow = false
    rw [c2p54_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_54) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_54).overflow = false
    rw [c2p54_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_54) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_54).overflow = false
    rw [c2p54_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 55. -/
def start_2_55 : Level := canon clock2 55

checkpoints c2p55 := sched2 from start_2_55

theorem period_2_55 : Period clock2 55 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_55 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p55_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_55) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_55).overflow = false
    rw [c2p55_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_55) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_55).overflow = false
    rw [c2p55_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_55) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_55).overflow = false
    rw [c2p55_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_55) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_55).overflow = false
    rw [c2p55_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_55) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_55).overflow = false
    rw [c2p55_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_55) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_55).overflow = false
    rw [c2p55_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_55) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_55).overflow = false
    rw [c2p55_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_55) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_55).overflow = false
    rw [c2p55_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_55) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_55).overflow = false
    rw [c2p55_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_55) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_55).overflow = false
    rw [c2p55_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_55) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_55).overflow = false
    rw [c2p55_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_55) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_55).overflow = false
    rw [c2p55_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_55) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_55).overflow = false
    rw [c2p55_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_55) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_55).overflow = false
    rw [c2p55_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_55) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_55).overflow = false
    rw [c2p55_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_55) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_55).overflow = false
    rw [c2p55_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_55) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_55).overflow = false
    rw [c2p55_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_55) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_55).overflow = false
    rw [c2p55_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_55) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_55).overflow = false
    rw [c2p55_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 56. -/
def start_2_56 : Level := canon clock2 56

checkpoints c2p56 := sched2 from start_2_56

theorem period_2_56 : Period clock2 56 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_56 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p56_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_56) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_56).overflow = false
    rw [c2p56_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_56) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_56).overflow = false
    rw [c2p56_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_56) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_56).overflow = false
    rw [c2p56_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_56) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_56).overflow = false
    rw [c2p56_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_56) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_56).overflow = false
    rw [c2p56_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_56) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_56).overflow = false
    rw [c2p56_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_56) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_56).overflow = false
    rw [c2p56_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_56) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_56).overflow = false
    rw [c2p56_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_56) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_56).overflow = false
    rw [c2p56_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_56) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_56).overflow = false
    rw [c2p56_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_56) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_56).overflow = false
    rw [c2p56_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_56) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_56).overflow = false
    rw [c2p56_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_56) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_56).overflow = false
    rw [c2p56_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_56) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_56).overflow = false
    rw [c2p56_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_56) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_56).overflow = false
    rw [c2p56_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_56) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_56).overflow = false
    rw [c2p56_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_56) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_56).overflow = false
    rw [c2p56_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_56) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_56).overflow = false
    rw [c2p56_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_56) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_56).overflow = false
    rw [c2p56_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 57. -/
def start_2_57 : Level := canon clock2 57

checkpoints c2p57 := sched2 from start_2_57

theorem period_2_57 : Period clock2 57 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_57 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p57_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_57) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_57).overflow = false
    rw [c2p57_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_57) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_57).overflow = false
    rw [c2p57_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_57) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_57).overflow = false
    rw [c2p57_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_57) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_57).overflow = false
    rw [c2p57_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_57) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_57).overflow = false
    rw [c2p57_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_57) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_57).overflow = false
    rw [c2p57_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_57) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_57).overflow = false
    rw [c2p57_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_57) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_57).overflow = false
    rw [c2p57_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_57) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_57).overflow = false
    rw [c2p57_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_57) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_57).overflow = false
    rw [c2p57_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_57) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_57).overflow = false
    rw [c2p57_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_57) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_57).overflow = false
    rw [c2p57_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_57) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_57).overflow = false
    rw [c2p57_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_57) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_57).overflow = false
    rw [c2p57_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_57) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_57).overflow = false
    rw [c2p57_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_57) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_57).overflow = false
    rw [c2p57_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_57) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_57).overflow = false
    rw [c2p57_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_57) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_57).overflow = false
    rw [c2p57_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_57) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_57).overflow = false
    rw [c2p57_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 58. -/
def start_2_58 : Level := canon clock2 58

checkpoints c2p58 := sched2 from start_2_58

theorem period_2_58 : Period clock2 58 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_58 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p58_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_58) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_58).overflow = false
    rw [c2p58_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_58) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_58).overflow = false
    rw [c2p58_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_58) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_58).overflow = false
    rw [c2p58_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_58) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_58).overflow = false
    rw [c2p58_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_58) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_58).overflow = false
    rw [c2p58_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_58) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_58).overflow = false
    rw [c2p58_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_58) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_58).overflow = false
    rw [c2p58_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_58) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_58).overflow = false
    rw [c2p58_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_58) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_58).overflow = false
    rw [c2p58_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_58) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_58).overflow = false
    rw [c2p58_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_58) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_58).overflow = false
    rw [c2p58_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_58) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_58).overflow = false
    rw [c2p58_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_58) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_58).overflow = false
    rw [c2p58_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_58) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_58).overflow = false
    rw [c2p58_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_58) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_58).overflow = false
    rw [c2p58_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_58) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_58).overflow = false
    rw [c2p58_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_58) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_58).overflow = false
    rw [c2p58_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_58) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_58).overflow = false
    rw [c2p58_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_58) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_58).overflow = false
    rw [c2p58_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 59. -/
def start_2_59 : Level := canon clock2 59

checkpoints c2p59 := sched2 from start_2_59

theorem period_2_59 : Period clock2 59 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_59 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p59_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_59) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_59).overflow = false
    rw [c2p59_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_59) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_59).overflow = false
    rw [c2p59_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_59) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_59).overflow = false
    rw [c2p59_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_59) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_59).overflow = false
    rw [c2p59_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_59) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_59).overflow = false
    rw [c2p59_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_59) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_59).overflow = false
    rw [c2p59_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_59) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_59).overflow = false
    rw [c2p59_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_59) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_59).overflow = false
    rw [c2p59_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_59) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_59).overflow = false
    rw [c2p59_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_59) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_59).overflow = false
    rw [c2p59_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_59) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_59).overflow = false
    rw [c2p59_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_59) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_59).overflow = false
    rw [c2p59_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_59) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_59).overflow = false
    rw [c2p59_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_59) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_59).overflow = false
    rw [c2p59_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_59) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_59).overflow = false
    rw [c2p59_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_59) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_59).overflow = false
    rw [c2p59_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_59) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_59).overflow = false
    rw [c2p59_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_59) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_59).overflow = false
    rw [c2p59_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_59) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_59).overflow = false
    rw [c2p59_run_19]
    circuit_decide

theorem periods_2_40 (j : ℕ) (h1 : 40 ≤ j) (h2 : j < 60) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_40, period_2_41, period_2_42, period_2_43, period_2_44, period_2_45, period_2_46,
    period_2_47, period_2_48, period_2_49, period_2_50, period_2_51, period_2_52, period_2_53,
    period_2_54, period_2_55, period_2_56, period_2_57, period_2_58, period_2_59]

assert_standard_axioms periods_2_40

end Redstone.Exhaustive.HopperClock
