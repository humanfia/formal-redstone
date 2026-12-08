import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `80 ≤ j < 100` (`periods_2_80`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 80. -/
def start_2_80 : Level := canon clock2 80

checkpoints c2p80 := sched2 from start_2_80

theorem period_2_80 : Period clock2 80 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_80 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p80_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_80) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_80).overflow = false
    rw [c2p80_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_80) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_80).overflow = false
    rw [c2p80_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_80) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_80).overflow = false
    rw [c2p80_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_80) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_80).overflow = false
    rw [c2p80_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_80) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_80).overflow = false
    rw [c2p80_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_80) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_80).overflow = false
    rw [c2p80_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_80) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_80).overflow = false
    rw [c2p80_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_80) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_80).overflow = false
    rw [c2p80_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_80) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_80).overflow = false
    rw [c2p80_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_80) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_80).overflow = false
    rw [c2p80_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_80) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_80).overflow = false
    rw [c2p80_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_80) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_80).overflow = false
    rw [c2p80_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_80) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_80).overflow = false
    rw [c2p80_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_80) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_80).overflow = false
    rw [c2p80_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_80) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_80).overflow = false
    rw [c2p80_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_80) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_80).overflow = false
    rw [c2p80_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_80) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_80).overflow = false
    rw [c2p80_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_80) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_80).overflow = false
    rw [c2p80_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_80) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_80).overflow = false
    rw [c2p80_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 81. -/
def start_2_81 : Level := canon clock2 81

checkpoints c2p81 := sched2 from start_2_81

theorem period_2_81 : Period clock2 81 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_81 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p81_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_81) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_81).overflow = false
    rw [c2p81_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_81) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_81).overflow = false
    rw [c2p81_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_81) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_81).overflow = false
    rw [c2p81_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_81) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_81).overflow = false
    rw [c2p81_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_81) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_81).overflow = false
    rw [c2p81_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_81) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_81).overflow = false
    rw [c2p81_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_81) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_81).overflow = false
    rw [c2p81_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_81) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_81).overflow = false
    rw [c2p81_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_81) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_81).overflow = false
    rw [c2p81_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_81) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_81).overflow = false
    rw [c2p81_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_81) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_81).overflow = false
    rw [c2p81_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_81) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_81).overflow = false
    rw [c2p81_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_81) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_81).overflow = false
    rw [c2p81_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_81) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_81).overflow = false
    rw [c2p81_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_81) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_81).overflow = false
    rw [c2p81_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_81) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_81).overflow = false
    rw [c2p81_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_81) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_81).overflow = false
    rw [c2p81_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_81) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_81).overflow = false
    rw [c2p81_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_81) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_81).overflow = false
    rw [c2p81_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 82. -/
def start_2_82 : Level := canon clock2 82

checkpoints c2p82 := sched2 from start_2_82

theorem period_2_82 : Period clock2 82 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_82 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p82_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_82) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_82).overflow = false
    rw [c2p82_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_82) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_82).overflow = false
    rw [c2p82_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_82) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_82).overflow = false
    rw [c2p82_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_82) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_82).overflow = false
    rw [c2p82_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_82) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_82).overflow = false
    rw [c2p82_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_82) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_82).overflow = false
    rw [c2p82_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_82) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_82).overflow = false
    rw [c2p82_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_82) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_82).overflow = false
    rw [c2p82_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_82) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_82).overflow = false
    rw [c2p82_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_82) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_82).overflow = false
    rw [c2p82_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_82) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_82).overflow = false
    rw [c2p82_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_82) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_82).overflow = false
    rw [c2p82_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_82) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_82).overflow = false
    rw [c2p82_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_82) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_82).overflow = false
    rw [c2p82_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_82) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_82).overflow = false
    rw [c2p82_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_82) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_82).overflow = false
    rw [c2p82_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_82) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_82).overflow = false
    rw [c2p82_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_82) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_82).overflow = false
    rw [c2p82_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_82) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_82).overflow = false
    rw [c2p82_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 83. -/
def start_2_83 : Level := canon clock2 83

checkpoints c2p83 := sched2 from start_2_83

theorem period_2_83 : Period clock2 83 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_83 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p83_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_83) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_83).overflow = false
    rw [c2p83_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_83) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_83).overflow = false
    rw [c2p83_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_83) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_83).overflow = false
    rw [c2p83_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_83) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_83).overflow = false
    rw [c2p83_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_83) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_83).overflow = false
    rw [c2p83_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_83) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_83).overflow = false
    rw [c2p83_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_83) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_83).overflow = false
    rw [c2p83_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_83) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_83).overflow = false
    rw [c2p83_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_83) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_83).overflow = false
    rw [c2p83_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_83) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_83).overflow = false
    rw [c2p83_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_83) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_83).overflow = false
    rw [c2p83_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_83) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_83).overflow = false
    rw [c2p83_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_83) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_83).overflow = false
    rw [c2p83_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_83) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_83).overflow = false
    rw [c2p83_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_83) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_83).overflow = false
    rw [c2p83_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_83) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_83).overflow = false
    rw [c2p83_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_83) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_83).overflow = false
    rw [c2p83_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_83) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_83).overflow = false
    rw [c2p83_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_83) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_83).overflow = false
    rw [c2p83_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 84. -/
def start_2_84 : Level := canon clock2 84

checkpoints c2p84 := sched2 from start_2_84

theorem period_2_84 : Period clock2 84 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_84 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p84_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_84) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_84).overflow = false
    rw [c2p84_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_84) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_84).overflow = false
    rw [c2p84_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_84) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_84).overflow = false
    rw [c2p84_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_84) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_84).overflow = false
    rw [c2p84_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_84) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_84).overflow = false
    rw [c2p84_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_84) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_84).overflow = false
    rw [c2p84_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_84) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_84).overflow = false
    rw [c2p84_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_84) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_84).overflow = false
    rw [c2p84_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_84) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_84).overflow = false
    rw [c2p84_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_84) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_84).overflow = false
    rw [c2p84_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_84) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_84).overflow = false
    rw [c2p84_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_84) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_84).overflow = false
    rw [c2p84_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_84) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_84).overflow = false
    rw [c2p84_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_84) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_84).overflow = false
    rw [c2p84_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_84) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_84).overflow = false
    rw [c2p84_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_84) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_84).overflow = false
    rw [c2p84_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_84) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_84).overflow = false
    rw [c2p84_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_84) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_84).overflow = false
    rw [c2p84_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_84) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_84).overflow = false
    rw [c2p84_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 85. -/
def start_2_85 : Level := canon clock2 85

checkpoints c2p85 := sched2 from start_2_85

theorem period_2_85 : Period clock2 85 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_85 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p85_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_85) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_85).overflow = false
    rw [c2p85_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_85) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_85).overflow = false
    rw [c2p85_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_85) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_85).overflow = false
    rw [c2p85_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_85) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_85).overflow = false
    rw [c2p85_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_85) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_85).overflow = false
    rw [c2p85_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_85) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_85).overflow = false
    rw [c2p85_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_85) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_85).overflow = false
    rw [c2p85_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_85) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_85).overflow = false
    rw [c2p85_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_85) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_85).overflow = false
    rw [c2p85_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_85) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_85).overflow = false
    rw [c2p85_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_85) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_85).overflow = false
    rw [c2p85_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_85) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_85).overflow = false
    rw [c2p85_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_85) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_85).overflow = false
    rw [c2p85_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_85) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_85).overflow = false
    rw [c2p85_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_85) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_85).overflow = false
    rw [c2p85_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_85) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_85).overflow = false
    rw [c2p85_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_85) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_85).overflow = false
    rw [c2p85_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_85) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_85).overflow = false
    rw [c2p85_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_85) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_85).overflow = false
    rw [c2p85_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 86. -/
def start_2_86 : Level := canon clock2 86

checkpoints c2p86 := sched2 from start_2_86

theorem period_2_86 : Period clock2 86 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_86 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p86_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_86) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_86).overflow = false
    rw [c2p86_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_86) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_86).overflow = false
    rw [c2p86_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_86) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_86).overflow = false
    rw [c2p86_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_86) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_86).overflow = false
    rw [c2p86_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_86) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_86).overflow = false
    rw [c2p86_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_86) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_86).overflow = false
    rw [c2p86_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_86) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_86).overflow = false
    rw [c2p86_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_86) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_86).overflow = false
    rw [c2p86_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_86) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_86).overflow = false
    rw [c2p86_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_86) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_86).overflow = false
    rw [c2p86_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_86) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_86).overflow = false
    rw [c2p86_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_86) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_86).overflow = false
    rw [c2p86_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_86) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_86).overflow = false
    rw [c2p86_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_86) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_86).overflow = false
    rw [c2p86_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_86) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_86).overflow = false
    rw [c2p86_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_86) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_86).overflow = false
    rw [c2p86_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_86) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_86).overflow = false
    rw [c2p86_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_86) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_86).overflow = false
    rw [c2p86_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_86) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_86).overflow = false
    rw [c2p86_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 87. -/
def start_2_87 : Level := canon clock2 87

checkpoints c2p87 := sched2 from start_2_87

theorem period_2_87 : Period clock2 87 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_87 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p87_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_87) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_87).overflow = false
    rw [c2p87_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_87) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_87).overflow = false
    rw [c2p87_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_87) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_87).overflow = false
    rw [c2p87_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_87) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_87).overflow = false
    rw [c2p87_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_87) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_87).overflow = false
    rw [c2p87_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_87) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_87).overflow = false
    rw [c2p87_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_87) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_87).overflow = false
    rw [c2p87_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_87) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_87).overflow = false
    rw [c2p87_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_87) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_87).overflow = false
    rw [c2p87_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_87) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_87).overflow = false
    rw [c2p87_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_87) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_87).overflow = false
    rw [c2p87_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_87) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_87).overflow = false
    rw [c2p87_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_87) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_87).overflow = false
    rw [c2p87_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_87) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_87).overflow = false
    rw [c2p87_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_87) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_87).overflow = false
    rw [c2p87_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_87) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_87).overflow = false
    rw [c2p87_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_87) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_87).overflow = false
    rw [c2p87_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_87) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_87).overflow = false
    rw [c2p87_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_87) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_87).overflow = false
    rw [c2p87_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 88. -/
def start_2_88 : Level := canon clock2 88

checkpoints c2p88 := sched2 from start_2_88

theorem period_2_88 : Period clock2 88 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_88 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p88_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_88) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_88).overflow = false
    rw [c2p88_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_88) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_88).overflow = false
    rw [c2p88_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_88) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_88).overflow = false
    rw [c2p88_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_88) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_88).overflow = false
    rw [c2p88_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_88) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_88).overflow = false
    rw [c2p88_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_88) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_88).overflow = false
    rw [c2p88_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_88) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_88).overflow = false
    rw [c2p88_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_88) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_88).overflow = false
    rw [c2p88_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_88) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_88).overflow = false
    rw [c2p88_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_88) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_88).overflow = false
    rw [c2p88_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_88) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_88).overflow = false
    rw [c2p88_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_88) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_88).overflow = false
    rw [c2p88_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_88) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_88).overflow = false
    rw [c2p88_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_88) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_88).overflow = false
    rw [c2p88_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_88) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_88).overflow = false
    rw [c2p88_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_88) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_88).overflow = false
    rw [c2p88_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_88) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_88).overflow = false
    rw [c2p88_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_88) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_88).overflow = false
    rw [c2p88_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_88) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_88).overflow = false
    rw [c2p88_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 89. -/
def start_2_89 : Level := canon clock2 89

checkpoints c2p89 := sched2 from start_2_89

theorem period_2_89 : Period clock2 89 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_89 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p89_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_89) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_89).overflow = false
    rw [c2p89_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_89) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_89).overflow = false
    rw [c2p89_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_89) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_89).overflow = false
    rw [c2p89_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_89) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_89).overflow = false
    rw [c2p89_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_89) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_89).overflow = false
    rw [c2p89_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_89) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_89).overflow = false
    rw [c2p89_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_89) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_89).overflow = false
    rw [c2p89_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_89) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_89).overflow = false
    rw [c2p89_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_89) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_89).overflow = false
    rw [c2p89_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_89) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_89).overflow = false
    rw [c2p89_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_89) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_89).overflow = false
    rw [c2p89_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_89) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_89).overflow = false
    rw [c2p89_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_89) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_89).overflow = false
    rw [c2p89_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_89) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_89).overflow = false
    rw [c2p89_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_89) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_89).overflow = false
    rw [c2p89_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_89) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_89).overflow = false
    rw [c2p89_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_89) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_89).overflow = false
    rw [c2p89_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_89) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_89).overflow = false
    rw [c2p89_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_89) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_89).overflow = false
    rw [c2p89_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 90. -/
def start_2_90 : Level := canon clock2 90

checkpoints c2p90 := sched2 from start_2_90

theorem period_2_90 : Period clock2 90 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_90 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p90_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_90) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_90).overflow = false
    rw [c2p90_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_90) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_90).overflow = false
    rw [c2p90_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_90) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_90).overflow = false
    rw [c2p90_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_90) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_90).overflow = false
    rw [c2p90_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_90) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_90).overflow = false
    rw [c2p90_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_90) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_90).overflow = false
    rw [c2p90_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_90) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_90).overflow = false
    rw [c2p90_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_90) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_90).overflow = false
    rw [c2p90_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_90) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_90).overflow = false
    rw [c2p90_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_90) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_90).overflow = false
    rw [c2p90_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_90) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_90).overflow = false
    rw [c2p90_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_90) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_90).overflow = false
    rw [c2p90_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_90) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_90).overflow = false
    rw [c2p90_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_90) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_90).overflow = false
    rw [c2p90_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_90) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_90).overflow = false
    rw [c2p90_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_90) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_90).overflow = false
    rw [c2p90_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_90) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_90).overflow = false
    rw [c2p90_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_90) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_90).overflow = false
    rw [c2p90_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_90) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_90).overflow = false
    rw [c2p90_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 91. -/
def start_2_91 : Level := canon clock2 91

checkpoints c2p91 := sched2 from start_2_91

theorem period_2_91 : Period clock2 91 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_91 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p91_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_91) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_91).overflow = false
    rw [c2p91_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_91) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_91).overflow = false
    rw [c2p91_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_91) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_91).overflow = false
    rw [c2p91_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_91) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_91).overflow = false
    rw [c2p91_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_91) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_91).overflow = false
    rw [c2p91_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_91) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_91).overflow = false
    rw [c2p91_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_91) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_91).overflow = false
    rw [c2p91_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_91) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_91).overflow = false
    rw [c2p91_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_91) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_91).overflow = false
    rw [c2p91_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_91) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_91).overflow = false
    rw [c2p91_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_91) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_91).overflow = false
    rw [c2p91_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_91) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_91).overflow = false
    rw [c2p91_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_91) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_91).overflow = false
    rw [c2p91_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_91) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_91).overflow = false
    rw [c2p91_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_91) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_91).overflow = false
    rw [c2p91_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_91) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_91).overflow = false
    rw [c2p91_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_91) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_91).overflow = false
    rw [c2p91_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_91) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_91).overflow = false
    rw [c2p91_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_91) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_91).overflow = false
    rw [c2p91_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 92. -/
def start_2_92 : Level := canon clock2 92

checkpoints c2p92 := sched2 from start_2_92

theorem period_2_92 : Period clock2 92 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_92 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p92_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_92) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_92).overflow = false
    rw [c2p92_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_92) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_92).overflow = false
    rw [c2p92_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_92) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_92).overflow = false
    rw [c2p92_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_92) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_92).overflow = false
    rw [c2p92_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_92) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_92).overflow = false
    rw [c2p92_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_92) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_92).overflow = false
    rw [c2p92_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_92) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_92).overflow = false
    rw [c2p92_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_92) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_92).overflow = false
    rw [c2p92_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_92) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_92).overflow = false
    rw [c2p92_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_92) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_92).overflow = false
    rw [c2p92_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_92) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_92).overflow = false
    rw [c2p92_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_92) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_92).overflow = false
    rw [c2p92_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_92) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_92).overflow = false
    rw [c2p92_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_92) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_92).overflow = false
    rw [c2p92_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_92) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_92).overflow = false
    rw [c2p92_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_92) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_92).overflow = false
    rw [c2p92_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_92) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_92).overflow = false
    rw [c2p92_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_92) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_92).overflow = false
    rw [c2p92_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_92) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_92).overflow = false
    rw [c2p92_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 93. -/
def start_2_93 : Level := canon clock2 93

checkpoints c2p93 := sched2 from start_2_93

theorem period_2_93 : Period clock2 93 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_93 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p93_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_93) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_93).overflow = false
    rw [c2p93_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_93) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_93).overflow = false
    rw [c2p93_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_93) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_93).overflow = false
    rw [c2p93_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_93) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_93).overflow = false
    rw [c2p93_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_93) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_93).overflow = false
    rw [c2p93_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_93) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_93).overflow = false
    rw [c2p93_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_93) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_93).overflow = false
    rw [c2p93_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_93) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_93).overflow = false
    rw [c2p93_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_93) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_93).overflow = false
    rw [c2p93_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_93) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_93).overflow = false
    rw [c2p93_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_93) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_93).overflow = false
    rw [c2p93_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_93) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_93).overflow = false
    rw [c2p93_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_93) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_93).overflow = false
    rw [c2p93_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_93) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_93).overflow = false
    rw [c2p93_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_93) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_93).overflow = false
    rw [c2p93_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_93) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_93).overflow = false
    rw [c2p93_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_93) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_93).overflow = false
    rw [c2p93_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_93) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_93).overflow = false
    rw [c2p93_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_93) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_93).overflow = false
    rw [c2p93_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 94. -/
def start_2_94 : Level := canon clock2 94

checkpoints c2p94 := sched2 from start_2_94

theorem period_2_94 : Period clock2 94 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_94 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p94_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_94) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_94).overflow = false
    rw [c2p94_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_94) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_94).overflow = false
    rw [c2p94_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_94) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_94).overflow = false
    rw [c2p94_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_94) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_94).overflow = false
    rw [c2p94_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_94) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_94).overflow = false
    rw [c2p94_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_94) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_94).overflow = false
    rw [c2p94_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_94) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_94).overflow = false
    rw [c2p94_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_94) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_94).overflow = false
    rw [c2p94_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_94) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_94).overflow = false
    rw [c2p94_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_94) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_94).overflow = false
    rw [c2p94_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_94) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_94).overflow = false
    rw [c2p94_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_94) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_94).overflow = false
    rw [c2p94_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_94) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_94).overflow = false
    rw [c2p94_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_94) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_94).overflow = false
    rw [c2p94_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_94) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_94).overflow = false
    rw [c2p94_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_94) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_94).overflow = false
    rw [c2p94_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_94) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_94).overflow = false
    rw [c2p94_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_94) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_94).overflow = false
    rw [c2p94_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_94) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_94).overflow = false
    rw [c2p94_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 95. -/
def start_2_95 : Level := canon clock2 95

checkpoints c2p95 := sched2 from start_2_95

theorem period_2_95 : Period clock2 95 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_95 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p95_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_95) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_95).overflow = false
    rw [c2p95_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_95) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_95).overflow = false
    rw [c2p95_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_95) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_95).overflow = false
    rw [c2p95_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_95) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_95).overflow = false
    rw [c2p95_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_95) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_95).overflow = false
    rw [c2p95_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_95) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_95).overflow = false
    rw [c2p95_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_95) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_95).overflow = false
    rw [c2p95_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_95) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_95).overflow = false
    rw [c2p95_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_95) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_95).overflow = false
    rw [c2p95_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_95) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_95).overflow = false
    rw [c2p95_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_95) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_95).overflow = false
    rw [c2p95_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_95) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_95).overflow = false
    rw [c2p95_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_95) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_95).overflow = false
    rw [c2p95_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_95) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_95).overflow = false
    rw [c2p95_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_95) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_95).overflow = false
    rw [c2p95_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_95) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_95).overflow = false
    rw [c2p95_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_95) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_95).overflow = false
    rw [c2p95_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_95) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_95).overflow = false
    rw [c2p95_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_95) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_95).overflow = false
    rw [c2p95_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 96. -/
def start_2_96 : Level := canon clock2 96

checkpoints c2p96 := sched2 from start_2_96

theorem period_2_96 : Period clock2 96 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_96 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p96_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_96) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_96).overflow = false
    rw [c2p96_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_96) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_96).overflow = false
    rw [c2p96_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_96) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_96).overflow = false
    rw [c2p96_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_96) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_96).overflow = false
    rw [c2p96_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_96) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_96).overflow = false
    rw [c2p96_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_96) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_96).overflow = false
    rw [c2p96_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_96) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_96).overflow = false
    rw [c2p96_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_96) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_96).overflow = false
    rw [c2p96_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_96) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_96).overflow = false
    rw [c2p96_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_96) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_96).overflow = false
    rw [c2p96_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_96) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_96).overflow = false
    rw [c2p96_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_96) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_96).overflow = false
    rw [c2p96_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_96) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_96).overflow = false
    rw [c2p96_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_96) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_96).overflow = false
    rw [c2p96_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_96) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_96).overflow = false
    rw [c2p96_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_96) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_96).overflow = false
    rw [c2p96_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_96) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_96).overflow = false
    rw [c2p96_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_96) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_96).overflow = false
    rw [c2p96_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_96) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_96).overflow = false
    rw [c2p96_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 97. -/
def start_2_97 : Level := canon clock2 97

checkpoints c2p97 := sched2 from start_2_97

theorem period_2_97 : Period clock2 97 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_97 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p97_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_97) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_97).overflow = false
    rw [c2p97_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_97) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_97).overflow = false
    rw [c2p97_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_97) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_97).overflow = false
    rw [c2p97_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_97) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_97).overflow = false
    rw [c2p97_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_97) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_97).overflow = false
    rw [c2p97_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_97) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_97).overflow = false
    rw [c2p97_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_97) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_97).overflow = false
    rw [c2p97_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_97) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_97).overflow = false
    rw [c2p97_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_97) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_97).overflow = false
    rw [c2p97_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_97) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_97).overflow = false
    rw [c2p97_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_97) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_97).overflow = false
    rw [c2p97_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_97) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_97).overflow = false
    rw [c2p97_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_97) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_97).overflow = false
    rw [c2p97_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_97) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_97).overflow = false
    rw [c2p97_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_97) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_97).overflow = false
    rw [c2p97_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_97) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_97).overflow = false
    rw [c2p97_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_97) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_97).overflow = false
    rw [c2p97_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_97) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_97).overflow = false
    rw [c2p97_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_97) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_97).overflow = false
    rw [c2p97_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 98. -/
def start_2_98 : Level := canon clock2 98

checkpoints c2p98 := sched2 from start_2_98

theorem period_2_98 : Period clock2 98 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_98 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p98_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_98) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_98).overflow = false
    rw [c2p98_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_98) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_98).overflow = false
    rw [c2p98_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_98) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_98).overflow = false
    rw [c2p98_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_98) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_98).overflow = false
    rw [c2p98_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_98) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_98).overflow = false
    rw [c2p98_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_98) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_98).overflow = false
    rw [c2p98_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_98) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_98).overflow = false
    rw [c2p98_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_98) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_98).overflow = false
    rw [c2p98_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_98) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_98).overflow = false
    rw [c2p98_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_98) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_98).overflow = false
    rw [c2p98_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_98) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_98).overflow = false
    rw [c2p98_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_98) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_98).overflow = false
    rw [c2p98_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_98) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_98).overflow = false
    rw [c2p98_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_98) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_98).overflow = false
    rw [c2p98_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_98) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_98).overflow = false
    rw [c2p98_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_98) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_98).overflow = false
    rw [c2p98_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_98) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_98).overflow = false
    rw [c2p98_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_98) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_98).overflow = false
    rw [c2p98_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_98) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_98).overflow = false
    rw [c2p98_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 99. -/
def start_2_99 : Level := canon clock2 99

checkpoints c2p99 := sched2 from start_2_99

theorem period_2_99 : Period clock2 99 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_99 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p99_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_99) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_99).overflow = false
    rw [c2p99_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_99) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_99).overflow = false
    rw [c2p99_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_99) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_99).overflow = false
    rw [c2p99_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_99) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_99).overflow = false
    rw [c2p99_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_99) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_99).overflow = false
    rw [c2p99_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_99) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_99).overflow = false
    rw [c2p99_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_99) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_99).overflow = false
    rw [c2p99_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_99) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_99).overflow = false
    rw [c2p99_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_99) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_99).overflow = false
    rw [c2p99_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_99) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_99).overflow = false
    rw [c2p99_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_99) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_99).overflow = false
    rw [c2p99_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_99) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_99).overflow = false
    rw [c2p99_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_99) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_99).overflow = false
    rw [c2p99_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_99) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_99).overflow = false
    rw [c2p99_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_99) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_99).overflow = false
    rw [c2p99_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_99) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_99).overflow = false
    rw [c2p99_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_99) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_99).overflow = false
    rw [c2p99_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_99) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_99).overflow = false
    rw [c2p99_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_99) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_99).overflow = false
    rw [c2p99_run_19]
    circuit_decide

theorem periods_2_80 (j : ℕ) (h1 : 80 ≤ j) (h2 : j < 100) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_80, period_2_81, period_2_82, period_2_83, period_2_84, period_2_85, period_2_86,
    period_2_87, period_2_88, period_2_89, period_2_90, period_2_91, period_2_92, period_2_93,
    period_2_94, period_2_95, period_2_96, period_2_97, period_2_98, period_2_99]

assert_standard_axioms periods_2_80

end Redstone.Exhaustive.HopperClock
