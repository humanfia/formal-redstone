import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `400 ≤ j < 420` (`periods_2_400`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 400. -/
def start_2_400 : Level := canon clock2 400

checkpoints c2p400 := sched2 from start_2_400

theorem period_2_400 : Period clock2 400 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_400 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p400_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_400) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_400).overflow = false
    rw [c2p400_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_400) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_400).overflow = false
    rw [c2p400_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_400) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_400).overflow = false
    rw [c2p400_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_400) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_400).overflow = false
    rw [c2p400_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_400) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_400).overflow = false
    rw [c2p400_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_400) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_400).overflow = false
    rw [c2p400_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_400) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_400).overflow = false
    rw [c2p400_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_400) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_400).overflow = false
    rw [c2p400_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_400) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_400).overflow = false
    rw [c2p400_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_400) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_400).overflow = false
    rw [c2p400_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_400) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_400).overflow = false
    rw [c2p400_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_400) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_400).overflow = false
    rw [c2p400_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_400) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_400).overflow = false
    rw [c2p400_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_400) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_400).overflow = false
    rw [c2p400_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_400) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_400).overflow = false
    rw [c2p400_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_400) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_400).overflow = false
    rw [c2p400_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_400) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_400).overflow = false
    rw [c2p400_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_400) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_400).overflow = false
    rw [c2p400_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_400) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_400).overflow = false
    rw [c2p400_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 401. -/
def start_2_401 : Level := canon clock2 401

checkpoints c2p401 := sched2 from start_2_401

theorem period_2_401 : Period clock2 401 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_401 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p401_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_401) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_401).overflow = false
    rw [c2p401_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_401) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_401).overflow = false
    rw [c2p401_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_401) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_401).overflow = false
    rw [c2p401_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_401) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_401).overflow = false
    rw [c2p401_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_401) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_401).overflow = false
    rw [c2p401_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_401) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_401).overflow = false
    rw [c2p401_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_401) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_401).overflow = false
    rw [c2p401_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_401) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_401).overflow = false
    rw [c2p401_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_401) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_401).overflow = false
    rw [c2p401_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_401) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_401).overflow = false
    rw [c2p401_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_401) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_401).overflow = false
    rw [c2p401_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_401) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_401).overflow = false
    rw [c2p401_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_401) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_401).overflow = false
    rw [c2p401_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_401) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_401).overflow = false
    rw [c2p401_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_401) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_401).overflow = false
    rw [c2p401_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_401) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_401).overflow = false
    rw [c2p401_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_401) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_401).overflow = false
    rw [c2p401_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_401) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_401).overflow = false
    rw [c2p401_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_401) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_401).overflow = false
    rw [c2p401_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 402. -/
def start_2_402 : Level := canon clock2 402

checkpoints c2p402 := sched2 from start_2_402

theorem period_2_402 : Period clock2 402 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_402 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p402_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_402) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_402).overflow = false
    rw [c2p402_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_402) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_402).overflow = false
    rw [c2p402_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_402) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_402).overflow = false
    rw [c2p402_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_402) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_402).overflow = false
    rw [c2p402_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_402) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_402).overflow = false
    rw [c2p402_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_402) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_402).overflow = false
    rw [c2p402_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_402) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_402).overflow = false
    rw [c2p402_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_402) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_402).overflow = false
    rw [c2p402_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_402) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_402).overflow = false
    rw [c2p402_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_402) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_402).overflow = false
    rw [c2p402_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_402) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_402).overflow = false
    rw [c2p402_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_402) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_402).overflow = false
    rw [c2p402_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_402) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_402).overflow = false
    rw [c2p402_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_402) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_402).overflow = false
    rw [c2p402_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_402) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_402).overflow = false
    rw [c2p402_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_402) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_402).overflow = false
    rw [c2p402_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_402) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_402).overflow = false
    rw [c2p402_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_402) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_402).overflow = false
    rw [c2p402_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_402) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_402).overflow = false
    rw [c2p402_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 403. -/
def start_2_403 : Level := canon clock2 403

checkpoints c2p403 := sched2 from start_2_403

theorem period_2_403 : Period clock2 403 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_403 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p403_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_403) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_403).overflow = false
    rw [c2p403_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_403) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_403).overflow = false
    rw [c2p403_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_403) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_403).overflow = false
    rw [c2p403_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_403) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_403).overflow = false
    rw [c2p403_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_403) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_403).overflow = false
    rw [c2p403_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_403) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_403).overflow = false
    rw [c2p403_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_403) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_403).overflow = false
    rw [c2p403_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_403) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_403).overflow = false
    rw [c2p403_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_403) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_403).overflow = false
    rw [c2p403_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_403) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_403).overflow = false
    rw [c2p403_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_403) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_403).overflow = false
    rw [c2p403_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_403) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_403).overflow = false
    rw [c2p403_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_403) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_403).overflow = false
    rw [c2p403_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_403) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_403).overflow = false
    rw [c2p403_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_403) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_403).overflow = false
    rw [c2p403_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_403) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_403).overflow = false
    rw [c2p403_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_403) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_403).overflow = false
    rw [c2p403_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_403) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_403).overflow = false
    rw [c2p403_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_403) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_403).overflow = false
    rw [c2p403_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 404. -/
def start_2_404 : Level := canon clock2 404

checkpoints c2p404 := sched2 from start_2_404

theorem period_2_404 : Period clock2 404 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_404 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p404_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_404) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_404).overflow = false
    rw [c2p404_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_404) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_404).overflow = false
    rw [c2p404_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_404) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_404).overflow = false
    rw [c2p404_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_404) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_404).overflow = false
    rw [c2p404_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_404) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_404).overflow = false
    rw [c2p404_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_404) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_404).overflow = false
    rw [c2p404_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_404) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_404).overflow = false
    rw [c2p404_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_404) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_404).overflow = false
    rw [c2p404_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_404) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_404).overflow = false
    rw [c2p404_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_404) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_404).overflow = false
    rw [c2p404_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_404) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_404).overflow = false
    rw [c2p404_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_404) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_404).overflow = false
    rw [c2p404_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_404) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_404).overflow = false
    rw [c2p404_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_404) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_404).overflow = false
    rw [c2p404_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_404) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_404).overflow = false
    rw [c2p404_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_404) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_404).overflow = false
    rw [c2p404_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_404) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_404).overflow = false
    rw [c2p404_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_404) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_404).overflow = false
    rw [c2p404_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_404) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_404).overflow = false
    rw [c2p404_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 405. -/
def start_2_405 : Level := canon clock2 405

checkpoints c2p405 := sched2 from start_2_405

theorem period_2_405 : Period clock2 405 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_405 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p405_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_405) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_405).overflow = false
    rw [c2p405_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_405) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_405).overflow = false
    rw [c2p405_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_405) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_405).overflow = false
    rw [c2p405_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_405) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_405).overflow = false
    rw [c2p405_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_405) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_405).overflow = false
    rw [c2p405_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_405) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_405).overflow = false
    rw [c2p405_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_405) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_405).overflow = false
    rw [c2p405_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_405) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_405).overflow = false
    rw [c2p405_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_405) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_405).overflow = false
    rw [c2p405_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_405) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_405).overflow = false
    rw [c2p405_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_405) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_405).overflow = false
    rw [c2p405_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_405) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_405).overflow = false
    rw [c2p405_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_405) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_405).overflow = false
    rw [c2p405_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_405) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_405).overflow = false
    rw [c2p405_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_405) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_405).overflow = false
    rw [c2p405_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_405) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_405).overflow = false
    rw [c2p405_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_405) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_405).overflow = false
    rw [c2p405_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_405) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_405).overflow = false
    rw [c2p405_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_405) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_405).overflow = false
    rw [c2p405_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 406. -/
def start_2_406 : Level := canon clock2 406

checkpoints c2p406 := sched2 from start_2_406

theorem period_2_406 : Period clock2 406 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_406 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p406_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_406) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_406).overflow = false
    rw [c2p406_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_406) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_406).overflow = false
    rw [c2p406_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_406) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_406).overflow = false
    rw [c2p406_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_406) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_406).overflow = false
    rw [c2p406_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_406) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_406).overflow = false
    rw [c2p406_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_406) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_406).overflow = false
    rw [c2p406_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_406) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_406).overflow = false
    rw [c2p406_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_406) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_406).overflow = false
    rw [c2p406_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_406) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_406).overflow = false
    rw [c2p406_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_406) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_406).overflow = false
    rw [c2p406_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_406) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_406).overflow = false
    rw [c2p406_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_406) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_406).overflow = false
    rw [c2p406_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_406) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_406).overflow = false
    rw [c2p406_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_406) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_406).overflow = false
    rw [c2p406_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_406) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_406).overflow = false
    rw [c2p406_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_406) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_406).overflow = false
    rw [c2p406_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_406) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_406).overflow = false
    rw [c2p406_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_406) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_406).overflow = false
    rw [c2p406_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_406) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_406).overflow = false
    rw [c2p406_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 407. -/
def start_2_407 : Level := canon clock2 407

checkpoints c2p407 := sched2 from start_2_407

theorem period_2_407 : Period clock2 407 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_407 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p407_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_407) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_407).overflow = false
    rw [c2p407_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_407) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_407).overflow = false
    rw [c2p407_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_407) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_407).overflow = false
    rw [c2p407_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_407) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_407).overflow = false
    rw [c2p407_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_407) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_407).overflow = false
    rw [c2p407_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_407) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_407).overflow = false
    rw [c2p407_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_407) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_407).overflow = false
    rw [c2p407_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_407) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_407).overflow = false
    rw [c2p407_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_407) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_407).overflow = false
    rw [c2p407_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_407) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_407).overflow = false
    rw [c2p407_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_407) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_407).overflow = false
    rw [c2p407_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_407) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_407).overflow = false
    rw [c2p407_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_407) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_407).overflow = false
    rw [c2p407_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_407) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_407).overflow = false
    rw [c2p407_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_407) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_407).overflow = false
    rw [c2p407_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_407) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_407).overflow = false
    rw [c2p407_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_407) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_407).overflow = false
    rw [c2p407_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_407) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_407).overflow = false
    rw [c2p407_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_407) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_407).overflow = false
    rw [c2p407_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 408. -/
def start_2_408 : Level := canon clock2 408

checkpoints c2p408 := sched2 from start_2_408

theorem period_2_408 : Period clock2 408 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_408 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p408_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_408) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_408).overflow = false
    rw [c2p408_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_408) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_408).overflow = false
    rw [c2p408_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_408) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_408).overflow = false
    rw [c2p408_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_408) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_408).overflow = false
    rw [c2p408_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_408) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_408).overflow = false
    rw [c2p408_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_408) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_408).overflow = false
    rw [c2p408_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_408) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_408).overflow = false
    rw [c2p408_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_408) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_408).overflow = false
    rw [c2p408_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_408) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_408).overflow = false
    rw [c2p408_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_408) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_408).overflow = false
    rw [c2p408_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_408) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_408).overflow = false
    rw [c2p408_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_408) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_408).overflow = false
    rw [c2p408_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_408) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_408).overflow = false
    rw [c2p408_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_408) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_408).overflow = false
    rw [c2p408_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_408) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_408).overflow = false
    rw [c2p408_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_408) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_408).overflow = false
    rw [c2p408_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_408) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_408).overflow = false
    rw [c2p408_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_408) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_408).overflow = false
    rw [c2p408_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_408) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_408).overflow = false
    rw [c2p408_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 409. -/
def start_2_409 : Level := canon clock2 409

checkpoints c2p409 := sched2 from start_2_409

theorem period_2_409 : Period clock2 409 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_409 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p409_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_409) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_409).overflow = false
    rw [c2p409_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_409) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_409).overflow = false
    rw [c2p409_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_409) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_409).overflow = false
    rw [c2p409_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_409) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_409).overflow = false
    rw [c2p409_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_409) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_409).overflow = false
    rw [c2p409_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_409) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_409).overflow = false
    rw [c2p409_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_409) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_409).overflow = false
    rw [c2p409_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_409) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_409).overflow = false
    rw [c2p409_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_409) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_409).overflow = false
    rw [c2p409_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_409) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_409).overflow = false
    rw [c2p409_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_409) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_409).overflow = false
    rw [c2p409_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_409) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_409).overflow = false
    rw [c2p409_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_409) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_409).overflow = false
    rw [c2p409_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_409) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_409).overflow = false
    rw [c2p409_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_409) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_409).overflow = false
    rw [c2p409_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_409) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_409).overflow = false
    rw [c2p409_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_409) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_409).overflow = false
    rw [c2p409_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_409) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_409).overflow = false
    rw [c2p409_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_409) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_409).overflow = false
    rw [c2p409_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 410. -/
def start_2_410 : Level := canon clock2 410

checkpoints c2p410 := sched2 from start_2_410

theorem period_2_410 : Period clock2 410 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_410 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p410_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_410) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_410).overflow = false
    rw [c2p410_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_410) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_410).overflow = false
    rw [c2p410_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_410) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_410).overflow = false
    rw [c2p410_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_410) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_410).overflow = false
    rw [c2p410_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_410) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_410).overflow = false
    rw [c2p410_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_410) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_410).overflow = false
    rw [c2p410_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_410) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_410).overflow = false
    rw [c2p410_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_410) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_410).overflow = false
    rw [c2p410_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_410) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_410).overflow = false
    rw [c2p410_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_410) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_410).overflow = false
    rw [c2p410_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_410) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_410).overflow = false
    rw [c2p410_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_410) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_410).overflow = false
    rw [c2p410_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_410) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_410).overflow = false
    rw [c2p410_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_410) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_410).overflow = false
    rw [c2p410_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_410) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_410).overflow = false
    rw [c2p410_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_410) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_410).overflow = false
    rw [c2p410_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_410) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_410).overflow = false
    rw [c2p410_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_410) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_410).overflow = false
    rw [c2p410_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_410) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_410).overflow = false
    rw [c2p410_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 411. -/
def start_2_411 : Level := canon clock2 411

checkpoints c2p411 := sched2 from start_2_411

theorem period_2_411 : Period clock2 411 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_411 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p411_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_411) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_411).overflow = false
    rw [c2p411_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_411) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_411).overflow = false
    rw [c2p411_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_411) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_411).overflow = false
    rw [c2p411_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_411) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_411).overflow = false
    rw [c2p411_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_411) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_411).overflow = false
    rw [c2p411_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_411) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_411).overflow = false
    rw [c2p411_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_411) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_411).overflow = false
    rw [c2p411_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_411) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_411).overflow = false
    rw [c2p411_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_411) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_411).overflow = false
    rw [c2p411_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_411) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_411).overflow = false
    rw [c2p411_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_411) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_411).overflow = false
    rw [c2p411_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_411) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_411).overflow = false
    rw [c2p411_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_411) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_411).overflow = false
    rw [c2p411_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_411) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_411).overflow = false
    rw [c2p411_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_411) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_411).overflow = false
    rw [c2p411_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_411) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_411).overflow = false
    rw [c2p411_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_411) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_411).overflow = false
    rw [c2p411_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_411) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_411).overflow = false
    rw [c2p411_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_411) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_411).overflow = false
    rw [c2p411_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 412. -/
def start_2_412 : Level := canon clock2 412

checkpoints c2p412 := sched2 from start_2_412

theorem period_2_412 : Period clock2 412 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_412 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p412_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_412) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_412).overflow = false
    rw [c2p412_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_412) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_412).overflow = false
    rw [c2p412_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_412) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_412).overflow = false
    rw [c2p412_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_412) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_412).overflow = false
    rw [c2p412_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_412) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_412).overflow = false
    rw [c2p412_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_412) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_412).overflow = false
    rw [c2p412_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_412) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_412).overflow = false
    rw [c2p412_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_412) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_412).overflow = false
    rw [c2p412_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_412) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_412).overflow = false
    rw [c2p412_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_412) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_412).overflow = false
    rw [c2p412_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_412) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_412).overflow = false
    rw [c2p412_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_412) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_412).overflow = false
    rw [c2p412_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_412) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_412).overflow = false
    rw [c2p412_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_412) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_412).overflow = false
    rw [c2p412_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_412) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_412).overflow = false
    rw [c2p412_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_412) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_412).overflow = false
    rw [c2p412_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_412) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_412).overflow = false
    rw [c2p412_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_412) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_412).overflow = false
    rw [c2p412_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_412) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_412).overflow = false
    rw [c2p412_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 413. -/
def start_2_413 : Level := canon clock2 413

checkpoints c2p413 := sched2 from start_2_413

theorem period_2_413 : Period clock2 413 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_413 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p413_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_413) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_413).overflow = false
    rw [c2p413_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_413) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_413).overflow = false
    rw [c2p413_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_413) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_413).overflow = false
    rw [c2p413_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_413) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_413).overflow = false
    rw [c2p413_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_413) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_413).overflow = false
    rw [c2p413_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_413) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_413).overflow = false
    rw [c2p413_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_413) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_413).overflow = false
    rw [c2p413_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_413) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_413).overflow = false
    rw [c2p413_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_413) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_413).overflow = false
    rw [c2p413_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_413) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_413).overflow = false
    rw [c2p413_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_413) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_413).overflow = false
    rw [c2p413_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_413) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_413).overflow = false
    rw [c2p413_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_413) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_413).overflow = false
    rw [c2p413_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_413) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_413).overflow = false
    rw [c2p413_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_413) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_413).overflow = false
    rw [c2p413_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_413) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_413).overflow = false
    rw [c2p413_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_413) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_413).overflow = false
    rw [c2p413_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_413) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_413).overflow = false
    rw [c2p413_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_413) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_413).overflow = false
    rw [c2p413_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 414. -/
def start_2_414 : Level := canon clock2 414

checkpoints c2p414 := sched2 from start_2_414

theorem period_2_414 : Period clock2 414 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_414 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p414_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_414) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_414).overflow = false
    rw [c2p414_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_414) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_414).overflow = false
    rw [c2p414_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_414) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_414).overflow = false
    rw [c2p414_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_414) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_414).overflow = false
    rw [c2p414_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_414) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_414).overflow = false
    rw [c2p414_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_414) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_414).overflow = false
    rw [c2p414_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_414) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_414).overflow = false
    rw [c2p414_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_414) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_414).overflow = false
    rw [c2p414_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_414) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_414).overflow = false
    rw [c2p414_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_414) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_414).overflow = false
    rw [c2p414_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_414) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_414).overflow = false
    rw [c2p414_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_414) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_414).overflow = false
    rw [c2p414_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_414) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_414).overflow = false
    rw [c2p414_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_414) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_414).overflow = false
    rw [c2p414_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_414) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_414).overflow = false
    rw [c2p414_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_414) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_414).overflow = false
    rw [c2p414_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_414) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_414).overflow = false
    rw [c2p414_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_414) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_414).overflow = false
    rw [c2p414_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_414) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_414).overflow = false
    rw [c2p414_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 415. -/
def start_2_415 : Level := canon clock2 415

checkpoints c2p415 := sched2 from start_2_415

theorem period_2_415 : Period clock2 415 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_415 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p415_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_415) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_415).overflow = false
    rw [c2p415_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_415) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_415).overflow = false
    rw [c2p415_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_415) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_415).overflow = false
    rw [c2p415_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_415) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_415).overflow = false
    rw [c2p415_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_415) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_415).overflow = false
    rw [c2p415_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_415) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_415).overflow = false
    rw [c2p415_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_415) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_415).overflow = false
    rw [c2p415_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_415) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_415).overflow = false
    rw [c2p415_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_415) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_415).overflow = false
    rw [c2p415_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_415) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_415).overflow = false
    rw [c2p415_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_415) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_415).overflow = false
    rw [c2p415_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_415) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_415).overflow = false
    rw [c2p415_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_415) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_415).overflow = false
    rw [c2p415_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_415) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_415).overflow = false
    rw [c2p415_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_415) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_415).overflow = false
    rw [c2p415_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_415) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_415).overflow = false
    rw [c2p415_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_415) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_415).overflow = false
    rw [c2p415_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_415) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_415).overflow = false
    rw [c2p415_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_415) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_415).overflow = false
    rw [c2p415_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 416. -/
def start_2_416 : Level := canon clock2 416

checkpoints c2p416 := sched2 from start_2_416

theorem period_2_416 : Period clock2 416 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_416 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p416_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_416) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_416).overflow = false
    rw [c2p416_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_416) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_416).overflow = false
    rw [c2p416_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_416) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_416).overflow = false
    rw [c2p416_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_416) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_416).overflow = false
    rw [c2p416_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_416) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_416).overflow = false
    rw [c2p416_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_416) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_416).overflow = false
    rw [c2p416_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_416) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_416).overflow = false
    rw [c2p416_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_416) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_416).overflow = false
    rw [c2p416_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_416) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_416).overflow = false
    rw [c2p416_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_416) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_416).overflow = false
    rw [c2p416_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_416) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_416).overflow = false
    rw [c2p416_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_416) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_416).overflow = false
    rw [c2p416_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_416) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_416).overflow = false
    rw [c2p416_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_416) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_416).overflow = false
    rw [c2p416_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_416) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_416).overflow = false
    rw [c2p416_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_416) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_416).overflow = false
    rw [c2p416_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_416) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_416).overflow = false
    rw [c2p416_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_416) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_416).overflow = false
    rw [c2p416_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_416) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_416).overflow = false
    rw [c2p416_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 417. -/
def start_2_417 : Level := canon clock2 417

checkpoints c2p417 := sched2 from start_2_417

theorem period_2_417 : Period clock2 417 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_417 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p417_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_417) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_417).overflow = false
    rw [c2p417_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_417) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_417).overflow = false
    rw [c2p417_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_417) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_417).overflow = false
    rw [c2p417_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_417) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_417).overflow = false
    rw [c2p417_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_417) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_417).overflow = false
    rw [c2p417_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_417) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_417).overflow = false
    rw [c2p417_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_417) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_417).overflow = false
    rw [c2p417_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_417) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_417).overflow = false
    rw [c2p417_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_417) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_417).overflow = false
    rw [c2p417_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_417) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_417).overflow = false
    rw [c2p417_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_417) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_417).overflow = false
    rw [c2p417_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_417) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_417).overflow = false
    rw [c2p417_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_417) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_417).overflow = false
    rw [c2p417_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_417) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_417).overflow = false
    rw [c2p417_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_417) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_417).overflow = false
    rw [c2p417_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_417) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_417).overflow = false
    rw [c2p417_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_417) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_417).overflow = false
    rw [c2p417_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_417) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_417).overflow = false
    rw [c2p417_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_417) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_417).overflow = false
    rw [c2p417_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 418. -/
def start_2_418 : Level := canon clock2 418

checkpoints c2p418 := sched2 from start_2_418

theorem period_2_418 : Period clock2 418 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_418 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p418_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_418) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_418).overflow = false
    rw [c2p418_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_418) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_418).overflow = false
    rw [c2p418_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_418) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_418).overflow = false
    rw [c2p418_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_418) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_418).overflow = false
    rw [c2p418_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_418) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_418).overflow = false
    rw [c2p418_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_418) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_418).overflow = false
    rw [c2p418_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_418) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_418).overflow = false
    rw [c2p418_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_418) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_418).overflow = false
    rw [c2p418_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_418) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_418).overflow = false
    rw [c2p418_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_418) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_418).overflow = false
    rw [c2p418_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_418) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_418).overflow = false
    rw [c2p418_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_418) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_418).overflow = false
    rw [c2p418_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_418) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_418).overflow = false
    rw [c2p418_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_418) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_418).overflow = false
    rw [c2p418_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_418) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_418).overflow = false
    rw [c2p418_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_418) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_418).overflow = false
    rw [c2p418_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_418) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_418).overflow = false
    rw [c2p418_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_418) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_418).overflow = false
    rw [c2p418_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_418) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_418).overflow = false
    rw [c2p418_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 419. -/
def start_2_419 : Level := canon clock2 419

checkpoints c2p419 := sched2 from start_2_419

theorem period_2_419 : Period clock2 419 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_419 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p419_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_419) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_419).overflow = false
    rw [c2p419_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_419) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_419).overflow = false
    rw [c2p419_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_419) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_419).overflow = false
    rw [c2p419_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_419) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_419).overflow = false
    rw [c2p419_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_419) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_419).overflow = false
    rw [c2p419_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_419) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_419).overflow = false
    rw [c2p419_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_419) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_419).overflow = false
    rw [c2p419_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_419) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_419).overflow = false
    rw [c2p419_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_419) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_419).overflow = false
    rw [c2p419_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_419) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_419).overflow = false
    rw [c2p419_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_419) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_419).overflow = false
    rw [c2p419_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_419) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_419).overflow = false
    rw [c2p419_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_419) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_419).overflow = false
    rw [c2p419_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_419) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_419).overflow = false
    rw [c2p419_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_419) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_419).overflow = false
    rw [c2p419_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_419) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_419).overflow = false
    rw [c2p419_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_419) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_419).overflow = false
    rw [c2p419_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_419) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_419).overflow = false
    rw [c2p419_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_419) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_419).overflow = false
    rw [c2p419_run_19]
    circuit_decide

theorem periods_2_400 (j : ℕ) (h1 : 400 ≤ j) (h2 : j < 420) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_400, period_2_401, period_2_402, period_2_403, period_2_404, period_2_405,
    period_2_406, period_2_407, period_2_408, period_2_409, period_2_410, period_2_411,
    period_2_412, period_2_413, period_2_414, period_2_415, period_2_416, period_2_417,
    period_2_418, period_2_419]

assert_standard_axioms periods_2_400

end Redstone.Exhaustive.HopperClock
