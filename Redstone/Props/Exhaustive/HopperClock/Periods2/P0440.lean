import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `440 ≤ j < 460` (`periods_2_440`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 440. -/
def start_2_440 : Level := canon clock2 440

checkpoints c2p440 := sched2 from start_2_440

theorem period_2_440 : Period clock2 440 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_440 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p440_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_440) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_440).overflow = false
    rw [c2p440_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_440) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_440).overflow = false
    rw [c2p440_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_440) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_440).overflow = false
    rw [c2p440_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_440) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_440).overflow = false
    rw [c2p440_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_440) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_440).overflow = false
    rw [c2p440_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_440) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_440).overflow = false
    rw [c2p440_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_440) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_440).overflow = false
    rw [c2p440_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_440) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_440).overflow = false
    rw [c2p440_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_440) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_440).overflow = false
    rw [c2p440_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_440) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_440).overflow = false
    rw [c2p440_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_440) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_440).overflow = false
    rw [c2p440_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_440) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_440).overflow = false
    rw [c2p440_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_440) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_440).overflow = false
    rw [c2p440_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_440) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_440).overflow = false
    rw [c2p440_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_440) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_440).overflow = false
    rw [c2p440_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_440) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_440).overflow = false
    rw [c2p440_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_440) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_440).overflow = false
    rw [c2p440_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_440) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_440).overflow = false
    rw [c2p440_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_440) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_440).overflow = false
    rw [c2p440_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 441. -/
def start_2_441 : Level := canon clock2 441

checkpoints c2p441 := sched2 from start_2_441

theorem period_2_441 : Period clock2 441 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_441 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p441_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_441) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_441).overflow = false
    rw [c2p441_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_441) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_441).overflow = false
    rw [c2p441_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_441) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_441).overflow = false
    rw [c2p441_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_441) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_441).overflow = false
    rw [c2p441_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_441) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_441).overflow = false
    rw [c2p441_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_441) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_441).overflow = false
    rw [c2p441_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_441) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_441).overflow = false
    rw [c2p441_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_441) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_441).overflow = false
    rw [c2p441_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_441) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_441).overflow = false
    rw [c2p441_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_441) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_441).overflow = false
    rw [c2p441_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_441) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_441).overflow = false
    rw [c2p441_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_441) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_441).overflow = false
    rw [c2p441_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_441) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_441).overflow = false
    rw [c2p441_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_441) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_441).overflow = false
    rw [c2p441_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_441) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_441).overflow = false
    rw [c2p441_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_441) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_441).overflow = false
    rw [c2p441_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_441) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_441).overflow = false
    rw [c2p441_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_441) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_441).overflow = false
    rw [c2p441_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_441) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_441).overflow = false
    rw [c2p441_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 442. -/
def start_2_442 : Level := canon clock2 442

checkpoints c2p442 := sched2 from start_2_442

theorem period_2_442 : Period clock2 442 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_442 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p442_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_442) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_442).overflow = false
    rw [c2p442_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_442) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_442).overflow = false
    rw [c2p442_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_442) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_442).overflow = false
    rw [c2p442_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_442) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_442).overflow = false
    rw [c2p442_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_442) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_442).overflow = false
    rw [c2p442_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_442) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_442).overflow = false
    rw [c2p442_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_442) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_442).overflow = false
    rw [c2p442_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_442) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_442).overflow = false
    rw [c2p442_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_442) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_442).overflow = false
    rw [c2p442_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_442) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_442).overflow = false
    rw [c2p442_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_442) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_442).overflow = false
    rw [c2p442_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_442) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_442).overflow = false
    rw [c2p442_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_442) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_442).overflow = false
    rw [c2p442_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_442) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_442).overflow = false
    rw [c2p442_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_442) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_442).overflow = false
    rw [c2p442_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_442) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_442).overflow = false
    rw [c2p442_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_442) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_442).overflow = false
    rw [c2p442_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_442) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_442).overflow = false
    rw [c2p442_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_442) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_442).overflow = false
    rw [c2p442_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 443. -/
def start_2_443 : Level := canon clock2 443

checkpoints c2p443 := sched2 from start_2_443

theorem period_2_443 : Period clock2 443 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_443 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p443_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_443) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_443).overflow = false
    rw [c2p443_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_443) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_443).overflow = false
    rw [c2p443_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_443) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_443).overflow = false
    rw [c2p443_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_443) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_443).overflow = false
    rw [c2p443_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_443) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_443).overflow = false
    rw [c2p443_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_443) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_443).overflow = false
    rw [c2p443_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_443) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_443).overflow = false
    rw [c2p443_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_443) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_443).overflow = false
    rw [c2p443_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_443) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_443).overflow = false
    rw [c2p443_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_443) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_443).overflow = false
    rw [c2p443_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_443) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_443).overflow = false
    rw [c2p443_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_443) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_443).overflow = false
    rw [c2p443_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_443) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_443).overflow = false
    rw [c2p443_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_443) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_443).overflow = false
    rw [c2p443_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_443) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_443).overflow = false
    rw [c2p443_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_443) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_443).overflow = false
    rw [c2p443_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_443) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_443).overflow = false
    rw [c2p443_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_443) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_443).overflow = false
    rw [c2p443_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_443) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_443).overflow = false
    rw [c2p443_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 444. -/
def start_2_444 : Level := canon clock2 444

checkpoints c2p444 := sched2 from start_2_444

theorem period_2_444 : Period clock2 444 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_444 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p444_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_444) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_444).overflow = false
    rw [c2p444_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_444) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_444).overflow = false
    rw [c2p444_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_444) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_444).overflow = false
    rw [c2p444_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_444) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_444).overflow = false
    rw [c2p444_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_444) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_444).overflow = false
    rw [c2p444_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_444) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_444).overflow = false
    rw [c2p444_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_444) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_444).overflow = false
    rw [c2p444_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_444) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_444).overflow = false
    rw [c2p444_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_444) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_444).overflow = false
    rw [c2p444_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_444) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_444).overflow = false
    rw [c2p444_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_444) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_444).overflow = false
    rw [c2p444_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_444) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_444).overflow = false
    rw [c2p444_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_444) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_444).overflow = false
    rw [c2p444_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_444) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_444).overflow = false
    rw [c2p444_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_444) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_444).overflow = false
    rw [c2p444_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_444) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_444).overflow = false
    rw [c2p444_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_444) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_444).overflow = false
    rw [c2p444_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_444) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_444).overflow = false
    rw [c2p444_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_444) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_444).overflow = false
    rw [c2p444_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 445. -/
def start_2_445 : Level := canon clock2 445

checkpoints c2p445 := sched2 from start_2_445

theorem period_2_445 : Period clock2 445 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_445 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p445_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_445) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_445).overflow = false
    rw [c2p445_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_445) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_445).overflow = false
    rw [c2p445_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_445) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_445).overflow = false
    rw [c2p445_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_445) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_445).overflow = false
    rw [c2p445_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_445) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_445).overflow = false
    rw [c2p445_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_445) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_445).overflow = false
    rw [c2p445_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_445) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_445).overflow = false
    rw [c2p445_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_445) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_445).overflow = false
    rw [c2p445_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_445) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_445).overflow = false
    rw [c2p445_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_445) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_445).overflow = false
    rw [c2p445_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_445) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_445).overflow = false
    rw [c2p445_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_445) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_445).overflow = false
    rw [c2p445_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_445) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_445).overflow = false
    rw [c2p445_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_445) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_445).overflow = false
    rw [c2p445_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_445) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_445).overflow = false
    rw [c2p445_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_445) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_445).overflow = false
    rw [c2p445_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_445) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_445).overflow = false
    rw [c2p445_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_445) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_445).overflow = false
    rw [c2p445_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_445) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_445).overflow = false
    rw [c2p445_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 446. -/
def start_2_446 : Level := canon clock2 446

checkpoints c2p446 := sched2 from start_2_446

theorem period_2_446 : Period clock2 446 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_446 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p446_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_446) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_446).overflow = false
    rw [c2p446_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_446) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_446).overflow = false
    rw [c2p446_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_446) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_446).overflow = false
    rw [c2p446_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_446) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_446).overflow = false
    rw [c2p446_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_446) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_446).overflow = false
    rw [c2p446_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_446) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_446).overflow = false
    rw [c2p446_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_446) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_446).overflow = false
    rw [c2p446_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_446) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_446).overflow = false
    rw [c2p446_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_446) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_446).overflow = false
    rw [c2p446_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_446) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_446).overflow = false
    rw [c2p446_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_446) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_446).overflow = false
    rw [c2p446_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_446) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_446).overflow = false
    rw [c2p446_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_446) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_446).overflow = false
    rw [c2p446_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_446) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_446).overflow = false
    rw [c2p446_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_446) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_446).overflow = false
    rw [c2p446_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_446) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_446).overflow = false
    rw [c2p446_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_446) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_446).overflow = false
    rw [c2p446_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_446) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_446).overflow = false
    rw [c2p446_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_446) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_446).overflow = false
    rw [c2p446_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 447. -/
def start_2_447 : Level := canon clock2 447

checkpoints c2p447 := sched2 from start_2_447

theorem period_2_447 : Period clock2 447 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_447 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p447_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_447) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_447).overflow = false
    rw [c2p447_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_447) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_447).overflow = false
    rw [c2p447_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_447) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_447).overflow = false
    rw [c2p447_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_447) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_447).overflow = false
    rw [c2p447_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_447) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_447).overflow = false
    rw [c2p447_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_447) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_447).overflow = false
    rw [c2p447_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_447) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_447).overflow = false
    rw [c2p447_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_447) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_447).overflow = false
    rw [c2p447_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_447) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_447).overflow = false
    rw [c2p447_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_447) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_447).overflow = false
    rw [c2p447_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_447) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_447).overflow = false
    rw [c2p447_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_447) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_447).overflow = false
    rw [c2p447_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_447) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_447).overflow = false
    rw [c2p447_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_447) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_447).overflow = false
    rw [c2p447_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_447) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_447).overflow = false
    rw [c2p447_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_447) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_447).overflow = false
    rw [c2p447_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_447) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_447).overflow = false
    rw [c2p447_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_447) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_447).overflow = false
    rw [c2p447_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_447) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_447).overflow = false
    rw [c2p447_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 448. -/
def start_2_448 : Level := canon clock2 448

checkpoints c2p448 := sched2 from start_2_448

theorem period_2_448 : Period clock2 448 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_448 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p448_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_448) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_448).overflow = false
    rw [c2p448_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_448) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_448).overflow = false
    rw [c2p448_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_448) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_448).overflow = false
    rw [c2p448_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_448) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_448).overflow = false
    rw [c2p448_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_448) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_448).overflow = false
    rw [c2p448_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_448) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_448).overflow = false
    rw [c2p448_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_448) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_448).overflow = false
    rw [c2p448_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_448) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_448).overflow = false
    rw [c2p448_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_448) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_448).overflow = false
    rw [c2p448_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_448) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_448).overflow = false
    rw [c2p448_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_448) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_448).overflow = false
    rw [c2p448_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_448) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_448).overflow = false
    rw [c2p448_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_448) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_448).overflow = false
    rw [c2p448_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_448) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_448).overflow = false
    rw [c2p448_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_448) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_448).overflow = false
    rw [c2p448_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_448) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_448).overflow = false
    rw [c2p448_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_448) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_448).overflow = false
    rw [c2p448_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_448) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_448).overflow = false
    rw [c2p448_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_448) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_448).overflow = false
    rw [c2p448_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 449. -/
def start_2_449 : Level := canon clock2 449

checkpoints c2p449 := sched2 from start_2_449

theorem period_2_449 : Period clock2 449 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_449 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p449_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_449) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_449).overflow = false
    rw [c2p449_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_449) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_449).overflow = false
    rw [c2p449_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_449) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_449).overflow = false
    rw [c2p449_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_449) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_449).overflow = false
    rw [c2p449_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_449) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_449).overflow = false
    rw [c2p449_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_449) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_449).overflow = false
    rw [c2p449_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_449) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_449).overflow = false
    rw [c2p449_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_449) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_449).overflow = false
    rw [c2p449_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_449) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_449).overflow = false
    rw [c2p449_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_449) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_449).overflow = false
    rw [c2p449_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_449) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_449).overflow = false
    rw [c2p449_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_449) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_449).overflow = false
    rw [c2p449_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_449) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_449).overflow = false
    rw [c2p449_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_449) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_449).overflow = false
    rw [c2p449_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_449) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_449).overflow = false
    rw [c2p449_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_449) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_449).overflow = false
    rw [c2p449_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_449) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_449).overflow = false
    rw [c2p449_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_449) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_449).overflow = false
    rw [c2p449_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_449) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_449).overflow = false
    rw [c2p449_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 450. -/
def start_2_450 : Level := canon clock2 450

checkpoints c2p450 := sched2 from start_2_450

theorem period_2_450 : Period clock2 450 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_450 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p450_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_450) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_450).overflow = false
    rw [c2p450_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_450) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_450).overflow = false
    rw [c2p450_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_450) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_450).overflow = false
    rw [c2p450_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_450) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_450).overflow = false
    rw [c2p450_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_450) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_450).overflow = false
    rw [c2p450_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_450) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_450).overflow = false
    rw [c2p450_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_450) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_450).overflow = false
    rw [c2p450_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_450) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_450).overflow = false
    rw [c2p450_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_450) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_450).overflow = false
    rw [c2p450_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_450) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_450).overflow = false
    rw [c2p450_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_450) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_450).overflow = false
    rw [c2p450_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_450) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_450).overflow = false
    rw [c2p450_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_450) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_450).overflow = false
    rw [c2p450_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_450) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_450).overflow = false
    rw [c2p450_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_450) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_450).overflow = false
    rw [c2p450_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_450) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_450).overflow = false
    rw [c2p450_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_450) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_450).overflow = false
    rw [c2p450_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_450) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_450).overflow = false
    rw [c2p450_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_450) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_450).overflow = false
    rw [c2p450_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 451. -/
def start_2_451 : Level := canon clock2 451

checkpoints c2p451 := sched2 from start_2_451

theorem period_2_451 : Period clock2 451 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_451 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p451_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_451) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_451).overflow = false
    rw [c2p451_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_451) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_451).overflow = false
    rw [c2p451_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_451) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_451).overflow = false
    rw [c2p451_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_451) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_451).overflow = false
    rw [c2p451_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_451) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_451).overflow = false
    rw [c2p451_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_451) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_451).overflow = false
    rw [c2p451_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_451) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_451).overflow = false
    rw [c2p451_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_451) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_451).overflow = false
    rw [c2p451_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_451) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_451).overflow = false
    rw [c2p451_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_451) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_451).overflow = false
    rw [c2p451_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_451) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_451).overflow = false
    rw [c2p451_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_451) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_451).overflow = false
    rw [c2p451_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_451) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_451).overflow = false
    rw [c2p451_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_451) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_451).overflow = false
    rw [c2p451_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_451) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_451).overflow = false
    rw [c2p451_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_451) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_451).overflow = false
    rw [c2p451_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_451) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_451).overflow = false
    rw [c2p451_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_451) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_451).overflow = false
    rw [c2p451_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_451) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_451).overflow = false
    rw [c2p451_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 452. -/
def start_2_452 : Level := canon clock2 452

checkpoints c2p452 := sched2 from start_2_452

theorem period_2_452 : Period clock2 452 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_452 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p452_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_452) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_452).overflow = false
    rw [c2p452_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_452) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_452).overflow = false
    rw [c2p452_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_452) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_452).overflow = false
    rw [c2p452_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_452) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_452).overflow = false
    rw [c2p452_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_452) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_452).overflow = false
    rw [c2p452_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_452) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_452).overflow = false
    rw [c2p452_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_452) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_452).overflow = false
    rw [c2p452_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_452) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_452).overflow = false
    rw [c2p452_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_452) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_452).overflow = false
    rw [c2p452_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_452) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_452).overflow = false
    rw [c2p452_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_452) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_452).overflow = false
    rw [c2p452_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_452) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_452).overflow = false
    rw [c2p452_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_452) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_452).overflow = false
    rw [c2p452_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_452) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_452).overflow = false
    rw [c2p452_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_452) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_452).overflow = false
    rw [c2p452_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_452) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_452).overflow = false
    rw [c2p452_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_452) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_452).overflow = false
    rw [c2p452_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_452) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_452).overflow = false
    rw [c2p452_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_452) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_452).overflow = false
    rw [c2p452_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 453. -/
def start_2_453 : Level := canon clock2 453

checkpoints c2p453 := sched2 from start_2_453

theorem period_2_453 : Period clock2 453 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_453 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p453_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_453) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_453).overflow = false
    rw [c2p453_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_453) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_453).overflow = false
    rw [c2p453_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_453) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_453).overflow = false
    rw [c2p453_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_453) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_453).overflow = false
    rw [c2p453_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_453) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_453).overflow = false
    rw [c2p453_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_453) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_453).overflow = false
    rw [c2p453_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_453) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_453).overflow = false
    rw [c2p453_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_453) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_453).overflow = false
    rw [c2p453_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_453) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_453).overflow = false
    rw [c2p453_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_453) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_453).overflow = false
    rw [c2p453_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_453) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_453).overflow = false
    rw [c2p453_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_453) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_453).overflow = false
    rw [c2p453_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_453) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_453).overflow = false
    rw [c2p453_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_453) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_453).overflow = false
    rw [c2p453_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_453) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_453).overflow = false
    rw [c2p453_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_453) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_453).overflow = false
    rw [c2p453_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_453) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_453).overflow = false
    rw [c2p453_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_453) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_453).overflow = false
    rw [c2p453_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_453) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_453).overflow = false
    rw [c2p453_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 454. -/
def start_2_454 : Level := canon clock2 454

checkpoints c2p454 := sched2 from start_2_454

theorem period_2_454 : Period clock2 454 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_454 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p454_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_454) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_454).overflow = false
    rw [c2p454_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_454) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_454).overflow = false
    rw [c2p454_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_454) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_454).overflow = false
    rw [c2p454_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_454) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_454).overflow = false
    rw [c2p454_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_454) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_454).overflow = false
    rw [c2p454_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_454) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_454).overflow = false
    rw [c2p454_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_454) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_454).overflow = false
    rw [c2p454_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_454) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_454).overflow = false
    rw [c2p454_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_454) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_454).overflow = false
    rw [c2p454_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_454) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_454).overflow = false
    rw [c2p454_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_454) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_454).overflow = false
    rw [c2p454_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_454) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_454).overflow = false
    rw [c2p454_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_454) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_454).overflow = false
    rw [c2p454_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_454) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_454).overflow = false
    rw [c2p454_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_454) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_454).overflow = false
    rw [c2p454_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_454) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_454).overflow = false
    rw [c2p454_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_454) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_454).overflow = false
    rw [c2p454_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_454) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_454).overflow = false
    rw [c2p454_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_454) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_454).overflow = false
    rw [c2p454_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 455. -/
def start_2_455 : Level := canon clock2 455

checkpoints c2p455 := sched2 from start_2_455

theorem period_2_455 : Period clock2 455 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_455 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p455_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_455) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_455).overflow = false
    rw [c2p455_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_455) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_455).overflow = false
    rw [c2p455_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_455) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_455).overflow = false
    rw [c2p455_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_455) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_455).overflow = false
    rw [c2p455_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_455) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_455).overflow = false
    rw [c2p455_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_455) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_455).overflow = false
    rw [c2p455_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_455) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_455).overflow = false
    rw [c2p455_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_455) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_455).overflow = false
    rw [c2p455_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_455) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_455).overflow = false
    rw [c2p455_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_455) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_455).overflow = false
    rw [c2p455_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_455) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_455).overflow = false
    rw [c2p455_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_455) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_455).overflow = false
    rw [c2p455_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_455) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_455).overflow = false
    rw [c2p455_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_455) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_455).overflow = false
    rw [c2p455_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_455) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_455).overflow = false
    rw [c2p455_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_455) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_455).overflow = false
    rw [c2p455_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_455) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_455).overflow = false
    rw [c2p455_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_455) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_455).overflow = false
    rw [c2p455_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_455) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_455).overflow = false
    rw [c2p455_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 456. -/
def start_2_456 : Level := canon clock2 456

checkpoints c2p456 := sched2 from start_2_456

theorem period_2_456 : Period clock2 456 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_456 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p456_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_456) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_456).overflow = false
    rw [c2p456_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_456) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_456).overflow = false
    rw [c2p456_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_456) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_456).overflow = false
    rw [c2p456_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_456) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_456).overflow = false
    rw [c2p456_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_456) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_456).overflow = false
    rw [c2p456_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_456) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_456).overflow = false
    rw [c2p456_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_456) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_456).overflow = false
    rw [c2p456_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_456) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_456).overflow = false
    rw [c2p456_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_456) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_456).overflow = false
    rw [c2p456_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_456) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_456).overflow = false
    rw [c2p456_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_456) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_456).overflow = false
    rw [c2p456_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_456) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_456).overflow = false
    rw [c2p456_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_456) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_456).overflow = false
    rw [c2p456_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_456) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_456).overflow = false
    rw [c2p456_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_456) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_456).overflow = false
    rw [c2p456_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_456) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_456).overflow = false
    rw [c2p456_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_456) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_456).overflow = false
    rw [c2p456_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_456) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_456).overflow = false
    rw [c2p456_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_456) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_456).overflow = false
    rw [c2p456_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 457. -/
def start_2_457 : Level := canon clock2 457

checkpoints c2p457 := sched2 from start_2_457

theorem period_2_457 : Period clock2 457 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_457 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p457_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_457) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_457).overflow = false
    rw [c2p457_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_457) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_457).overflow = false
    rw [c2p457_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_457) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_457).overflow = false
    rw [c2p457_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_457) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_457).overflow = false
    rw [c2p457_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_457) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_457).overflow = false
    rw [c2p457_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_457) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_457).overflow = false
    rw [c2p457_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_457) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_457).overflow = false
    rw [c2p457_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_457) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_457).overflow = false
    rw [c2p457_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_457) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_457).overflow = false
    rw [c2p457_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_457) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_457).overflow = false
    rw [c2p457_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_457) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_457).overflow = false
    rw [c2p457_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_457) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_457).overflow = false
    rw [c2p457_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_457) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_457).overflow = false
    rw [c2p457_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_457) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_457).overflow = false
    rw [c2p457_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_457) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_457).overflow = false
    rw [c2p457_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_457) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_457).overflow = false
    rw [c2p457_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_457) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_457).overflow = false
    rw [c2p457_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_457) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_457).overflow = false
    rw [c2p457_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_457) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_457).overflow = false
    rw [c2p457_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 458. -/
def start_2_458 : Level := canon clock2 458

checkpoints c2p458 := sched2 from start_2_458

theorem period_2_458 : Period clock2 458 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_458 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p458_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_458) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_458).overflow = false
    rw [c2p458_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_458) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_458).overflow = false
    rw [c2p458_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_458) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_458).overflow = false
    rw [c2p458_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_458) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_458).overflow = false
    rw [c2p458_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_458) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_458).overflow = false
    rw [c2p458_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_458) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_458).overflow = false
    rw [c2p458_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_458) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_458).overflow = false
    rw [c2p458_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_458) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_458).overflow = false
    rw [c2p458_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_458) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_458).overflow = false
    rw [c2p458_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_458) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_458).overflow = false
    rw [c2p458_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_458) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_458).overflow = false
    rw [c2p458_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_458) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_458).overflow = false
    rw [c2p458_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_458) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_458).overflow = false
    rw [c2p458_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_458) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_458).overflow = false
    rw [c2p458_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_458) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_458).overflow = false
    rw [c2p458_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_458) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_458).overflow = false
    rw [c2p458_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_458) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_458).overflow = false
    rw [c2p458_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_458) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_458).overflow = false
    rw [c2p458_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_458) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_458).overflow = false
    rw [c2p458_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 459. -/
def start_2_459 : Level := canon clock2 459

checkpoints c2p459 := sched2 from start_2_459

theorem period_2_459 : Period clock2 459 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_459 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p459_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_459) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_459).overflow = false
    rw [c2p459_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_459) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_459).overflow = false
    rw [c2p459_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_459) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_459).overflow = false
    rw [c2p459_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_459) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_459).overflow = false
    rw [c2p459_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_459) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_459).overflow = false
    rw [c2p459_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_459) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_459).overflow = false
    rw [c2p459_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_459) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_459).overflow = false
    rw [c2p459_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_459) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_459).overflow = false
    rw [c2p459_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_459) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_459).overflow = false
    rw [c2p459_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_459) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_459).overflow = false
    rw [c2p459_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_459) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_459).overflow = false
    rw [c2p459_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_459) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_459).overflow = false
    rw [c2p459_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_459) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_459).overflow = false
    rw [c2p459_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_459) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_459).overflow = false
    rw [c2p459_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_459) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_459).overflow = false
    rw [c2p459_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_459) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_459).overflow = false
    rw [c2p459_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_459) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_459).overflow = false
    rw [c2p459_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_459) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_459).overflow = false
    rw [c2p459_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_459) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_459).overflow = false
    rw [c2p459_run_19]
    circuit_decide

theorem periods_2_440 (j : ℕ) (h1 : 440 ≤ j) (h2 : j < 460) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_440, period_2_441, period_2_442, period_2_443, period_2_444, period_2_445,
    period_2_446, period_2_447, period_2_448, period_2_449, period_2_450, period_2_451,
    period_2_452, period_2_453, period_2_454, period_2_455, period_2_456, period_2_457,
    period_2_458, period_2_459]

assert_standard_axioms periods_2_440

end Redstone.Exhaustive.HopperClock
