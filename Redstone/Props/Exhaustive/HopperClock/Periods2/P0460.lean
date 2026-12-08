import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `460 ≤ j < 480` (`periods_2_460`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 460. -/
def start_2_460 : Level := canon clock2 460

checkpoints c2p460 := sched2 from start_2_460

theorem period_2_460 : Period clock2 460 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_460 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p460_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_460) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_460).overflow = false
    rw [c2p460_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_460) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_460).overflow = false
    rw [c2p460_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_460) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_460).overflow = false
    rw [c2p460_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_460) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_460).overflow = false
    rw [c2p460_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_460) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_460).overflow = false
    rw [c2p460_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_460) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_460).overflow = false
    rw [c2p460_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_460) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_460).overflow = false
    rw [c2p460_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_460) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_460).overflow = false
    rw [c2p460_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_460) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_460).overflow = false
    rw [c2p460_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_460) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_460).overflow = false
    rw [c2p460_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_460) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_460).overflow = false
    rw [c2p460_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_460) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_460).overflow = false
    rw [c2p460_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_460) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_460).overflow = false
    rw [c2p460_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_460) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_460).overflow = false
    rw [c2p460_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_460) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_460).overflow = false
    rw [c2p460_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_460) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_460).overflow = false
    rw [c2p460_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_460) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_460).overflow = false
    rw [c2p460_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_460) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_460).overflow = false
    rw [c2p460_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_460) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_460).overflow = false
    rw [c2p460_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 461. -/
def start_2_461 : Level := canon clock2 461

checkpoints c2p461 := sched2 from start_2_461

theorem period_2_461 : Period clock2 461 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_461 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p461_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_461) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_461).overflow = false
    rw [c2p461_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_461) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_461).overflow = false
    rw [c2p461_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_461) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_461).overflow = false
    rw [c2p461_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_461) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_461).overflow = false
    rw [c2p461_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_461) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_461).overflow = false
    rw [c2p461_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_461) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_461).overflow = false
    rw [c2p461_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_461) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_461).overflow = false
    rw [c2p461_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_461) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_461).overflow = false
    rw [c2p461_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_461) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_461).overflow = false
    rw [c2p461_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_461) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_461).overflow = false
    rw [c2p461_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_461) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_461).overflow = false
    rw [c2p461_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_461) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_461).overflow = false
    rw [c2p461_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_461) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_461).overflow = false
    rw [c2p461_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_461) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_461).overflow = false
    rw [c2p461_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_461) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_461).overflow = false
    rw [c2p461_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_461) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_461).overflow = false
    rw [c2p461_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_461) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_461).overflow = false
    rw [c2p461_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_461) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_461).overflow = false
    rw [c2p461_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_461) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_461).overflow = false
    rw [c2p461_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 462. -/
def start_2_462 : Level := canon clock2 462

checkpoints c2p462 := sched2 from start_2_462

theorem period_2_462 : Period clock2 462 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_462 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p462_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_462) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_462).overflow = false
    rw [c2p462_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_462) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_462).overflow = false
    rw [c2p462_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_462) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_462).overflow = false
    rw [c2p462_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_462) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_462).overflow = false
    rw [c2p462_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_462) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_462).overflow = false
    rw [c2p462_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_462) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_462).overflow = false
    rw [c2p462_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_462) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_462).overflow = false
    rw [c2p462_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_462) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_462).overflow = false
    rw [c2p462_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_462) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_462).overflow = false
    rw [c2p462_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_462) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_462).overflow = false
    rw [c2p462_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_462) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_462).overflow = false
    rw [c2p462_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_462) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_462).overflow = false
    rw [c2p462_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_462) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_462).overflow = false
    rw [c2p462_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_462) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_462).overflow = false
    rw [c2p462_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_462) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_462).overflow = false
    rw [c2p462_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_462) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_462).overflow = false
    rw [c2p462_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_462) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_462).overflow = false
    rw [c2p462_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_462) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_462).overflow = false
    rw [c2p462_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_462) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_462).overflow = false
    rw [c2p462_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 463. -/
def start_2_463 : Level := canon clock2 463

checkpoints c2p463 := sched2 from start_2_463

theorem period_2_463 : Period clock2 463 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_463 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p463_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_463) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_463).overflow = false
    rw [c2p463_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_463) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_463).overflow = false
    rw [c2p463_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_463) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_463).overflow = false
    rw [c2p463_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_463) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_463).overflow = false
    rw [c2p463_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_463) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_463).overflow = false
    rw [c2p463_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_463) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_463).overflow = false
    rw [c2p463_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_463) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_463).overflow = false
    rw [c2p463_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_463) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_463).overflow = false
    rw [c2p463_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_463) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_463).overflow = false
    rw [c2p463_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_463) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_463).overflow = false
    rw [c2p463_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_463) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_463).overflow = false
    rw [c2p463_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_463) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_463).overflow = false
    rw [c2p463_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_463) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_463).overflow = false
    rw [c2p463_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_463) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_463).overflow = false
    rw [c2p463_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_463) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_463).overflow = false
    rw [c2p463_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_463) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_463).overflow = false
    rw [c2p463_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_463) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_463).overflow = false
    rw [c2p463_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_463) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_463).overflow = false
    rw [c2p463_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_463) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_463).overflow = false
    rw [c2p463_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 464. -/
def start_2_464 : Level := canon clock2 464

checkpoints c2p464 := sched2 from start_2_464

theorem period_2_464 : Period clock2 464 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_464 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p464_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_464) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_464).overflow = false
    rw [c2p464_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_464) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_464).overflow = false
    rw [c2p464_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_464) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_464).overflow = false
    rw [c2p464_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_464) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_464).overflow = false
    rw [c2p464_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_464) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_464).overflow = false
    rw [c2p464_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_464) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_464).overflow = false
    rw [c2p464_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_464) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_464).overflow = false
    rw [c2p464_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_464) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_464).overflow = false
    rw [c2p464_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_464) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_464).overflow = false
    rw [c2p464_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_464) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_464).overflow = false
    rw [c2p464_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_464) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_464).overflow = false
    rw [c2p464_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_464) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_464).overflow = false
    rw [c2p464_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_464) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_464).overflow = false
    rw [c2p464_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_464) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_464).overflow = false
    rw [c2p464_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_464) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_464).overflow = false
    rw [c2p464_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_464) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_464).overflow = false
    rw [c2p464_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_464) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_464).overflow = false
    rw [c2p464_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_464) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_464).overflow = false
    rw [c2p464_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_464) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_464).overflow = false
    rw [c2p464_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 465. -/
def start_2_465 : Level := canon clock2 465

checkpoints c2p465 := sched2 from start_2_465

theorem period_2_465 : Period clock2 465 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_465 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p465_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_465) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_465).overflow = false
    rw [c2p465_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_465) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_465).overflow = false
    rw [c2p465_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_465) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_465).overflow = false
    rw [c2p465_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_465) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_465).overflow = false
    rw [c2p465_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_465) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_465).overflow = false
    rw [c2p465_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_465) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_465).overflow = false
    rw [c2p465_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_465) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_465).overflow = false
    rw [c2p465_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_465) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_465).overflow = false
    rw [c2p465_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_465) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_465).overflow = false
    rw [c2p465_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_465) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_465).overflow = false
    rw [c2p465_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_465) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_465).overflow = false
    rw [c2p465_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_465) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_465).overflow = false
    rw [c2p465_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_465) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_465).overflow = false
    rw [c2p465_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_465) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_465).overflow = false
    rw [c2p465_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_465) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_465).overflow = false
    rw [c2p465_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_465) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_465).overflow = false
    rw [c2p465_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_465) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_465).overflow = false
    rw [c2p465_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_465) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_465).overflow = false
    rw [c2p465_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_465) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_465).overflow = false
    rw [c2p465_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 466. -/
def start_2_466 : Level := canon clock2 466

checkpoints c2p466 := sched2 from start_2_466

theorem period_2_466 : Period clock2 466 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_466 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p466_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_466) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_466).overflow = false
    rw [c2p466_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_466) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_466).overflow = false
    rw [c2p466_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_466) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_466).overflow = false
    rw [c2p466_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_466) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_466).overflow = false
    rw [c2p466_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_466) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_466).overflow = false
    rw [c2p466_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_466) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_466).overflow = false
    rw [c2p466_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_466) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_466).overflow = false
    rw [c2p466_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_466) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_466).overflow = false
    rw [c2p466_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_466) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_466).overflow = false
    rw [c2p466_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_466) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_466).overflow = false
    rw [c2p466_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_466) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_466).overflow = false
    rw [c2p466_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_466) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_466).overflow = false
    rw [c2p466_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_466) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_466).overflow = false
    rw [c2p466_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_466) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_466).overflow = false
    rw [c2p466_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_466) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_466).overflow = false
    rw [c2p466_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_466) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_466).overflow = false
    rw [c2p466_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_466) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_466).overflow = false
    rw [c2p466_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_466) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_466).overflow = false
    rw [c2p466_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_466) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_466).overflow = false
    rw [c2p466_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 467. -/
def start_2_467 : Level := canon clock2 467

checkpoints c2p467 := sched2 from start_2_467

theorem period_2_467 : Period clock2 467 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_467 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p467_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_467) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_467).overflow = false
    rw [c2p467_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_467) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_467).overflow = false
    rw [c2p467_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_467) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_467).overflow = false
    rw [c2p467_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_467) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_467).overflow = false
    rw [c2p467_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_467) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_467).overflow = false
    rw [c2p467_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_467) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_467).overflow = false
    rw [c2p467_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_467) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_467).overflow = false
    rw [c2p467_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_467) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_467).overflow = false
    rw [c2p467_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_467) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_467).overflow = false
    rw [c2p467_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_467) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_467).overflow = false
    rw [c2p467_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_467) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_467).overflow = false
    rw [c2p467_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_467) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_467).overflow = false
    rw [c2p467_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_467) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_467).overflow = false
    rw [c2p467_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_467) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_467).overflow = false
    rw [c2p467_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_467) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_467).overflow = false
    rw [c2p467_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_467) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_467).overflow = false
    rw [c2p467_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_467) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_467).overflow = false
    rw [c2p467_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_467) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_467).overflow = false
    rw [c2p467_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_467) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_467).overflow = false
    rw [c2p467_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 468. -/
def start_2_468 : Level := canon clock2 468

checkpoints c2p468 := sched2 from start_2_468

theorem period_2_468 : Period clock2 468 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_468 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p468_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_468) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_468).overflow = false
    rw [c2p468_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_468) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_468).overflow = false
    rw [c2p468_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_468) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_468).overflow = false
    rw [c2p468_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_468) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_468).overflow = false
    rw [c2p468_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_468) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_468).overflow = false
    rw [c2p468_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_468) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_468).overflow = false
    rw [c2p468_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_468) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_468).overflow = false
    rw [c2p468_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_468) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_468).overflow = false
    rw [c2p468_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_468) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_468).overflow = false
    rw [c2p468_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_468) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_468).overflow = false
    rw [c2p468_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_468) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_468).overflow = false
    rw [c2p468_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_468) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_468).overflow = false
    rw [c2p468_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_468) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_468).overflow = false
    rw [c2p468_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_468) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_468).overflow = false
    rw [c2p468_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_468) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_468).overflow = false
    rw [c2p468_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_468) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_468).overflow = false
    rw [c2p468_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_468) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_468).overflow = false
    rw [c2p468_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_468) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_468).overflow = false
    rw [c2p468_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_468) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_468).overflow = false
    rw [c2p468_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 469. -/
def start_2_469 : Level := canon clock2 469

checkpoints c2p469 := sched2 from start_2_469

theorem period_2_469 : Period clock2 469 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_469 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p469_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_469) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_469).overflow = false
    rw [c2p469_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_469) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_469).overflow = false
    rw [c2p469_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_469) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_469).overflow = false
    rw [c2p469_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_469) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_469).overflow = false
    rw [c2p469_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_469) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_469).overflow = false
    rw [c2p469_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_469) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_469).overflow = false
    rw [c2p469_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_469) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_469).overflow = false
    rw [c2p469_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_469) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_469).overflow = false
    rw [c2p469_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_469) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_469).overflow = false
    rw [c2p469_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_469) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_469).overflow = false
    rw [c2p469_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_469) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_469).overflow = false
    rw [c2p469_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_469) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_469).overflow = false
    rw [c2p469_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_469) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_469).overflow = false
    rw [c2p469_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_469) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_469).overflow = false
    rw [c2p469_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_469) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_469).overflow = false
    rw [c2p469_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_469) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_469).overflow = false
    rw [c2p469_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_469) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_469).overflow = false
    rw [c2p469_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_469) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_469).overflow = false
    rw [c2p469_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_469) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_469).overflow = false
    rw [c2p469_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 470. -/
def start_2_470 : Level := canon clock2 470

checkpoints c2p470 := sched2 from start_2_470

theorem period_2_470 : Period clock2 470 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_470 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p470_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_470) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_470).overflow = false
    rw [c2p470_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_470) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_470).overflow = false
    rw [c2p470_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_470) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_470).overflow = false
    rw [c2p470_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_470) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_470).overflow = false
    rw [c2p470_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_470) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_470).overflow = false
    rw [c2p470_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_470) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_470).overflow = false
    rw [c2p470_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_470) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_470).overflow = false
    rw [c2p470_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_470) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_470).overflow = false
    rw [c2p470_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_470) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_470).overflow = false
    rw [c2p470_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_470) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_470).overflow = false
    rw [c2p470_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_470) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_470).overflow = false
    rw [c2p470_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_470) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_470).overflow = false
    rw [c2p470_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_470) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_470).overflow = false
    rw [c2p470_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_470) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_470).overflow = false
    rw [c2p470_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_470) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_470).overflow = false
    rw [c2p470_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_470) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_470).overflow = false
    rw [c2p470_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_470) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_470).overflow = false
    rw [c2p470_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_470) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_470).overflow = false
    rw [c2p470_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_470) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_470).overflow = false
    rw [c2p470_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 471. -/
def start_2_471 : Level := canon clock2 471

checkpoints c2p471 := sched2 from start_2_471

theorem period_2_471 : Period clock2 471 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_471 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p471_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_471) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_471).overflow = false
    rw [c2p471_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_471) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_471).overflow = false
    rw [c2p471_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_471) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_471).overflow = false
    rw [c2p471_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_471) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_471).overflow = false
    rw [c2p471_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_471) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_471).overflow = false
    rw [c2p471_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_471) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_471).overflow = false
    rw [c2p471_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_471) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_471).overflow = false
    rw [c2p471_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_471) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_471).overflow = false
    rw [c2p471_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_471) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_471).overflow = false
    rw [c2p471_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_471) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_471).overflow = false
    rw [c2p471_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_471) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_471).overflow = false
    rw [c2p471_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_471) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_471).overflow = false
    rw [c2p471_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_471) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_471).overflow = false
    rw [c2p471_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_471) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_471).overflow = false
    rw [c2p471_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_471) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_471).overflow = false
    rw [c2p471_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_471) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_471).overflow = false
    rw [c2p471_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_471) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_471).overflow = false
    rw [c2p471_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_471) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_471).overflow = false
    rw [c2p471_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_471) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_471).overflow = false
    rw [c2p471_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 472. -/
def start_2_472 : Level := canon clock2 472

checkpoints c2p472 := sched2 from start_2_472

theorem period_2_472 : Period clock2 472 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_472 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p472_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_472) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_472).overflow = false
    rw [c2p472_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_472) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_472).overflow = false
    rw [c2p472_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_472) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_472).overflow = false
    rw [c2p472_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_472) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_472).overflow = false
    rw [c2p472_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_472) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_472).overflow = false
    rw [c2p472_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_472) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_472).overflow = false
    rw [c2p472_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_472) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_472).overflow = false
    rw [c2p472_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_472) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_472).overflow = false
    rw [c2p472_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_472) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_472).overflow = false
    rw [c2p472_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_472) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_472).overflow = false
    rw [c2p472_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_472) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_472).overflow = false
    rw [c2p472_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_472) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_472).overflow = false
    rw [c2p472_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_472) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_472).overflow = false
    rw [c2p472_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_472) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_472).overflow = false
    rw [c2p472_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_472) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_472).overflow = false
    rw [c2p472_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_472) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_472).overflow = false
    rw [c2p472_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_472) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_472).overflow = false
    rw [c2p472_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_472) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_472).overflow = false
    rw [c2p472_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_472) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_472).overflow = false
    rw [c2p472_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 473. -/
def start_2_473 : Level := canon clock2 473

checkpoints c2p473 := sched2 from start_2_473

theorem period_2_473 : Period clock2 473 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_473 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p473_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_473) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_473).overflow = false
    rw [c2p473_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_473) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_473).overflow = false
    rw [c2p473_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_473) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_473).overflow = false
    rw [c2p473_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_473) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_473).overflow = false
    rw [c2p473_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_473) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_473).overflow = false
    rw [c2p473_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_473) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_473).overflow = false
    rw [c2p473_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_473) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_473).overflow = false
    rw [c2p473_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_473) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_473).overflow = false
    rw [c2p473_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_473) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_473).overflow = false
    rw [c2p473_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_473) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_473).overflow = false
    rw [c2p473_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_473) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_473).overflow = false
    rw [c2p473_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_473) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_473).overflow = false
    rw [c2p473_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_473) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_473).overflow = false
    rw [c2p473_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_473) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_473).overflow = false
    rw [c2p473_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_473) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_473).overflow = false
    rw [c2p473_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_473) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_473).overflow = false
    rw [c2p473_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_473) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_473).overflow = false
    rw [c2p473_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_473) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_473).overflow = false
    rw [c2p473_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_473) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_473).overflow = false
    rw [c2p473_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 474. -/
def start_2_474 : Level := canon clock2 474

checkpoints c2p474 := sched2 from start_2_474

theorem period_2_474 : Period clock2 474 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_474 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p474_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_474) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_474).overflow = false
    rw [c2p474_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_474) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_474).overflow = false
    rw [c2p474_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_474) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_474).overflow = false
    rw [c2p474_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_474) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_474).overflow = false
    rw [c2p474_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_474) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_474).overflow = false
    rw [c2p474_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_474) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_474).overflow = false
    rw [c2p474_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_474) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_474).overflow = false
    rw [c2p474_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_474) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_474).overflow = false
    rw [c2p474_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_474) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_474).overflow = false
    rw [c2p474_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_474) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_474).overflow = false
    rw [c2p474_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_474) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_474).overflow = false
    rw [c2p474_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_474) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_474).overflow = false
    rw [c2p474_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_474) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_474).overflow = false
    rw [c2p474_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_474) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_474).overflow = false
    rw [c2p474_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_474) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_474).overflow = false
    rw [c2p474_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_474) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_474).overflow = false
    rw [c2p474_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_474) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_474).overflow = false
    rw [c2p474_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_474) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_474).overflow = false
    rw [c2p474_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_474) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_474).overflow = false
    rw [c2p474_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 475. -/
def start_2_475 : Level := canon clock2 475

checkpoints c2p475 := sched2 from start_2_475

theorem period_2_475 : Period clock2 475 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_475 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p475_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_475) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_475).overflow = false
    rw [c2p475_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_475) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_475).overflow = false
    rw [c2p475_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_475) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_475).overflow = false
    rw [c2p475_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_475) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_475).overflow = false
    rw [c2p475_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_475) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_475).overflow = false
    rw [c2p475_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_475) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_475).overflow = false
    rw [c2p475_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_475) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_475).overflow = false
    rw [c2p475_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_475) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_475).overflow = false
    rw [c2p475_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_475) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_475).overflow = false
    rw [c2p475_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_475) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_475).overflow = false
    rw [c2p475_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_475) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_475).overflow = false
    rw [c2p475_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_475) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_475).overflow = false
    rw [c2p475_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_475) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_475).overflow = false
    rw [c2p475_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_475) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_475).overflow = false
    rw [c2p475_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_475) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_475).overflow = false
    rw [c2p475_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_475) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_475).overflow = false
    rw [c2p475_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_475) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_475).overflow = false
    rw [c2p475_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_475) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_475).overflow = false
    rw [c2p475_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_475) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_475).overflow = false
    rw [c2p475_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 476. -/
def start_2_476 : Level := canon clock2 476

checkpoints c2p476 := sched2 from start_2_476

theorem period_2_476 : Period clock2 476 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_476 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p476_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_476) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_476).overflow = false
    rw [c2p476_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_476) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_476).overflow = false
    rw [c2p476_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_476) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_476).overflow = false
    rw [c2p476_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_476) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_476).overflow = false
    rw [c2p476_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_476) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_476).overflow = false
    rw [c2p476_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_476) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_476).overflow = false
    rw [c2p476_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_476) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_476).overflow = false
    rw [c2p476_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_476) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_476).overflow = false
    rw [c2p476_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_476) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_476).overflow = false
    rw [c2p476_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_476) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_476).overflow = false
    rw [c2p476_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_476) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_476).overflow = false
    rw [c2p476_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_476) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_476).overflow = false
    rw [c2p476_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_476) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_476).overflow = false
    rw [c2p476_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_476) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_476).overflow = false
    rw [c2p476_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_476) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_476).overflow = false
    rw [c2p476_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_476) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_476).overflow = false
    rw [c2p476_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_476) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_476).overflow = false
    rw [c2p476_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_476) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_476).overflow = false
    rw [c2p476_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_476) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_476).overflow = false
    rw [c2p476_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 477. -/
def start_2_477 : Level := canon clock2 477

checkpoints c2p477 := sched2 from start_2_477

theorem period_2_477 : Period clock2 477 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_477 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p477_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_477) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_477).overflow = false
    rw [c2p477_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_477) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_477).overflow = false
    rw [c2p477_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_477) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_477).overflow = false
    rw [c2p477_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_477) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_477).overflow = false
    rw [c2p477_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_477) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_477).overflow = false
    rw [c2p477_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_477) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_477).overflow = false
    rw [c2p477_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_477) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_477).overflow = false
    rw [c2p477_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_477) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_477).overflow = false
    rw [c2p477_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_477) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_477).overflow = false
    rw [c2p477_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_477) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_477).overflow = false
    rw [c2p477_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_477) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_477).overflow = false
    rw [c2p477_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_477) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_477).overflow = false
    rw [c2p477_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_477) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_477).overflow = false
    rw [c2p477_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_477) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_477).overflow = false
    rw [c2p477_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_477) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_477).overflow = false
    rw [c2p477_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_477) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_477).overflow = false
    rw [c2p477_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_477) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_477).overflow = false
    rw [c2p477_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_477) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_477).overflow = false
    rw [c2p477_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_477) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_477).overflow = false
    rw [c2p477_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 478. -/
def start_2_478 : Level := canon clock2 478

checkpoints c2p478 := sched2 from start_2_478

theorem period_2_478 : Period clock2 478 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_478 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p478_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_478) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_478).overflow = false
    rw [c2p478_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_478) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_478).overflow = false
    rw [c2p478_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_478) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_478).overflow = false
    rw [c2p478_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_478) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_478).overflow = false
    rw [c2p478_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_478) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_478).overflow = false
    rw [c2p478_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_478) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_478).overflow = false
    rw [c2p478_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_478) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_478).overflow = false
    rw [c2p478_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_478) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_478).overflow = false
    rw [c2p478_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_478) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_478).overflow = false
    rw [c2p478_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_478) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_478).overflow = false
    rw [c2p478_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_478) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_478).overflow = false
    rw [c2p478_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_478) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_478).overflow = false
    rw [c2p478_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_478) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_478).overflow = false
    rw [c2p478_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_478) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_478).overflow = false
    rw [c2p478_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_478) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_478).overflow = false
    rw [c2p478_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_478) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_478).overflow = false
    rw [c2p478_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_478) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_478).overflow = false
    rw [c2p478_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_478) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_478).overflow = false
    rw [c2p478_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_478) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_478).overflow = false
    rw [c2p478_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 479. -/
def start_2_479 : Level := canon clock2 479

checkpoints c2p479 := sched2 from start_2_479

theorem period_2_479 : Period clock2 479 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_479 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p479_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_479) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_479).overflow = false
    rw [c2p479_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_479) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_479).overflow = false
    rw [c2p479_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_479) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_479).overflow = false
    rw [c2p479_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_479) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_479).overflow = false
    rw [c2p479_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_479) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_479).overflow = false
    rw [c2p479_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_479) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_479).overflow = false
    rw [c2p479_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_479) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_479).overflow = false
    rw [c2p479_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_479) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_479).overflow = false
    rw [c2p479_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_479) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_479).overflow = false
    rw [c2p479_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_479) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_479).overflow = false
    rw [c2p479_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_479) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_479).overflow = false
    rw [c2p479_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_479) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_479).overflow = false
    rw [c2p479_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_479) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_479).overflow = false
    rw [c2p479_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_479) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_479).overflow = false
    rw [c2p479_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_479) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_479).overflow = false
    rw [c2p479_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_479) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_479).overflow = false
    rw [c2p479_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_479) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_479).overflow = false
    rw [c2p479_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_479) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_479).overflow = false
    rw [c2p479_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_479) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_479).overflow = false
    rw [c2p479_run_19]
    circuit_decide

theorem periods_2_460 (j : ℕ) (h1 : 460 ≤ j) (h2 : j < 480) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_460, period_2_461, period_2_462, period_2_463, period_2_464, period_2_465,
    period_2_466, period_2_467, period_2_468, period_2_469, period_2_470, period_2_471,
    period_2_472, period_2_473, period_2_474, period_2_475, period_2_476, period_2_477,
    period_2_478, period_2_479]

assert_standard_axioms periods_2_460

end Redstone.Exhaustive.HopperClock
