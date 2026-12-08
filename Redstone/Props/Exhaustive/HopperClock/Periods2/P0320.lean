import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `320 ≤ j < 340` (`periods_2_320`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 320. -/
def start_2_320 : Level := canon clock2 320

checkpoints c2p320 := sched2 from start_2_320

theorem period_2_320 : Period clock2 320 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_320 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p320_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_320) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_320).overflow = false
    rw [c2p320_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_320) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_320).overflow = false
    rw [c2p320_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_320) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_320).overflow = false
    rw [c2p320_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_320) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_320).overflow = false
    rw [c2p320_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_320) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_320).overflow = false
    rw [c2p320_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_320) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_320).overflow = false
    rw [c2p320_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_320) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_320).overflow = false
    rw [c2p320_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_320) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_320).overflow = false
    rw [c2p320_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_320) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_320).overflow = false
    rw [c2p320_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_320) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_320).overflow = false
    rw [c2p320_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_320) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_320).overflow = false
    rw [c2p320_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_320) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_320).overflow = false
    rw [c2p320_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_320) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_320).overflow = false
    rw [c2p320_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_320) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_320).overflow = false
    rw [c2p320_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_320) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_320).overflow = false
    rw [c2p320_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_320) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_320).overflow = false
    rw [c2p320_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_320) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_320).overflow = false
    rw [c2p320_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_320) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_320).overflow = false
    rw [c2p320_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_320) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_320).overflow = false
    rw [c2p320_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 321. -/
def start_2_321 : Level := canon clock2 321

checkpoints c2p321 := sched2 from start_2_321

theorem period_2_321 : Period clock2 321 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_321 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p321_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_321) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_321).overflow = false
    rw [c2p321_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_321) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_321).overflow = false
    rw [c2p321_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_321) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_321).overflow = false
    rw [c2p321_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_321) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_321).overflow = false
    rw [c2p321_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_321) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_321).overflow = false
    rw [c2p321_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_321) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_321).overflow = false
    rw [c2p321_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_321) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_321).overflow = false
    rw [c2p321_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_321) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_321).overflow = false
    rw [c2p321_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_321) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_321).overflow = false
    rw [c2p321_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_321) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_321).overflow = false
    rw [c2p321_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_321) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_321).overflow = false
    rw [c2p321_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_321) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_321).overflow = false
    rw [c2p321_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_321) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_321).overflow = false
    rw [c2p321_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_321) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_321).overflow = false
    rw [c2p321_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_321) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_321).overflow = false
    rw [c2p321_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_321) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_321).overflow = false
    rw [c2p321_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_321) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_321).overflow = false
    rw [c2p321_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_321) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_321).overflow = false
    rw [c2p321_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_321) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_321).overflow = false
    rw [c2p321_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 322. -/
def start_2_322 : Level := canon clock2 322

checkpoints c2p322 := sched2 from start_2_322

theorem period_2_322 : Period clock2 322 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_322 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p322_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_322) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_322).overflow = false
    rw [c2p322_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_322) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_322).overflow = false
    rw [c2p322_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_322) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_322).overflow = false
    rw [c2p322_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_322) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_322).overflow = false
    rw [c2p322_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_322) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_322).overflow = false
    rw [c2p322_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_322) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_322).overflow = false
    rw [c2p322_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_322) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_322).overflow = false
    rw [c2p322_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_322) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_322).overflow = false
    rw [c2p322_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_322) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_322).overflow = false
    rw [c2p322_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_322) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_322).overflow = false
    rw [c2p322_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_322) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_322).overflow = false
    rw [c2p322_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_322) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_322).overflow = false
    rw [c2p322_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_322) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_322).overflow = false
    rw [c2p322_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_322) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_322).overflow = false
    rw [c2p322_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_322) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_322).overflow = false
    rw [c2p322_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_322) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_322).overflow = false
    rw [c2p322_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_322) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_322).overflow = false
    rw [c2p322_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_322) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_322).overflow = false
    rw [c2p322_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_322) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_322).overflow = false
    rw [c2p322_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 323. -/
def start_2_323 : Level := canon clock2 323

checkpoints c2p323 := sched2 from start_2_323

theorem period_2_323 : Period clock2 323 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_323 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p323_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_323) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_323).overflow = false
    rw [c2p323_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_323) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_323).overflow = false
    rw [c2p323_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_323) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_323).overflow = false
    rw [c2p323_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_323) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_323).overflow = false
    rw [c2p323_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_323) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_323).overflow = false
    rw [c2p323_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_323) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_323).overflow = false
    rw [c2p323_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_323) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_323).overflow = false
    rw [c2p323_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_323) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_323).overflow = false
    rw [c2p323_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_323) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_323).overflow = false
    rw [c2p323_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_323) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_323).overflow = false
    rw [c2p323_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_323) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_323).overflow = false
    rw [c2p323_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_323) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_323).overflow = false
    rw [c2p323_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_323) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_323).overflow = false
    rw [c2p323_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_323) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_323).overflow = false
    rw [c2p323_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_323) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_323).overflow = false
    rw [c2p323_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_323) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_323).overflow = false
    rw [c2p323_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_323) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_323).overflow = false
    rw [c2p323_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_323) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_323).overflow = false
    rw [c2p323_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_323) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_323).overflow = false
    rw [c2p323_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 324. -/
def start_2_324 : Level := canon clock2 324

checkpoints c2p324 := sched2 from start_2_324

theorem period_2_324 : Period clock2 324 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_324 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p324_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_324) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_324).overflow = false
    rw [c2p324_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_324) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_324).overflow = false
    rw [c2p324_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_324) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_324).overflow = false
    rw [c2p324_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_324) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_324).overflow = false
    rw [c2p324_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_324) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_324).overflow = false
    rw [c2p324_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_324) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_324).overflow = false
    rw [c2p324_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_324) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_324).overflow = false
    rw [c2p324_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_324) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_324).overflow = false
    rw [c2p324_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_324) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_324).overflow = false
    rw [c2p324_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_324) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_324).overflow = false
    rw [c2p324_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_324) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_324).overflow = false
    rw [c2p324_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_324) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_324).overflow = false
    rw [c2p324_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_324) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_324).overflow = false
    rw [c2p324_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_324) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_324).overflow = false
    rw [c2p324_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_324) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_324).overflow = false
    rw [c2p324_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_324) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_324).overflow = false
    rw [c2p324_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_324) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_324).overflow = false
    rw [c2p324_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_324) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_324).overflow = false
    rw [c2p324_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_324) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_324).overflow = false
    rw [c2p324_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 325. -/
def start_2_325 : Level := canon clock2 325

checkpoints c2p325 := sched2 from start_2_325

theorem period_2_325 : Period clock2 325 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_325 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p325_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_325) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_325).overflow = false
    rw [c2p325_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_325) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_325).overflow = false
    rw [c2p325_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_325) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_325).overflow = false
    rw [c2p325_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_325) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_325).overflow = false
    rw [c2p325_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_325) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_325).overflow = false
    rw [c2p325_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_325) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_325).overflow = false
    rw [c2p325_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_325) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_325).overflow = false
    rw [c2p325_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_325) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_325).overflow = false
    rw [c2p325_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_325) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_325).overflow = false
    rw [c2p325_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_325) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_325).overflow = false
    rw [c2p325_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_325) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_325).overflow = false
    rw [c2p325_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_325) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_325).overflow = false
    rw [c2p325_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_325) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_325).overflow = false
    rw [c2p325_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_325) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_325).overflow = false
    rw [c2p325_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_325) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_325).overflow = false
    rw [c2p325_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_325) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_325).overflow = false
    rw [c2p325_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_325) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_325).overflow = false
    rw [c2p325_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_325) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_325).overflow = false
    rw [c2p325_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_325) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_325).overflow = false
    rw [c2p325_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 326. -/
def start_2_326 : Level := canon clock2 326

checkpoints c2p326 := sched2 from start_2_326

theorem period_2_326 : Period clock2 326 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_326 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p326_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_326) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_326).overflow = false
    rw [c2p326_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_326) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_326).overflow = false
    rw [c2p326_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_326) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_326).overflow = false
    rw [c2p326_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_326) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_326).overflow = false
    rw [c2p326_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_326) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_326).overflow = false
    rw [c2p326_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_326) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_326).overflow = false
    rw [c2p326_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_326) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_326).overflow = false
    rw [c2p326_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_326) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_326).overflow = false
    rw [c2p326_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_326) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_326).overflow = false
    rw [c2p326_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_326) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_326).overflow = false
    rw [c2p326_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_326) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_326).overflow = false
    rw [c2p326_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_326) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_326).overflow = false
    rw [c2p326_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_326) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_326).overflow = false
    rw [c2p326_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_326) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_326).overflow = false
    rw [c2p326_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_326) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_326).overflow = false
    rw [c2p326_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_326) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_326).overflow = false
    rw [c2p326_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_326) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_326).overflow = false
    rw [c2p326_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_326) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_326).overflow = false
    rw [c2p326_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_326) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_326).overflow = false
    rw [c2p326_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 327. -/
def start_2_327 : Level := canon clock2 327

checkpoints c2p327 := sched2 from start_2_327

theorem period_2_327 : Period clock2 327 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_327 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p327_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_327) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_327).overflow = false
    rw [c2p327_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_327) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_327).overflow = false
    rw [c2p327_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_327) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_327).overflow = false
    rw [c2p327_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_327) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_327).overflow = false
    rw [c2p327_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_327) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_327).overflow = false
    rw [c2p327_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_327) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_327).overflow = false
    rw [c2p327_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_327) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_327).overflow = false
    rw [c2p327_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_327) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_327).overflow = false
    rw [c2p327_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_327) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_327).overflow = false
    rw [c2p327_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_327) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_327).overflow = false
    rw [c2p327_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_327) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_327).overflow = false
    rw [c2p327_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_327) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_327).overflow = false
    rw [c2p327_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_327) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_327).overflow = false
    rw [c2p327_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_327) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_327).overflow = false
    rw [c2p327_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_327) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_327).overflow = false
    rw [c2p327_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_327) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_327).overflow = false
    rw [c2p327_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_327) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_327).overflow = false
    rw [c2p327_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_327) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_327).overflow = false
    rw [c2p327_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_327) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_327).overflow = false
    rw [c2p327_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 328. -/
def start_2_328 : Level := canon clock2 328

checkpoints c2p328 := sched2 from start_2_328

theorem period_2_328 : Period clock2 328 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_328 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p328_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_328) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_328).overflow = false
    rw [c2p328_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_328) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_328).overflow = false
    rw [c2p328_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_328) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_328).overflow = false
    rw [c2p328_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_328) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_328).overflow = false
    rw [c2p328_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_328) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_328).overflow = false
    rw [c2p328_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_328) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_328).overflow = false
    rw [c2p328_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_328) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_328).overflow = false
    rw [c2p328_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_328) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_328).overflow = false
    rw [c2p328_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_328) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_328).overflow = false
    rw [c2p328_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_328) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_328).overflow = false
    rw [c2p328_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_328) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_328).overflow = false
    rw [c2p328_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_328) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_328).overflow = false
    rw [c2p328_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_328) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_328).overflow = false
    rw [c2p328_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_328) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_328).overflow = false
    rw [c2p328_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_328) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_328).overflow = false
    rw [c2p328_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_328) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_328).overflow = false
    rw [c2p328_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_328) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_328).overflow = false
    rw [c2p328_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_328) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_328).overflow = false
    rw [c2p328_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_328) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_328).overflow = false
    rw [c2p328_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 329. -/
def start_2_329 : Level := canon clock2 329

checkpoints c2p329 := sched2 from start_2_329

theorem period_2_329 : Period clock2 329 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_329 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p329_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_329) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_329).overflow = false
    rw [c2p329_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_329) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_329).overflow = false
    rw [c2p329_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_329) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_329).overflow = false
    rw [c2p329_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_329) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_329).overflow = false
    rw [c2p329_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_329) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_329).overflow = false
    rw [c2p329_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_329) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_329).overflow = false
    rw [c2p329_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_329) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_329).overflow = false
    rw [c2p329_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_329) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_329).overflow = false
    rw [c2p329_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_329) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_329).overflow = false
    rw [c2p329_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_329) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_329).overflow = false
    rw [c2p329_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_329) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_329).overflow = false
    rw [c2p329_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_329) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_329).overflow = false
    rw [c2p329_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_329) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_329).overflow = false
    rw [c2p329_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_329) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_329).overflow = false
    rw [c2p329_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_329) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_329).overflow = false
    rw [c2p329_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_329) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_329).overflow = false
    rw [c2p329_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_329) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_329).overflow = false
    rw [c2p329_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_329) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_329).overflow = false
    rw [c2p329_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_329) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_329).overflow = false
    rw [c2p329_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 330. -/
def start_2_330 : Level := canon clock2 330

checkpoints c2p330 := sched2 from start_2_330

theorem period_2_330 : Period clock2 330 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_330 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p330_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_330) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_330).overflow = false
    rw [c2p330_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_330) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_330).overflow = false
    rw [c2p330_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_330) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_330).overflow = false
    rw [c2p330_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_330) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_330).overflow = false
    rw [c2p330_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_330) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_330).overflow = false
    rw [c2p330_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_330) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_330).overflow = false
    rw [c2p330_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_330) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_330).overflow = false
    rw [c2p330_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_330) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_330).overflow = false
    rw [c2p330_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_330) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_330).overflow = false
    rw [c2p330_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_330) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_330).overflow = false
    rw [c2p330_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_330) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_330).overflow = false
    rw [c2p330_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_330) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_330).overflow = false
    rw [c2p330_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_330) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_330).overflow = false
    rw [c2p330_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_330) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_330).overflow = false
    rw [c2p330_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_330) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_330).overflow = false
    rw [c2p330_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_330) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_330).overflow = false
    rw [c2p330_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_330) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_330).overflow = false
    rw [c2p330_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_330) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_330).overflow = false
    rw [c2p330_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_330) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_330).overflow = false
    rw [c2p330_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 331. -/
def start_2_331 : Level := canon clock2 331

checkpoints c2p331 := sched2 from start_2_331

theorem period_2_331 : Period clock2 331 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_331 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p331_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_331) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_331).overflow = false
    rw [c2p331_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_331) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_331).overflow = false
    rw [c2p331_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_331) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_331).overflow = false
    rw [c2p331_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_331) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_331).overflow = false
    rw [c2p331_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_331) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_331).overflow = false
    rw [c2p331_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_331) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_331).overflow = false
    rw [c2p331_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_331) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_331).overflow = false
    rw [c2p331_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_331) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_331).overflow = false
    rw [c2p331_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_331) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_331).overflow = false
    rw [c2p331_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_331) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_331).overflow = false
    rw [c2p331_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_331) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_331).overflow = false
    rw [c2p331_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_331) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_331).overflow = false
    rw [c2p331_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_331) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_331).overflow = false
    rw [c2p331_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_331) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_331).overflow = false
    rw [c2p331_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_331) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_331).overflow = false
    rw [c2p331_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_331) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_331).overflow = false
    rw [c2p331_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_331) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_331).overflow = false
    rw [c2p331_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_331) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_331).overflow = false
    rw [c2p331_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_331) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_331).overflow = false
    rw [c2p331_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 332. -/
def start_2_332 : Level := canon clock2 332

checkpoints c2p332 := sched2 from start_2_332

theorem period_2_332 : Period clock2 332 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_332 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p332_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_332) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_332).overflow = false
    rw [c2p332_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_332) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_332).overflow = false
    rw [c2p332_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_332) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_332).overflow = false
    rw [c2p332_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_332) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_332).overflow = false
    rw [c2p332_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_332) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_332).overflow = false
    rw [c2p332_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_332) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_332).overflow = false
    rw [c2p332_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_332) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_332).overflow = false
    rw [c2p332_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_332) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_332).overflow = false
    rw [c2p332_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_332) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_332).overflow = false
    rw [c2p332_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_332) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_332).overflow = false
    rw [c2p332_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_332) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_332).overflow = false
    rw [c2p332_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_332) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_332).overflow = false
    rw [c2p332_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_332) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_332).overflow = false
    rw [c2p332_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_332) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_332).overflow = false
    rw [c2p332_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_332) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_332).overflow = false
    rw [c2p332_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_332) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_332).overflow = false
    rw [c2p332_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_332) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_332).overflow = false
    rw [c2p332_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_332) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_332).overflow = false
    rw [c2p332_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_332) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_332).overflow = false
    rw [c2p332_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 333. -/
def start_2_333 : Level := canon clock2 333

checkpoints c2p333 := sched2 from start_2_333

theorem period_2_333 : Period clock2 333 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_333 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p333_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_333) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_333).overflow = false
    rw [c2p333_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_333) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_333).overflow = false
    rw [c2p333_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_333) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_333).overflow = false
    rw [c2p333_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_333) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_333).overflow = false
    rw [c2p333_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_333) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_333).overflow = false
    rw [c2p333_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_333) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_333).overflow = false
    rw [c2p333_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_333) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_333).overflow = false
    rw [c2p333_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_333) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_333).overflow = false
    rw [c2p333_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_333) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_333).overflow = false
    rw [c2p333_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_333) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_333).overflow = false
    rw [c2p333_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_333) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_333).overflow = false
    rw [c2p333_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_333) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_333).overflow = false
    rw [c2p333_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_333) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_333).overflow = false
    rw [c2p333_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_333) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_333).overflow = false
    rw [c2p333_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_333) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_333).overflow = false
    rw [c2p333_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_333) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_333).overflow = false
    rw [c2p333_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_333) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_333).overflow = false
    rw [c2p333_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_333) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_333).overflow = false
    rw [c2p333_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_333) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_333).overflow = false
    rw [c2p333_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 334. -/
def start_2_334 : Level := canon clock2 334

checkpoints c2p334 := sched2 from start_2_334

theorem period_2_334 : Period clock2 334 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_334 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p334_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_334) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_334).overflow = false
    rw [c2p334_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_334) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_334).overflow = false
    rw [c2p334_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_334) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_334).overflow = false
    rw [c2p334_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_334) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_334).overflow = false
    rw [c2p334_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_334) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_334).overflow = false
    rw [c2p334_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_334) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_334).overflow = false
    rw [c2p334_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_334) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_334).overflow = false
    rw [c2p334_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_334) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_334).overflow = false
    rw [c2p334_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_334) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_334).overflow = false
    rw [c2p334_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_334) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_334).overflow = false
    rw [c2p334_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_334) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_334).overflow = false
    rw [c2p334_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_334) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_334).overflow = false
    rw [c2p334_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_334) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_334).overflow = false
    rw [c2p334_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_334) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_334).overflow = false
    rw [c2p334_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_334) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_334).overflow = false
    rw [c2p334_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_334) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_334).overflow = false
    rw [c2p334_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_334) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_334).overflow = false
    rw [c2p334_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_334) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_334).overflow = false
    rw [c2p334_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_334) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_334).overflow = false
    rw [c2p334_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 335. -/
def start_2_335 : Level := canon clock2 335

checkpoints c2p335 := sched2 from start_2_335

theorem period_2_335 : Period clock2 335 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_335 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p335_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_335) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_335).overflow = false
    rw [c2p335_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_335) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_335).overflow = false
    rw [c2p335_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_335) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_335).overflow = false
    rw [c2p335_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_335) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_335).overflow = false
    rw [c2p335_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_335) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_335).overflow = false
    rw [c2p335_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_335) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_335).overflow = false
    rw [c2p335_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_335) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_335).overflow = false
    rw [c2p335_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_335) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_335).overflow = false
    rw [c2p335_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_335) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_335).overflow = false
    rw [c2p335_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_335) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_335).overflow = false
    rw [c2p335_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_335) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_335).overflow = false
    rw [c2p335_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_335) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_335).overflow = false
    rw [c2p335_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_335) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_335).overflow = false
    rw [c2p335_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_335) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_335).overflow = false
    rw [c2p335_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_335) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_335).overflow = false
    rw [c2p335_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_335) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_335).overflow = false
    rw [c2p335_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_335) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_335).overflow = false
    rw [c2p335_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_335) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_335).overflow = false
    rw [c2p335_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_335) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_335).overflow = false
    rw [c2p335_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 336. -/
def start_2_336 : Level := canon clock2 336

checkpoints c2p336 := sched2 from start_2_336

theorem period_2_336 : Period clock2 336 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_336 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p336_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_336) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_336).overflow = false
    rw [c2p336_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_336) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_336).overflow = false
    rw [c2p336_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_336) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_336).overflow = false
    rw [c2p336_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_336) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_336).overflow = false
    rw [c2p336_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_336) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_336).overflow = false
    rw [c2p336_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_336) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_336).overflow = false
    rw [c2p336_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_336) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_336).overflow = false
    rw [c2p336_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_336) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_336).overflow = false
    rw [c2p336_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_336) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_336).overflow = false
    rw [c2p336_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_336) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_336).overflow = false
    rw [c2p336_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_336) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_336).overflow = false
    rw [c2p336_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_336) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_336).overflow = false
    rw [c2p336_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_336) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_336).overflow = false
    rw [c2p336_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_336) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_336).overflow = false
    rw [c2p336_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_336) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_336).overflow = false
    rw [c2p336_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_336) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_336).overflow = false
    rw [c2p336_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_336) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_336).overflow = false
    rw [c2p336_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_336) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_336).overflow = false
    rw [c2p336_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_336) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_336).overflow = false
    rw [c2p336_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 337. -/
def start_2_337 : Level := canon clock2 337

checkpoints c2p337 := sched2 from start_2_337

theorem period_2_337 : Period clock2 337 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_337 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p337_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_337) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_337).overflow = false
    rw [c2p337_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_337) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_337).overflow = false
    rw [c2p337_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_337) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_337).overflow = false
    rw [c2p337_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_337) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_337).overflow = false
    rw [c2p337_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_337) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_337).overflow = false
    rw [c2p337_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_337) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_337).overflow = false
    rw [c2p337_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_337) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_337).overflow = false
    rw [c2p337_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_337) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_337).overflow = false
    rw [c2p337_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_337) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_337).overflow = false
    rw [c2p337_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_337) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_337).overflow = false
    rw [c2p337_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_337) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_337).overflow = false
    rw [c2p337_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_337) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_337).overflow = false
    rw [c2p337_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_337) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_337).overflow = false
    rw [c2p337_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_337) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_337).overflow = false
    rw [c2p337_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_337) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_337).overflow = false
    rw [c2p337_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_337) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_337).overflow = false
    rw [c2p337_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_337) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_337).overflow = false
    rw [c2p337_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_337) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_337).overflow = false
    rw [c2p337_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_337) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_337).overflow = false
    rw [c2p337_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 338. -/
def start_2_338 : Level := canon clock2 338

checkpoints c2p338 := sched2 from start_2_338

theorem period_2_338 : Period clock2 338 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_338 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p338_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_338) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_338).overflow = false
    rw [c2p338_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_338) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_338).overflow = false
    rw [c2p338_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_338) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_338).overflow = false
    rw [c2p338_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_338) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_338).overflow = false
    rw [c2p338_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_338) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_338).overflow = false
    rw [c2p338_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_338) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_338).overflow = false
    rw [c2p338_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_338) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_338).overflow = false
    rw [c2p338_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_338) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_338).overflow = false
    rw [c2p338_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_338) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_338).overflow = false
    rw [c2p338_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_338) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_338).overflow = false
    rw [c2p338_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_338) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_338).overflow = false
    rw [c2p338_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_338) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_338).overflow = false
    rw [c2p338_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_338) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_338).overflow = false
    rw [c2p338_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_338) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_338).overflow = false
    rw [c2p338_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_338) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_338).overflow = false
    rw [c2p338_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_338) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_338).overflow = false
    rw [c2p338_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_338) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_338).overflow = false
    rw [c2p338_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_338) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_338).overflow = false
    rw [c2p338_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_338) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_338).overflow = false
    rw [c2p338_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 339. -/
def start_2_339 : Level := canon clock2 339

checkpoints c2p339 := sched2 from start_2_339

theorem period_2_339 : Period clock2 339 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_339 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p339_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_339) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_339).overflow = false
    rw [c2p339_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_339) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_339).overflow = false
    rw [c2p339_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_339) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_339).overflow = false
    rw [c2p339_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_339) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_339).overflow = false
    rw [c2p339_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_339) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_339).overflow = false
    rw [c2p339_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_339) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_339).overflow = false
    rw [c2p339_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_339) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_339).overflow = false
    rw [c2p339_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_339) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_339).overflow = false
    rw [c2p339_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_339) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_339).overflow = false
    rw [c2p339_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_339) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_339).overflow = false
    rw [c2p339_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_339) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_339).overflow = false
    rw [c2p339_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_339) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_339).overflow = false
    rw [c2p339_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_339) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_339).overflow = false
    rw [c2p339_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_339) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_339).overflow = false
    rw [c2p339_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_339) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_339).overflow = false
    rw [c2p339_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_339) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_339).overflow = false
    rw [c2p339_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_339) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_339).overflow = false
    rw [c2p339_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_339) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_339).overflow = false
    rw [c2p339_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_339) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_339).overflow = false
    rw [c2p339_run_19]
    circuit_decide

theorem periods_2_320 (j : ℕ) (h1 : 320 ≤ j) (h2 : j < 340) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_320, period_2_321, period_2_322, period_2_323, period_2_324, period_2_325,
    period_2_326, period_2_327, period_2_328, period_2_329, period_2_330, period_2_331,
    period_2_332, period_2_333, period_2_334, period_2_335, period_2_336, period_2_337,
    period_2_338, period_2_339]

assert_standard_axioms periods_2_320

end Redstone.Exhaustive.HopperClock
