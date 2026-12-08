import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `340 ≤ j < 360` (`periods_2_340`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 340. -/
def start_2_340 : Level := canon clock2 340

checkpoints c2p340 := sched2 from start_2_340

theorem period_2_340 : Period clock2 340 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_340 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p340_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_340) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_340).overflow = false
    rw [c2p340_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_340) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_340).overflow = false
    rw [c2p340_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_340) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_340).overflow = false
    rw [c2p340_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_340) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_340).overflow = false
    rw [c2p340_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_340) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_340).overflow = false
    rw [c2p340_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_340) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_340).overflow = false
    rw [c2p340_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_340) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_340).overflow = false
    rw [c2p340_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_340) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_340).overflow = false
    rw [c2p340_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_340) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_340).overflow = false
    rw [c2p340_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_340) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_340).overflow = false
    rw [c2p340_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_340) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_340).overflow = false
    rw [c2p340_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_340) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_340).overflow = false
    rw [c2p340_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_340) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_340).overflow = false
    rw [c2p340_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_340) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_340).overflow = false
    rw [c2p340_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_340) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_340).overflow = false
    rw [c2p340_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_340) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_340).overflow = false
    rw [c2p340_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_340) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_340).overflow = false
    rw [c2p340_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_340) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_340).overflow = false
    rw [c2p340_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_340) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_340).overflow = false
    rw [c2p340_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 341. -/
def start_2_341 : Level := canon clock2 341

checkpoints c2p341 := sched2 from start_2_341

theorem period_2_341 : Period clock2 341 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_341 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p341_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_341) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_341).overflow = false
    rw [c2p341_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_341) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_341).overflow = false
    rw [c2p341_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_341) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_341).overflow = false
    rw [c2p341_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_341) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_341).overflow = false
    rw [c2p341_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_341) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_341).overflow = false
    rw [c2p341_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_341) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_341).overflow = false
    rw [c2p341_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_341) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_341).overflow = false
    rw [c2p341_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_341) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_341).overflow = false
    rw [c2p341_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_341) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_341).overflow = false
    rw [c2p341_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_341) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_341).overflow = false
    rw [c2p341_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_341) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_341).overflow = false
    rw [c2p341_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_341) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_341).overflow = false
    rw [c2p341_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_341) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_341).overflow = false
    rw [c2p341_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_341) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_341).overflow = false
    rw [c2p341_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_341) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_341).overflow = false
    rw [c2p341_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_341) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_341).overflow = false
    rw [c2p341_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_341) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_341).overflow = false
    rw [c2p341_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_341) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_341).overflow = false
    rw [c2p341_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_341) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_341).overflow = false
    rw [c2p341_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 342. -/
def start_2_342 : Level := canon clock2 342

checkpoints c2p342 := sched2 from start_2_342

theorem period_2_342 : Period clock2 342 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_342 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p342_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_342) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_342).overflow = false
    rw [c2p342_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_342) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_342).overflow = false
    rw [c2p342_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_342) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_342).overflow = false
    rw [c2p342_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_342) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_342).overflow = false
    rw [c2p342_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_342) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_342).overflow = false
    rw [c2p342_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_342) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_342).overflow = false
    rw [c2p342_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_342) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_342).overflow = false
    rw [c2p342_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_342) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_342).overflow = false
    rw [c2p342_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_342) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_342).overflow = false
    rw [c2p342_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_342) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_342).overflow = false
    rw [c2p342_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_342) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_342).overflow = false
    rw [c2p342_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_342) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_342).overflow = false
    rw [c2p342_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_342) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_342).overflow = false
    rw [c2p342_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_342) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_342).overflow = false
    rw [c2p342_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_342) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_342).overflow = false
    rw [c2p342_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_342) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_342).overflow = false
    rw [c2p342_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_342) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_342).overflow = false
    rw [c2p342_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_342) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_342).overflow = false
    rw [c2p342_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_342) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_342).overflow = false
    rw [c2p342_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 343. -/
def start_2_343 : Level := canon clock2 343

checkpoints c2p343 := sched2 from start_2_343

theorem period_2_343 : Period clock2 343 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_343 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p343_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_343) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_343).overflow = false
    rw [c2p343_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_343) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_343).overflow = false
    rw [c2p343_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_343) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_343).overflow = false
    rw [c2p343_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_343) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_343).overflow = false
    rw [c2p343_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_343) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_343).overflow = false
    rw [c2p343_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_343) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_343).overflow = false
    rw [c2p343_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_343) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_343).overflow = false
    rw [c2p343_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_343) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_343).overflow = false
    rw [c2p343_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_343) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_343).overflow = false
    rw [c2p343_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_343) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_343).overflow = false
    rw [c2p343_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_343) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_343).overflow = false
    rw [c2p343_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_343) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_343).overflow = false
    rw [c2p343_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_343) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_343).overflow = false
    rw [c2p343_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_343) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_343).overflow = false
    rw [c2p343_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_343) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_343).overflow = false
    rw [c2p343_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_343) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_343).overflow = false
    rw [c2p343_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_343) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_343).overflow = false
    rw [c2p343_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_343) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_343).overflow = false
    rw [c2p343_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_343) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_343).overflow = false
    rw [c2p343_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 344. -/
def start_2_344 : Level := canon clock2 344

checkpoints c2p344 := sched2 from start_2_344

theorem period_2_344 : Period clock2 344 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_344 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p344_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_344) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_344).overflow = false
    rw [c2p344_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_344) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_344).overflow = false
    rw [c2p344_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_344) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_344).overflow = false
    rw [c2p344_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_344) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_344).overflow = false
    rw [c2p344_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_344) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_344).overflow = false
    rw [c2p344_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_344) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_344).overflow = false
    rw [c2p344_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_344) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_344).overflow = false
    rw [c2p344_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_344) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_344).overflow = false
    rw [c2p344_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_344) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_344).overflow = false
    rw [c2p344_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_344) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_344).overflow = false
    rw [c2p344_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_344) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_344).overflow = false
    rw [c2p344_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_344) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_344).overflow = false
    rw [c2p344_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_344) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_344).overflow = false
    rw [c2p344_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_344) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_344).overflow = false
    rw [c2p344_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_344) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_344).overflow = false
    rw [c2p344_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_344) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_344).overflow = false
    rw [c2p344_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_344) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_344).overflow = false
    rw [c2p344_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_344) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_344).overflow = false
    rw [c2p344_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_344) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_344).overflow = false
    rw [c2p344_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 345. -/
def start_2_345 : Level := canon clock2 345

checkpoints c2p345 := sched2 from start_2_345

theorem period_2_345 : Period clock2 345 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_345 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p345_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_345) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_345).overflow = false
    rw [c2p345_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_345) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_345).overflow = false
    rw [c2p345_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_345) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_345).overflow = false
    rw [c2p345_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_345) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_345).overflow = false
    rw [c2p345_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_345) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_345).overflow = false
    rw [c2p345_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_345) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_345).overflow = false
    rw [c2p345_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_345) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_345).overflow = false
    rw [c2p345_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_345) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_345).overflow = false
    rw [c2p345_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_345) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_345).overflow = false
    rw [c2p345_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_345) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_345).overflow = false
    rw [c2p345_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_345) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_345).overflow = false
    rw [c2p345_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_345) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_345).overflow = false
    rw [c2p345_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_345) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_345).overflow = false
    rw [c2p345_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_345) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_345).overflow = false
    rw [c2p345_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_345) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_345).overflow = false
    rw [c2p345_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_345) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_345).overflow = false
    rw [c2p345_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_345) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_345).overflow = false
    rw [c2p345_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_345) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_345).overflow = false
    rw [c2p345_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_345) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_345).overflow = false
    rw [c2p345_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 346. -/
def start_2_346 : Level := canon clock2 346

checkpoints c2p346 := sched2 from start_2_346

theorem period_2_346 : Period clock2 346 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_346 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p346_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_346) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_346).overflow = false
    rw [c2p346_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_346) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_346).overflow = false
    rw [c2p346_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_346) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_346).overflow = false
    rw [c2p346_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_346) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_346).overflow = false
    rw [c2p346_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_346) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_346).overflow = false
    rw [c2p346_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_346) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_346).overflow = false
    rw [c2p346_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_346) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_346).overflow = false
    rw [c2p346_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_346) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_346).overflow = false
    rw [c2p346_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_346) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_346).overflow = false
    rw [c2p346_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_346) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_346).overflow = false
    rw [c2p346_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_346) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_346).overflow = false
    rw [c2p346_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_346) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_346).overflow = false
    rw [c2p346_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_346) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_346).overflow = false
    rw [c2p346_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_346) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_346).overflow = false
    rw [c2p346_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_346) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_346).overflow = false
    rw [c2p346_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_346) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_346).overflow = false
    rw [c2p346_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_346) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_346).overflow = false
    rw [c2p346_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_346) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_346).overflow = false
    rw [c2p346_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_346) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_346).overflow = false
    rw [c2p346_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 347. -/
def start_2_347 : Level := canon clock2 347

checkpoints c2p347 := sched2 from start_2_347

theorem period_2_347 : Period clock2 347 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_347 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p347_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_347) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_347).overflow = false
    rw [c2p347_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_347) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_347).overflow = false
    rw [c2p347_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_347) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_347).overflow = false
    rw [c2p347_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_347) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_347).overflow = false
    rw [c2p347_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_347) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_347).overflow = false
    rw [c2p347_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_347) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_347).overflow = false
    rw [c2p347_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_347) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_347).overflow = false
    rw [c2p347_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_347) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_347).overflow = false
    rw [c2p347_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_347) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_347).overflow = false
    rw [c2p347_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_347) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_347).overflow = false
    rw [c2p347_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_347) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_347).overflow = false
    rw [c2p347_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_347) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_347).overflow = false
    rw [c2p347_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_347) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_347).overflow = false
    rw [c2p347_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_347) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_347).overflow = false
    rw [c2p347_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_347) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_347).overflow = false
    rw [c2p347_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_347) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_347).overflow = false
    rw [c2p347_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_347) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_347).overflow = false
    rw [c2p347_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_347) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_347).overflow = false
    rw [c2p347_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_347) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_347).overflow = false
    rw [c2p347_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 348. -/
def start_2_348 : Level := canon clock2 348

checkpoints c2p348 := sched2 from start_2_348

theorem period_2_348 : Period clock2 348 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_348 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p348_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_348) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_348).overflow = false
    rw [c2p348_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_348) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_348).overflow = false
    rw [c2p348_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_348) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_348).overflow = false
    rw [c2p348_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_348) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_348).overflow = false
    rw [c2p348_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_348) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_348).overflow = false
    rw [c2p348_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_348) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_348).overflow = false
    rw [c2p348_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_348) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_348).overflow = false
    rw [c2p348_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_348) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_348).overflow = false
    rw [c2p348_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_348) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_348).overflow = false
    rw [c2p348_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_348) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_348).overflow = false
    rw [c2p348_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_348) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_348).overflow = false
    rw [c2p348_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_348) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_348).overflow = false
    rw [c2p348_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_348) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_348).overflow = false
    rw [c2p348_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_348) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_348).overflow = false
    rw [c2p348_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_348) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_348).overflow = false
    rw [c2p348_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_348) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_348).overflow = false
    rw [c2p348_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_348) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_348).overflow = false
    rw [c2p348_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_348) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_348).overflow = false
    rw [c2p348_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_348) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_348).overflow = false
    rw [c2p348_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 349. -/
def start_2_349 : Level := canon clock2 349

checkpoints c2p349 := sched2 from start_2_349

theorem period_2_349 : Period clock2 349 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_349 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p349_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_349) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_349).overflow = false
    rw [c2p349_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_349) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_349).overflow = false
    rw [c2p349_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_349) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_349).overflow = false
    rw [c2p349_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_349) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_349).overflow = false
    rw [c2p349_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_349) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_349).overflow = false
    rw [c2p349_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_349) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_349).overflow = false
    rw [c2p349_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_349) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_349).overflow = false
    rw [c2p349_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_349) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_349).overflow = false
    rw [c2p349_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_349) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_349).overflow = false
    rw [c2p349_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_349) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_349).overflow = false
    rw [c2p349_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_349) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_349).overflow = false
    rw [c2p349_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_349) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_349).overflow = false
    rw [c2p349_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_349) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_349).overflow = false
    rw [c2p349_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_349) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_349).overflow = false
    rw [c2p349_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_349) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_349).overflow = false
    rw [c2p349_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_349) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_349).overflow = false
    rw [c2p349_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_349) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_349).overflow = false
    rw [c2p349_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_349) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_349).overflow = false
    rw [c2p349_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_349) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_349).overflow = false
    rw [c2p349_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 350. -/
def start_2_350 : Level := canon clock2 350

checkpoints c2p350 := sched2 from start_2_350

theorem period_2_350 : Period clock2 350 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_350 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p350_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_350) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_350).overflow = false
    rw [c2p350_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_350) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_350).overflow = false
    rw [c2p350_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_350) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_350).overflow = false
    rw [c2p350_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_350) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_350).overflow = false
    rw [c2p350_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_350) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_350).overflow = false
    rw [c2p350_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_350) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_350).overflow = false
    rw [c2p350_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_350) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_350).overflow = false
    rw [c2p350_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_350) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_350).overflow = false
    rw [c2p350_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_350) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_350).overflow = false
    rw [c2p350_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_350) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_350).overflow = false
    rw [c2p350_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_350) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_350).overflow = false
    rw [c2p350_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_350) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_350).overflow = false
    rw [c2p350_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_350) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_350).overflow = false
    rw [c2p350_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_350) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_350).overflow = false
    rw [c2p350_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_350) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_350).overflow = false
    rw [c2p350_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_350) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_350).overflow = false
    rw [c2p350_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_350) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_350).overflow = false
    rw [c2p350_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_350) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_350).overflow = false
    rw [c2p350_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_350) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_350).overflow = false
    rw [c2p350_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 351. -/
def start_2_351 : Level := canon clock2 351

checkpoints c2p351 := sched2 from start_2_351

theorem period_2_351 : Period clock2 351 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_351 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p351_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_351) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_351).overflow = false
    rw [c2p351_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_351) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_351).overflow = false
    rw [c2p351_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_351) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_351).overflow = false
    rw [c2p351_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_351) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_351).overflow = false
    rw [c2p351_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_351) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_351).overflow = false
    rw [c2p351_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_351) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_351).overflow = false
    rw [c2p351_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_351) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_351).overflow = false
    rw [c2p351_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_351) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_351).overflow = false
    rw [c2p351_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_351) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_351).overflow = false
    rw [c2p351_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_351) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_351).overflow = false
    rw [c2p351_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_351) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_351).overflow = false
    rw [c2p351_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_351) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_351).overflow = false
    rw [c2p351_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_351) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_351).overflow = false
    rw [c2p351_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_351) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_351).overflow = false
    rw [c2p351_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_351) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_351).overflow = false
    rw [c2p351_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_351) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_351).overflow = false
    rw [c2p351_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_351) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_351).overflow = false
    rw [c2p351_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_351) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_351).overflow = false
    rw [c2p351_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_351) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_351).overflow = false
    rw [c2p351_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 352. -/
def start_2_352 : Level := canon clock2 352

checkpoints c2p352 := sched2 from start_2_352

theorem period_2_352 : Period clock2 352 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_352 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p352_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_352) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_352).overflow = false
    rw [c2p352_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_352) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_352).overflow = false
    rw [c2p352_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_352) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_352).overflow = false
    rw [c2p352_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_352) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_352).overflow = false
    rw [c2p352_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_352) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_352).overflow = false
    rw [c2p352_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_352) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_352).overflow = false
    rw [c2p352_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_352) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_352).overflow = false
    rw [c2p352_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_352) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_352).overflow = false
    rw [c2p352_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_352) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_352).overflow = false
    rw [c2p352_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_352) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_352).overflow = false
    rw [c2p352_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_352) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_352).overflow = false
    rw [c2p352_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_352) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_352).overflow = false
    rw [c2p352_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_352) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_352).overflow = false
    rw [c2p352_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_352) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_352).overflow = false
    rw [c2p352_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_352) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_352).overflow = false
    rw [c2p352_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_352) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_352).overflow = false
    rw [c2p352_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_352) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_352).overflow = false
    rw [c2p352_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_352) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_352).overflow = false
    rw [c2p352_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_352) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_352).overflow = false
    rw [c2p352_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 353. -/
def start_2_353 : Level := canon clock2 353

checkpoints c2p353 := sched2 from start_2_353

theorem period_2_353 : Period clock2 353 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_353 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p353_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_353) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_353).overflow = false
    rw [c2p353_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_353) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_353).overflow = false
    rw [c2p353_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_353) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_353).overflow = false
    rw [c2p353_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_353) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_353).overflow = false
    rw [c2p353_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_353) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_353).overflow = false
    rw [c2p353_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_353) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_353).overflow = false
    rw [c2p353_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_353) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_353).overflow = false
    rw [c2p353_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_353) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_353).overflow = false
    rw [c2p353_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_353) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_353).overflow = false
    rw [c2p353_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_353) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_353).overflow = false
    rw [c2p353_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_353) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_353).overflow = false
    rw [c2p353_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_353) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_353).overflow = false
    rw [c2p353_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_353) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_353).overflow = false
    rw [c2p353_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_353) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_353).overflow = false
    rw [c2p353_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_353) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_353).overflow = false
    rw [c2p353_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_353) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_353).overflow = false
    rw [c2p353_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_353) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_353).overflow = false
    rw [c2p353_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_353) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_353).overflow = false
    rw [c2p353_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_353) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_353).overflow = false
    rw [c2p353_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 354. -/
def start_2_354 : Level := canon clock2 354

checkpoints c2p354 := sched2 from start_2_354

theorem period_2_354 : Period clock2 354 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_354 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p354_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_354) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_354).overflow = false
    rw [c2p354_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_354) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_354).overflow = false
    rw [c2p354_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_354) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_354).overflow = false
    rw [c2p354_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_354) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_354).overflow = false
    rw [c2p354_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_354) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_354).overflow = false
    rw [c2p354_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_354) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_354).overflow = false
    rw [c2p354_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_354) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_354).overflow = false
    rw [c2p354_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_354) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_354).overflow = false
    rw [c2p354_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_354) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_354).overflow = false
    rw [c2p354_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_354) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_354).overflow = false
    rw [c2p354_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_354) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_354).overflow = false
    rw [c2p354_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_354) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_354).overflow = false
    rw [c2p354_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_354) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_354).overflow = false
    rw [c2p354_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_354) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_354).overflow = false
    rw [c2p354_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_354) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_354).overflow = false
    rw [c2p354_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_354) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_354).overflow = false
    rw [c2p354_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_354) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_354).overflow = false
    rw [c2p354_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_354) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_354).overflow = false
    rw [c2p354_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_354) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_354).overflow = false
    rw [c2p354_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 355. -/
def start_2_355 : Level := canon clock2 355

checkpoints c2p355 := sched2 from start_2_355

theorem period_2_355 : Period clock2 355 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_355 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p355_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_355) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_355).overflow = false
    rw [c2p355_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_355) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_355).overflow = false
    rw [c2p355_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_355) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_355).overflow = false
    rw [c2p355_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_355) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_355).overflow = false
    rw [c2p355_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_355) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_355).overflow = false
    rw [c2p355_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_355) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_355).overflow = false
    rw [c2p355_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_355) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_355).overflow = false
    rw [c2p355_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_355) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_355).overflow = false
    rw [c2p355_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_355) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_355).overflow = false
    rw [c2p355_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_355) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_355).overflow = false
    rw [c2p355_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_355) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_355).overflow = false
    rw [c2p355_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_355) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_355).overflow = false
    rw [c2p355_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_355) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_355).overflow = false
    rw [c2p355_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_355) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_355).overflow = false
    rw [c2p355_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_355) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_355).overflow = false
    rw [c2p355_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_355) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_355).overflow = false
    rw [c2p355_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_355) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_355).overflow = false
    rw [c2p355_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_355) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_355).overflow = false
    rw [c2p355_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_355) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_355).overflow = false
    rw [c2p355_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 356. -/
def start_2_356 : Level := canon clock2 356

checkpoints c2p356 := sched2 from start_2_356

theorem period_2_356 : Period clock2 356 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_356 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p356_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_356) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_356).overflow = false
    rw [c2p356_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_356) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_356).overflow = false
    rw [c2p356_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_356) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_356).overflow = false
    rw [c2p356_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_356) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_356).overflow = false
    rw [c2p356_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_356) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_356).overflow = false
    rw [c2p356_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_356) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_356).overflow = false
    rw [c2p356_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_356) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_356).overflow = false
    rw [c2p356_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_356) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_356).overflow = false
    rw [c2p356_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_356) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_356).overflow = false
    rw [c2p356_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_356) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_356).overflow = false
    rw [c2p356_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_356) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_356).overflow = false
    rw [c2p356_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_356) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_356).overflow = false
    rw [c2p356_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_356) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_356).overflow = false
    rw [c2p356_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_356) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_356).overflow = false
    rw [c2p356_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_356) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_356).overflow = false
    rw [c2p356_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_356) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_356).overflow = false
    rw [c2p356_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_356) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_356).overflow = false
    rw [c2p356_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_356) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_356).overflow = false
    rw [c2p356_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_356) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_356).overflow = false
    rw [c2p356_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 357. -/
def start_2_357 : Level := canon clock2 357

checkpoints c2p357 := sched2 from start_2_357

theorem period_2_357 : Period clock2 357 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_357 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p357_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_357) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_357).overflow = false
    rw [c2p357_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_357) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_357).overflow = false
    rw [c2p357_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_357) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_357).overflow = false
    rw [c2p357_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_357) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_357).overflow = false
    rw [c2p357_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_357) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_357).overflow = false
    rw [c2p357_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_357) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_357).overflow = false
    rw [c2p357_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_357) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_357).overflow = false
    rw [c2p357_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_357) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_357).overflow = false
    rw [c2p357_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_357) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_357).overflow = false
    rw [c2p357_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_357) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_357).overflow = false
    rw [c2p357_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_357) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_357).overflow = false
    rw [c2p357_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_357) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_357).overflow = false
    rw [c2p357_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_357) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_357).overflow = false
    rw [c2p357_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_357) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_357).overflow = false
    rw [c2p357_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_357) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_357).overflow = false
    rw [c2p357_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_357) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_357).overflow = false
    rw [c2p357_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_357) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_357).overflow = false
    rw [c2p357_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_357) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_357).overflow = false
    rw [c2p357_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_357) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_357).overflow = false
    rw [c2p357_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 358. -/
def start_2_358 : Level := canon clock2 358

checkpoints c2p358 := sched2 from start_2_358

theorem period_2_358 : Period clock2 358 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_358 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p358_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_358) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_358).overflow = false
    rw [c2p358_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_358) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_358).overflow = false
    rw [c2p358_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_358) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_358).overflow = false
    rw [c2p358_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_358) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_358).overflow = false
    rw [c2p358_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_358) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_358).overflow = false
    rw [c2p358_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_358) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_358).overflow = false
    rw [c2p358_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_358) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_358).overflow = false
    rw [c2p358_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_358) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_358).overflow = false
    rw [c2p358_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_358) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_358).overflow = false
    rw [c2p358_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_358) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_358).overflow = false
    rw [c2p358_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_358) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_358).overflow = false
    rw [c2p358_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_358) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_358).overflow = false
    rw [c2p358_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_358) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_358).overflow = false
    rw [c2p358_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_358) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_358).overflow = false
    rw [c2p358_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_358) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_358).overflow = false
    rw [c2p358_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_358) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_358).overflow = false
    rw [c2p358_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_358) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_358).overflow = false
    rw [c2p358_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_358) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_358).overflow = false
    rw [c2p358_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_358) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_358).overflow = false
    rw [c2p358_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 359. -/
def start_2_359 : Level := canon clock2 359

checkpoints c2p359 := sched2 from start_2_359

theorem period_2_359 : Period clock2 359 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_359 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p359_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_359) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_359).overflow = false
    rw [c2p359_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_359) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_359).overflow = false
    rw [c2p359_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_359) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_359).overflow = false
    rw [c2p359_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_359) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_359).overflow = false
    rw [c2p359_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_359) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_359).overflow = false
    rw [c2p359_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_359) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_359).overflow = false
    rw [c2p359_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_359) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_359).overflow = false
    rw [c2p359_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_359) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_359).overflow = false
    rw [c2p359_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_359) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_359).overflow = false
    rw [c2p359_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_359) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_359).overflow = false
    rw [c2p359_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_359) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_359).overflow = false
    rw [c2p359_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_359) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_359).overflow = false
    rw [c2p359_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_359) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_359).overflow = false
    rw [c2p359_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_359) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_359).overflow = false
    rw [c2p359_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_359) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_359).overflow = false
    rw [c2p359_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_359) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_359).overflow = false
    rw [c2p359_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_359) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_359).overflow = false
    rw [c2p359_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_359) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_359).overflow = false
    rw [c2p359_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_359) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_359).overflow = false
    rw [c2p359_run_19]
    circuit_decide

theorem periods_2_340 (j : ℕ) (h1 : 340 ≤ j) (h2 : j < 360) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_340, period_2_341, period_2_342, period_2_343, period_2_344, period_2_345,
    period_2_346, period_2_347, period_2_348, period_2_349, period_2_350, period_2_351,
    period_2_352, period_2_353, period_2_354, period_2_355, period_2_356, period_2_357,
    period_2_358, period_2_359]

assert_standard_axioms periods_2_340

end Redstone.Exhaustive.HopperClock
