import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `390 ≤ j < 420` (`periods_1_390`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 390. -/
def start_1_390 : Level := canon clock1 390

checkpoints c1p390 := sched1 from start_1_390

theorem period_1_390 : Period clock1 390 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_390 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p390_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_390) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_390).overflow = false
    rw [c1p390_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_390) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_390).overflow = false
    rw [c1p390_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_390) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_390).overflow = false
    rw [c1p390_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_390) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_390).overflow = false
    rw [c1p390_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_390) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_390).overflow = false
    rw [c1p390_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_390) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_390).overflow = false
    rw [c1p390_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_390) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_390).overflow = false
    rw [c1p390_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_390) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_390).overflow = false
    rw [c1p390_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_390) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_390).overflow = false
    rw [c1p390_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_390) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_390).overflow = false
    rw [c1p390_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_390) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_390).overflow = false
    rw [c1p390_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_390) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_390).overflow = false
    rw [c1p390_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_390) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_390).overflow = false
    rw [c1p390_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 391. -/
def start_1_391 : Level := canon clock1 391

checkpoints c1p391 := sched1 from start_1_391

theorem period_1_391 : Period clock1 391 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_391 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p391_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_391) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_391).overflow = false
    rw [c1p391_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_391) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_391).overflow = false
    rw [c1p391_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_391) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_391).overflow = false
    rw [c1p391_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_391) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_391).overflow = false
    rw [c1p391_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_391) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_391).overflow = false
    rw [c1p391_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_391) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_391).overflow = false
    rw [c1p391_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_391) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_391).overflow = false
    rw [c1p391_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_391) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_391).overflow = false
    rw [c1p391_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_391) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_391).overflow = false
    rw [c1p391_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_391) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_391).overflow = false
    rw [c1p391_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_391) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_391).overflow = false
    rw [c1p391_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_391) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_391).overflow = false
    rw [c1p391_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_391) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_391).overflow = false
    rw [c1p391_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 392. -/
def start_1_392 : Level := canon clock1 392

checkpoints c1p392 := sched1 from start_1_392

theorem period_1_392 : Period clock1 392 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_392 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p392_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_392) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_392).overflow = false
    rw [c1p392_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_392) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_392).overflow = false
    rw [c1p392_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_392) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_392).overflow = false
    rw [c1p392_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_392) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_392).overflow = false
    rw [c1p392_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_392) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_392).overflow = false
    rw [c1p392_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_392) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_392).overflow = false
    rw [c1p392_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_392) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_392).overflow = false
    rw [c1p392_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_392) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_392).overflow = false
    rw [c1p392_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_392) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_392).overflow = false
    rw [c1p392_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_392) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_392).overflow = false
    rw [c1p392_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_392) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_392).overflow = false
    rw [c1p392_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_392) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_392).overflow = false
    rw [c1p392_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_392) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_392).overflow = false
    rw [c1p392_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 393. -/
def start_1_393 : Level := canon clock1 393

checkpoints c1p393 := sched1 from start_1_393

theorem period_1_393 : Period clock1 393 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_393 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p393_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_393) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_393).overflow = false
    rw [c1p393_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_393) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_393).overflow = false
    rw [c1p393_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_393) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_393).overflow = false
    rw [c1p393_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_393) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_393).overflow = false
    rw [c1p393_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_393) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_393).overflow = false
    rw [c1p393_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_393) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_393).overflow = false
    rw [c1p393_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_393) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_393).overflow = false
    rw [c1p393_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_393) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_393).overflow = false
    rw [c1p393_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_393) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_393).overflow = false
    rw [c1p393_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_393) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_393).overflow = false
    rw [c1p393_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_393) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_393).overflow = false
    rw [c1p393_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_393) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_393).overflow = false
    rw [c1p393_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_393) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_393).overflow = false
    rw [c1p393_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 394. -/
def start_1_394 : Level := canon clock1 394

checkpoints c1p394 := sched1 from start_1_394

theorem period_1_394 : Period clock1 394 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_394 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p394_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_394) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_394).overflow = false
    rw [c1p394_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_394) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_394).overflow = false
    rw [c1p394_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_394) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_394).overflow = false
    rw [c1p394_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_394) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_394).overflow = false
    rw [c1p394_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_394) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_394).overflow = false
    rw [c1p394_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_394) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_394).overflow = false
    rw [c1p394_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_394) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_394).overflow = false
    rw [c1p394_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_394) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_394).overflow = false
    rw [c1p394_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_394) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_394).overflow = false
    rw [c1p394_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_394) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_394).overflow = false
    rw [c1p394_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_394) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_394).overflow = false
    rw [c1p394_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_394) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_394).overflow = false
    rw [c1p394_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_394) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_394).overflow = false
    rw [c1p394_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 395. -/
def start_1_395 : Level := canon clock1 395

checkpoints c1p395 := sched1 from start_1_395

theorem period_1_395 : Period clock1 395 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_395 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p395_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_395) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_395).overflow = false
    rw [c1p395_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_395) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_395).overflow = false
    rw [c1p395_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_395) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_395).overflow = false
    rw [c1p395_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_395) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_395).overflow = false
    rw [c1p395_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_395) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_395).overflow = false
    rw [c1p395_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_395) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_395).overflow = false
    rw [c1p395_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_395) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_395).overflow = false
    rw [c1p395_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_395) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_395).overflow = false
    rw [c1p395_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_395) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_395).overflow = false
    rw [c1p395_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_395) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_395).overflow = false
    rw [c1p395_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_395) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_395).overflow = false
    rw [c1p395_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_395) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_395).overflow = false
    rw [c1p395_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_395) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_395).overflow = false
    rw [c1p395_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 396. -/
def start_1_396 : Level := canon clock1 396

checkpoints c1p396 := sched1 from start_1_396

theorem period_1_396 : Period clock1 396 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_396 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p396_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_396) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_396).overflow = false
    rw [c1p396_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_396) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_396).overflow = false
    rw [c1p396_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_396) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_396).overflow = false
    rw [c1p396_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_396) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_396).overflow = false
    rw [c1p396_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_396) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_396).overflow = false
    rw [c1p396_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_396) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_396).overflow = false
    rw [c1p396_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_396) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_396).overflow = false
    rw [c1p396_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_396) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_396).overflow = false
    rw [c1p396_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_396) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_396).overflow = false
    rw [c1p396_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_396) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_396).overflow = false
    rw [c1p396_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_396) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_396).overflow = false
    rw [c1p396_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_396) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_396).overflow = false
    rw [c1p396_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_396) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_396).overflow = false
    rw [c1p396_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 397. -/
def start_1_397 : Level := canon clock1 397

checkpoints c1p397 := sched1 from start_1_397

theorem period_1_397 : Period clock1 397 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_397 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p397_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_397) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_397).overflow = false
    rw [c1p397_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_397) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_397).overflow = false
    rw [c1p397_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_397) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_397).overflow = false
    rw [c1p397_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_397) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_397).overflow = false
    rw [c1p397_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_397) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_397).overflow = false
    rw [c1p397_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_397) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_397).overflow = false
    rw [c1p397_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_397) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_397).overflow = false
    rw [c1p397_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_397) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_397).overflow = false
    rw [c1p397_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_397) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_397).overflow = false
    rw [c1p397_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_397) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_397).overflow = false
    rw [c1p397_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_397) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_397).overflow = false
    rw [c1p397_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_397) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_397).overflow = false
    rw [c1p397_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_397) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_397).overflow = false
    rw [c1p397_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 398. -/
def start_1_398 : Level := canon clock1 398

checkpoints c1p398 := sched1 from start_1_398

theorem period_1_398 : Period clock1 398 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_398 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p398_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_398) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_398).overflow = false
    rw [c1p398_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_398) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_398).overflow = false
    rw [c1p398_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_398) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_398).overflow = false
    rw [c1p398_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_398) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_398).overflow = false
    rw [c1p398_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_398) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_398).overflow = false
    rw [c1p398_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_398) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_398).overflow = false
    rw [c1p398_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_398) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_398).overflow = false
    rw [c1p398_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_398) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_398).overflow = false
    rw [c1p398_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_398) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_398).overflow = false
    rw [c1p398_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_398) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_398).overflow = false
    rw [c1p398_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_398) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_398).overflow = false
    rw [c1p398_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_398) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_398).overflow = false
    rw [c1p398_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_398) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_398).overflow = false
    rw [c1p398_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 399. -/
def start_1_399 : Level := canon clock1 399

checkpoints c1p399 := sched1 from start_1_399

theorem period_1_399 : Period clock1 399 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_399 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p399_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_399) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_399).overflow = false
    rw [c1p399_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_399) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_399).overflow = false
    rw [c1p399_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_399) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_399).overflow = false
    rw [c1p399_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_399) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_399).overflow = false
    rw [c1p399_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_399) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_399).overflow = false
    rw [c1p399_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_399) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_399).overflow = false
    rw [c1p399_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_399) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_399).overflow = false
    rw [c1p399_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_399) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_399).overflow = false
    rw [c1p399_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_399) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_399).overflow = false
    rw [c1p399_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_399) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_399).overflow = false
    rw [c1p399_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_399) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_399).overflow = false
    rw [c1p399_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_399) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_399).overflow = false
    rw [c1p399_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_399) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_399).overflow = false
    rw [c1p399_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 400. -/
def start_1_400 : Level := canon clock1 400

checkpoints c1p400 := sched1 from start_1_400

theorem period_1_400 : Period clock1 400 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_400 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p400_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_400) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_400).overflow = false
    rw [c1p400_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_400) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_400).overflow = false
    rw [c1p400_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_400) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_400).overflow = false
    rw [c1p400_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_400) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_400).overflow = false
    rw [c1p400_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_400) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_400).overflow = false
    rw [c1p400_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_400) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_400).overflow = false
    rw [c1p400_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_400) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_400).overflow = false
    rw [c1p400_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_400) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_400).overflow = false
    rw [c1p400_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_400) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_400).overflow = false
    rw [c1p400_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_400) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_400).overflow = false
    rw [c1p400_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_400) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_400).overflow = false
    rw [c1p400_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_400) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_400).overflow = false
    rw [c1p400_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_400) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_400).overflow = false
    rw [c1p400_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 401. -/
def start_1_401 : Level := canon clock1 401

checkpoints c1p401 := sched1 from start_1_401

theorem period_1_401 : Period clock1 401 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_401 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p401_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_401) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_401).overflow = false
    rw [c1p401_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_401) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_401).overflow = false
    rw [c1p401_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_401) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_401).overflow = false
    rw [c1p401_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_401) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_401).overflow = false
    rw [c1p401_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_401) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_401).overflow = false
    rw [c1p401_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_401) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_401).overflow = false
    rw [c1p401_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_401) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_401).overflow = false
    rw [c1p401_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_401) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_401).overflow = false
    rw [c1p401_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_401) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_401).overflow = false
    rw [c1p401_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_401) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_401).overflow = false
    rw [c1p401_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_401) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_401).overflow = false
    rw [c1p401_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_401) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_401).overflow = false
    rw [c1p401_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_401) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_401).overflow = false
    rw [c1p401_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 402. -/
def start_1_402 : Level := canon clock1 402

checkpoints c1p402 := sched1 from start_1_402

theorem period_1_402 : Period clock1 402 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_402 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p402_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_402) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_402).overflow = false
    rw [c1p402_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_402) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_402).overflow = false
    rw [c1p402_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_402) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_402).overflow = false
    rw [c1p402_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_402) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_402).overflow = false
    rw [c1p402_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_402) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_402).overflow = false
    rw [c1p402_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_402) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_402).overflow = false
    rw [c1p402_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_402) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_402).overflow = false
    rw [c1p402_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_402) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_402).overflow = false
    rw [c1p402_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_402) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_402).overflow = false
    rw [c1p402_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_402) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_402).overflow = false
    rw [c1p402_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_402) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_402).overflow = false
    rw [c1p402_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_402) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_402).overflow = false
    rw [c1p402_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_402) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_402).overflow = false
    rw [c1p402_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 403. -/
def start_1_403 : Level := canon clock1 403

checkpoints c1p403 := sched1 from start_1_403

theorem period_1_403 : Period clock1 403 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_403 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p403_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_403) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_403).overflow = false
    rw [c1p403_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_403) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_403).overflow = false
    rw [c1p403_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_403) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_403).overflow = false
    rw [c1p403_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_403) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_403).overflow = false
    rw [c1p403_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_403) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_403).overflow = false
    rw [c1p403_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_403) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_403).overflow = false
    rw [c1p403_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_403) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_403).overflow = false
    rw [c1p403_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_403) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_403).overflow = false
    rw [c1p403_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_403) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_403).overflow = false
    rw [c1p403_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_403) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_403).overflow = false
    rw [c1p403_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_403) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_403).overflow = false
    rw [c1p403_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_403) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_403).overflow = false
    rw [c1p403_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_403) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_403).overflow = false
    rw [c1p403_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 404. -/
def start_1_404 : Level := canon clock1 404

checkpoints c1p404 := sched1 from start_1_404

theorem period_1_404 : Period clock1 404 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_404 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p404_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_404) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_404).overflow = false
    rw [c1p404_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_404) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_404).overflow = false
    rw [c1p404_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_404) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_404).overflow = false
    rw [c1p404_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_404) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_404).overflow = false
    rw [c1p404_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_404) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_404).overflow = false
    rw [c1p404_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_404) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_404).overflow = false
    rw [c1p404_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_404) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_404).overflow = false
    rw [c1p404_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_404) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_404).overflow = false
    rw [c1p404_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_404) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_404).overflow = false
    rw [c1p404_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_404) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_404).overflow = false
    rw [c1p404_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_404) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_404).overflow = false
    rw [c1p404_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_404) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_404).overflow = false
    rw [c1p404_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_404) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_404).overflow = false
    rw [c1p404_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 405. -/
def start_1_405 : Level := canon clock1 405

checkpoints c1p405 := sched1 from start_1_405

theorem period_1_405 : Period clock1 405 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_405 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p405_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_405) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_405).overflow = false
    rw [c1p405_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_405) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_405).overflow = false
    rw [c1p405_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_405) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_405).overflow = false
    rw [c1p405_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_405) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_405).overflow = false
    rw [c1p405_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_405) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_405).overflow = false
    rw [c1p405_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_405) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_405).overflow = false
    rw [c1p405_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_405) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_405).overflow = false
    rw [c1p405_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_405) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_405).overflow = false
    rw [c1p405_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_405) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_405).overflow = false
    rw [c1p405_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_405) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_405).overflow = false
    rw [c1p405_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_405) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_405).overflow = false
    rw [c1p405_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_405) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_405).overflow = false
    rw [c1p405_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_405) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_405).overflow = false
    rw [c1p405_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 406. -/
def start_1_406 : Level := canon clock1 406

checkpoints c1p406 := sched1 from start_1_406

theorem period_1_406 : Period clock1 406 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_406 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p406_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_406) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_406).overflow = false
    rw [c1p406_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_406) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_406).overflow = false
    rw [c1p406_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_406) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_406).overflow = false
    rw [c1p406_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_406) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_406).overflow = false
    rw [c1p406_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_406) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_406).overflow = false
    rw [c1p406_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_406) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_406).overflow = false
    rw [c1p406_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_406) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_406).overflow = false
    rw [c1p406_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_406) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_406).overflow = false
    rw [c1p406_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_406) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_406).overflow = false
    rw [c1p406_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_406) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_406).overflow = false
    rw [c1p406_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_406) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_406).overflow = false
    rw [c1p406_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_406) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_406).overflow = false
    rw [c1p406_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_406) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_406).overflow = false
    rw [c1p406_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 407. -/
def start_1_407 : Level := canon clock1 407

checkpoints c1p407 := sched1 from start_1_407

theorem period_1_407 : Period clock1 407 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_407 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p407_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_407) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_407).overflow = false
    rw [c1p407_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_407) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_407).overflow = false
    rw [c1p407_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_407) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_407).overflow = false
    rw [c1p407_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_407) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_407).overflow = false
    rw [c1p407_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_407) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_407).overflow = false
    rw [c1p407_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_407) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_407).overflow = false
    rw [c1p407_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_407) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_407).overflow = false
    rw [c1p407_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_407) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_407).overflow = false
    rw [c1p407_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_407) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_407).overflow = false
    rw [c1p407_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_407) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_407).overflow = false
    rw [c1p407_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_407) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_407).overflow = false
    rw [c1p407_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_407) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_407).overflow = false
    rw [c1p407_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_407) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_407).overflow = false
    rw [c1p407_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 408. -/
def start_1_408 : Level := canon clock1 408

checkpoints c1p408 := sched1 from start_1_408

theorem period_1_408 : Period clock1 408 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_408 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p408_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_408) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_408).overflow = false
    rw [c1p408_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_408) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_408).overflow = false
    rw [c1p408_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_408) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_408).overflow = false
    rw [c1p408_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_408) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_408).overflow = false
    rw [c1p408_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_408) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_408).overflow = false
    rw [c1p408_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_408) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_408).overflow = false
    rw [c1p408_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_408) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_408).overflow = false
    rw [c1p408_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_408) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_408).overflow = false
    rw [c1p408_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_408) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_408).overflow = false
    rw [c1p408_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_408) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_408).overflow = false
    rw [c1p408_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_408) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_408).overflow = false
    rw [c1p408_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_408) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_408).overflow = false
    rw [c1p408_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_408) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_408).overflow = false
    rw [c1p408_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 409. -/
def start_1_409 : Level := canon clock1 409

checkpoints c1p409 := sched1 from start_1_409

theorem period_1_409 : Period clock1 409 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_409 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p409_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_409) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_409).overflow = false
    rw [c1p409_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_409) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_409).overflow = false
    rw [c1p409_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_409) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_409).overflow = false
    rw [c1p409_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_409) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_409).overflow = false
    rw [c1p409_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_409) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_409).overflow = false
    rw [c1p409_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_409) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_409).overflow = false
    rw [c1p409_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_409) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_409).overflow = false
    rw [c1p409_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_409) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_409).overflow = false
    rw [c1p409_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_409) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_409).overflow = false
    rw [c1p409_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_409) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_409).overflow = false
    rw [c1p409_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_409) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_409).overflow = false
    rw [c1p409_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_409) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_409).overflow = false
    rw [c1p409_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_409) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_409).overflow = false
    rw [c1p409_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 410. -/
def start_1_410 : Level := canon clock1 410

checkpoints c1p410 := sched1 from start_1_410

theorem period_1_410 : Period clock1 410 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_410 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p410_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_410) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_410).overflow = false
    rw [c1p410_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_410) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_410).overflow = false
    rw [c1p410_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_410) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_410).overflow = false
    rw [c1p410_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_410) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_410).overflow = false
    rw [c1p410_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_410) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_410).overflow = false
    rw [c1p410_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_410) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_410).overflow = false
    rw [c1p410_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_410) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_410).overflow = false
    rw [c1p410_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_410) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_410).overflow = false
    rw [c1p410_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_410) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_410).overflow = false
    rw [c1p410_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_410) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_410).overflow = false
    rw [c1p410_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_410) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_410).overflow = false
    rw [c1p410_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_410) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_410).overflow = false
    rw [c1p410_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_410) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_410).overflow = false
    rw [c1p410_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 411. -/
def start_1_411 : Level := canon clock1 411

checkpoints c1p411 := sched1 from start_1_411

theorem period_1_411 : Period clock1 411 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_411 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p411_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_411) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_411).overflow = false
    rw [c1p411_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_411) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_411).overflow = false
    rw [c1p411_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_411) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_411).overflow = false
    rw [c1p411_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_411) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_411).overflow = false
    rw [c1p411_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_411) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_411).overflow = false
    rw [c1p411_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_411) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_411).overflow = false
    rw [c1p411_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_411) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_411).overflow = false
    rw [c1p411_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_411) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_411).overflow = false
    rw [c1p411_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_411) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_411).overflow = false
    rw [c1p411_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_411) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_411).overflow = false
    rw [c1p411_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_411) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_411).overflow = false
    rw [c1p411_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_411) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_411).overflow = false
    rw [c1p411_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_411) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_411).overflow = false
    rw [c1p411_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 412. -/
def start_1_412 : Level := canon clock1 412

checkpoints c1p412 := sched1 from start_1_412

theorem period_1_412 : Period clock1 412 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_412 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p412_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_412) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_412).overflow = false
    rw [c1p412_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_412) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_412).overflow = false
    rw [c1p412_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_412) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_412).overflow = false
    rw [c1p412_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_412) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_412).overflow = false
    rw [c1p412_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_412) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_412).overflow = false
    rw [c1p412_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_412) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_412).overflow = false
    rw [c1p412_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_412) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_412).overflow = false
    rw [c1p412_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_412) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_412).overflow = false
    rw [c1p412_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_412) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_412).overflow = false
    rw [c1p412_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_412) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_412).overflow = false
    rw [c1p412_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_412) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_412).overflow = false
    rw [c1p412_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_412) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_412).overflow = false
    rw [c1p412_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_412) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_412).overflow = false
    rw [c1p412_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 413. -/
def start_1_413 : Level := canon clock1 413

checkpoints c1p413 := sched1 from start_1_413

theorem period_1_413 : Period clock1 413 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_413 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p413_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_413) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_413).overflow = false
    rw [c1p413_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_413) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_413).overflow = false
    rw [c1p413_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_413) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_413).overflow = false
    rw [c1p413_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_413) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_413).overflow = false
    rw [c1p413_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_413) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_413).overflow = false
    rw [c1p413_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_413) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_413).overflow = false
    rw [c1p413_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_413) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_413).overflow = false
    rw [c1p413_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_413) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_413).overflow = false
    rw [c1p413_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_413) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_413).overflow = false
    rw [c1p413_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_413) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_413).overflow = false
    rw [c1p413_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_413) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_413).overflow = false
    rw [c1p413_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_413) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_413).overflow = false
    rw [c1p413_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_413) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_413).overflow = false
    rw [c1p413_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 414. -/
def start_1_414 : Level := canon clock1 414

checkpoints c1p414 := sched1 from start_1_414

theorem period_1_414 : Period clock1 414 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_414 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p414_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_414) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_414).overflow = false
    rw [c1p414_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_414) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_414).overflow = false
    rw [c1p414_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_414) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_414).overflow = false
    rw [c1p414_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_414) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_414).overflow = false
    rw [c1p414_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_414) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_414).overflow = false
    rw [c1p414_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_414) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_414).overflow = false
    rw [c1p414_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_414) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_414).overflow = false
    rw [c1p414_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_414) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_414).overflow = false
    rw [c1p414_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_414) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_414).overflow = false
    rw [c1p414_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_414) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_414).overflow = false
    rw [c1p414_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_414) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_414).overflow = false
    rw [c1p414_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_414) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_414).overflow = false
    rw [c1p414_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_414) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_414).overflow = false
    rw [c1p414_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 415. -/
def start_1_415 : Level := canon clock1 415

checkpoints c1p415 := sched1 from start_1_415

theorem period_1_415 : Period clock1 415 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_415 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p415_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_415) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_415).overflow = false
    rw [c1p415_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_415) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_415).overflow = false
    rw [c1p415_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_415) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_415).overflow = false
    rw [c1p415_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_415) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_415).overflow = false
    rw [c1p415_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_415) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_415).overflow = false
    rw [c1p415_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_415) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_415).overflow = false
    rw [c1p415_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_415) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_415).overflow = false
    rw [c1p415_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_415) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_415).overflow = false
    rw [c1p415_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_415) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_415).overflow = false
    rw [c1p415_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_415) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_415).overflow = false
    rw [c1p415_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_415) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_415).overflow = false
    rw [c1p415_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_415) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_415).overflow = false
    rw [c1p415_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_415) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_415).overflow = false
    rw [c1p415_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 416. -/
def start_1_416 : Level := canon clock1 416

checkpoints c1p416 := sched1 from start_1_416

theorem period_1_416 : Period clock1 416 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_416 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p416_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_416) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_416).overflow = false
    rw [c1p416_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_416) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_416).overflow = false
    rw [c1p416_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_416) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_416).overflow = false
    rw [c1p416_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_416) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_416).overflow = false
    rw [c1p416_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_416) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_416).overflow = false
    rw [c1p416_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_416) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_416).overflow = false
    rw [c1p416_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_416) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_416).overflow = false
    rw [c1p416_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_416) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_416).overflow = false
    rw [c1p416_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_416) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_416).overflow = false
    rw [c1p416_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_416) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_416).overflow = false
    rw [c1p416_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_416) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_416).overflow = false
    rw [c1p416_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_416) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_416).overflow = false
    rw [c1p416_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_416) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_416).overflow = false
    rw [c1p416_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 417. -/
def start_1_417 : Level := canon clock1 417

checkpoints c1p417 := sched1 from start_1_417

theorem period_1_417 : Period clock1 417 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_417 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p417_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_417) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_417).overflow = false
    rw [c1p417_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_417) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_417).overflow = false
    rw [c1p417_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_417) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_417).overflow = false
    rw [c1p417_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_417) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_417).overflow = false
    rw [c1p417_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_417) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_417).overflow = false
    rw [c1p417_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_417) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_417).overflow = false
    rw [c1p417_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_417) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_417).overflow = false
    rw [c1p417_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_417) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_417).overflow = false
    rw [c1p417_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_417) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_417).overflow = false
    rw [c1p417_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_417) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_417).overflow = false
    rw [c1p417_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_417) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_417).overflow = false
    rw [c1p417_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_417) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_417).overflow = false
    rw [c1p417_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_417) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_417).overflow = false
    rw [c1p417_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 418. -/
def start_1_418 : Level := canon clock1 418

checkpoints c1p418 := sched1 from start_1_418

theorem period_1_418 : Period clock1 418 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_418 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p418_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_418) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_418).overflow = false
    rw [c1p418_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_418) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_418).overflow = false
    rw [c1p418_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_418) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_418).overflow = false
    rw [c1p418_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_418) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_418).overflow = false
    rw [c1p418_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_418) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_418).overflow = false
    rw [c1p418_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_418) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_418).overflow = false
    rw [c1p418_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_418) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_418).overflow = false
    rw [c1p418_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_418) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_418).overflow = false
    rw [c1p418_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_418) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_418).overflow = false
    rw [c1p418_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_418) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_418).overflow = false
    rw [c1p418_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_418) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_418).overflow = false
    rw [c1p418_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_418) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_418).overflow = false
    rw [c1p418_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_418) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_418).overflow = false
    rw [c1p418_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 419. -/
def start_1_419 : Level := canon clock1 419

checkpoints c1p419 := sched1 from start_1_419

theorem period_1_419 : Period clock1 419 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_419 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p419_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_419) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_419).overflow = false
    rw [c1p419_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_419) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_419).overflow = false
    rw [c1p419_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_419) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_419).overflow = false
    rw [c1p419_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_419) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_419).overflow = false
    rw [c1p419_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_419) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_419).overflow = false
    rw [c1p419_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_419) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_419).overflow = false
    rw [c1p419_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_419) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_419).overflow = false
    rw [c1p419_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_419) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_419).overflow = false
    rw [c1p419_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_419) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_419).overflow = false
    rw [c1p419_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_419) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_419).overflow = false
    rw [c1p419_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_419) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_419).overflow = false
    rw [c1p419_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_419) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_419).overflow = false
    rw [c1p419_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_419) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_419).overflow = false
    rw [c1p419_run_13]
    circuit_decide

theorem periods_1_390 (j : ℕ) (h1 : 390 ≤ j) (h2 : j < 420) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_390, period_1_391, period_1_392, period_1_393, period_1_394, period_1_395,
    period_1_396, period_1_397, period_1_398, period_1_399, period_1_400, period_1_401,
    period_1_402, period_1_403, period_1_404, period_1_405, period_1_406, period_1_407,
    period_1_408, period_1_409, period_1_410, period_1_411, period_1_412, period_1_413,
    period_1_414, period_1_415, period_1_416, period_1_417, period_1_418, period_1_419]

assert_standard_axioms periods_1_390

end Redstone.Exhaustive.HopperClock
