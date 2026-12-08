import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `480 ≤ j < 510` (`periods_1_480`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 480. -/
def start_1_480 : Level := canon clock1 480

checkpoints c1p480 := sched1 from start_1_480

theorem period_1_480 : Period clock1 480 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_480 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p480_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_480) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_480).overflow = false
    rw [c1p480_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_480) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_480).overflow = false
    rw [c1p480_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_480) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_480).overflow = false
    rw [c1p480_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_480) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_480).overflow = false
    rw [c1p480_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_480) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_480).overflow = false
    rw [c1p480_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_480) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_480).overflow = false
    rw [c1p480_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_480) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_480).overflow = false
    rw [c1p480_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_480) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_480).overflow = false
    rw [c1p480_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_480) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_480).overflow = false
    rw [c1p480_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_480) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_480).overflow = false
    rw [c1p480_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_480) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_480).overflow = false
    rw [c1p480_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_480) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_480).overflow = false
    rw [c1p480_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_480) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_480).overflow = false
    rw [c1p480_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 481. -/
def start_1_481 : Level := canon clock1 481

checkpoints c1p481 := sched1 from start_1_481

theorem period_1_481 : Period clock1 481 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_481 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p481_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_481) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_481).overflow = false
    rw [c1p481_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_481) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_481).overflow = false
    rw [c1p481_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_481) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_481).overflow = false
    rw [c1p481_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_481) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_481).overflow = false
    rw [c1p481_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_481) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_481).overflow = false
    rw [c1p481_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_481) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_481).overflow = false
    rw [c1p481_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_481) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_481).overflow = false
    rw [c1p481_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_481) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_481).overflow = false
    rw [c1p481_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_481) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_481).overflow = false
    rw [c1p481_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_481) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_481).overflow = false
    rw [c1p481_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_481) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_481).overflow = false
    rw [c1p481_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_481) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_481).overflow = false
    rw [c1p481_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_481) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_481).overflow = false
    rw [c1p481_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 482. -/
def start_1_482 : Level := canon clock1 482

checkpoints c1p482 := sched1 from start_1_482

theorem period_1_482 : Period clock1 482 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_482 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p482_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_482) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_482).overflow = false
    rw [c1p482_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_482) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_482).overflow = false
    rw [c1p482_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_482) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_482).overflow = false
    rw [c1p482_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_482) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_482).overflow = false
    rw [c1p482_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_482) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_482).overflow = false
    rw [c1p482_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_482) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_482).overflow = false
    rw [c1p482_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_482) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_482).overflow = false
    rw [c1p482_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_482) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_482).overflow = false
    rw [c1p482_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_482) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_482).overflow = false
    rw [c1p482_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_482) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_482).overflow = false
    rw [c1p482_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_482) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_482).overflow = false
    rw [c1p482_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_482) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_482).overflow = false
    rw [c1p482_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_482) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_482).overflow = false
    rw [c1p482_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 483. -/
def start_1_483 : Level := canon clock1 483

checkpoints c1p483 := sched1 from start_1_483

theorem period_1_483 : Period clock1 483 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_483 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p483_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_483) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_483).overflow = false
    rw [c1p483_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_483) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_483).overflow = false
    rw [c1p483_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_483) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_483).overflow = false
    rw [c1p483_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_483) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_483).overflow = false
    rw [c1p483_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_483) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_483).overflow = false
    rw [c1p483_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_483) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_483).overflow = false
    rw [c1p483_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_483) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_483).overflow = false
    rw [c1p483_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_483) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_483).overflow = false
    rw [c1p483_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_483) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_483).overflow = false
    rw [c1p483_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_483) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_483).overflow = false
    rw [c1p483_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_483) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_483).overflow = false
    rw [c1p483_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_483) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_483).overflow = false
    rw [c1p483_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_483) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_483).overflow = false
    rw [c1p483_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 484. -/
def start_1_484 : Level := canon clock1 484

checkpoints c1p484 := sched1 from start_1_484

theorem period_1_484 : Period clock1 484 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_484 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p484_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_484) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_484).overflow = false
    rw [c1p484_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_484) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_484).overflow = false
    rw [c1p484_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_484) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_484).overflow = false
    rw [c1p484_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_484) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_484).overflow = false
    rw [c1p484_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_484) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_484).overflow = false
    rw [c1p484_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_484) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_484).overflow = false
    rw [c1p484_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_484) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_484).overflow = false
    rw [c1p484_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_484) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_484).overflow = false
    rw [c1p484_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_484) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_484).overflow = false
    rw [c1p484_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_484) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_484).overflow = false
    rw [c1p484_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_484) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_484).overflow = false
    rw [c1p484_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_484) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_484).overflow = false
    rw [c1p484_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_484) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_484).overflow = false
    rw [c1p484_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 485. -/
def start_1_485 : Level := canon clock1 485

checkpoints c1p485 := sched1 from start_1_485

theorem period_1_485 : Period clock1 485 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_485 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p485_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_485) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_485).overflow = false
    rw [c1p485_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_485) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_485).overflow = false
    rw [c1p485_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_485) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_485).overflow = false
    rw [c1p485_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_485) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_485).overflow = false
    rw [c1p485_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_485) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_485).overflow = false
    rw [c1p485_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_485) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_485).overflow = false
    rw [c1p485_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_485) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_485).overflow = false
    rw [c1p485_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_485) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_485).overflow = false
    rw [c1p485_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_485) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_485).overflow = false
    rw [c1p485_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_485) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_485).overflow = false
    rw [c1p485_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_485) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_485).overflow = false
    rw [c1p485_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_485) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_485).overflow = false
    rw [c1p485_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_485) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_485).overflow = false
    rw [c1p485_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 486. -/
def start_1_486 : Level := canon clock1 486

checkpoints c1p486 := sched1 from start_1_486

theorem period_1_486 : Period clock1 486 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_486 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p486_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_486) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_486).overflow = false
    rw [c1p486_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_486) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_486).overflow = false
    rw [c1p486_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_486) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_486).overflow = false
    rw [c1p486_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_486) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_486).overflow = false
    rw [c1p486_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_486) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_486).overflow = false
    rw [c1p486_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_486) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_486).overflow = false
    rw [c1p486_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_486) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_486).overflow = false
    rw [c1p486_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_486) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_486).overflow = false
    rw [c1p486_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_486) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_486).overflow = false
    rw [c1p486_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_486) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_486).overflow = false
    rw [c1p486_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_486) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_486).overflow = false
    rw [c1p486_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_486) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_486).overflow = false
    rw [c1p486_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_486) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_486).overflow = false
    rw [c1p486_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 487. -/
def start_1_487 : Level := canon clock1 487

checkpoints c1p487 := sched1 from start_1_487

theorem period_1_487 : Period clock1 487 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_487 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p487_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_487) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_487).overflow = false
    rw [c1p487_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_487) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_487).overflow = false
    rw [c1p487_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_487) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_487).overflow = false
    rw [c1p487_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_487) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_487).overflow = false
    rw [c1p487_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_487) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_487).overflow = false
    rw [c1p487_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_487) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_487).overflow = false
    rw [c1p487_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_487) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_487).overflow = false
    rw [c1p487_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_487) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_487).overflow = false
    rw [c1p487_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_487) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_487).overflow = false
    rw [c1p487_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_487) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_487).overflow = false
    rw [c1p487_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_487) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_487).overflow = false
    rw [c1p487_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_487) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_487).overflow = false
    rw [c1p487_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_487) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_487).overflow = false
    rw [c1p487_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 488. -/
def start_1_488 : Level := canon clock1 488

checkpoints c1p488 := sched1 from start_1_488

theorem period_1_488 : Period clock1 488 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_488 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p488_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_488) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_488).overflow = false
    rw [c1p488_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_488) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_488).overflow = false
    rw [c1p488_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_488) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_488).overflow = false
    rw [c1p488_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_488) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_488).overflow = false
    rw [c1p488_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_488) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_488).overflow = false
    rw [c1p488_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_488) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_488).overflow = false
    rw [c1p488_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_488) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_488).overflow = false
    rw [c1p488_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_488) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_488).overflow = false
    rw [c1p488_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_488) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_488).overflow = false
    rw [c1p488_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_488) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_488).overflow = false
    rw [c1p488_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_488) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_488).overflow = false
    rw [c1p488_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_488) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_488).overflow = false
    rw [c1p488_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_488) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_488).overflow = false
    rw [c1p488_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 489. -/
def start_1_489 : Level := canon clock1 489

checkpoints c1p489 := sched1 from start_1_489

theorem period_1_489 : Period clock1 489 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_489 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p489_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_489) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_489).overflow = false
    rw [c1p489_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_489) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_489).overflow = false
    rw [c1p489_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_489) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_489).overflow = false
    rw [c1p489_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_489) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_489).overflow = false
    rw [c1p489_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_489) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_489).overflow = false
    rw [c1p489_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_489) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_489).overflow = false
    rw [c1p489_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_489) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_489).overflow = false
    rw [c1p489_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_489) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_489).overflow = false
    rw [c1p489_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_489) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_489).overflow = false
    rw [c1p489_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_489) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_489).overflow = false
    rw [c1p489_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_489) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_489).overflow = false
    rw [c1p489_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_489) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_489).overflow = false
    rw [c1p489_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_489) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_489).overflow = false
    rw [c1p489_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 490. -/
def start_1_490 : Level := canon clock1 490

checkpoints c1p490 := sched1 from start_1_490

theorem period_1_490 : Period clock1 490 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_490 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p490_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_490) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_490).overflow = false
    rw [c1p490_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_490) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_490).overflow = false
    rw [c1p490_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_490) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_490).overflow = false
    rw [c1p490_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_490) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_490).overflow = false
    rw [c1p490_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_490) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_490).overflow = false
    rw [c1p490_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_490) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_490).overflow = false
    rw [c1p490_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_490) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_490).overflow = false
    rw [c1p490_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_490) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_490).overflow = false
    rw [c1p490_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_490) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_490).overflow = false
    rw [c1p490_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_490) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_490).overflow = false
    rw [c1p490_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_490) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_490).overflow = false
    rw [c1p490_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_490) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_490).overflow = false
    rw [c1p490_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_490) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_490).overflow = false
    rw [c1p490_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 491. -/
def start_1_491 : Level := canon clock1 491

checkpoints c1p491 := sched1 from start_1_491

theorem period_1_491 : Period clock1 491 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_491 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p491_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_491) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_491).overflow = false
    rw [c1p491_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_491) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_491).overflow = false
    rw [c1p491_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_491) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_491).overflow = false
    rw [c1p491_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_491) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_491).overflow = false
    rw [c1p491_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_491) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_491).overflow = false
    rw [c1p491_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_491) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_491).overflow = false
    rw [c1p491_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_491) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_491).overflow = false
    rw [c1p491_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_491) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_491).overflow = false
    rw [c1p491_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_491) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_491).overflow = false
    rw [c1p491_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_491) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_491).overflow = false
    rw [c1p491_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_491) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_491).overflow = false
    rw [c1p491_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_491) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_491).overflow = false
    rw [c1p491_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_491) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_491).overflow = false
    rw [c1p491_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 492. -/
def start_1_492 : Level := canon clock1 492

checkpoints c1p492 := sched1 from start_1_492

theorem period_1_492 : Period clock1 492 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_492 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p492_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_492) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_492).overflow = false
    rw [c1p492_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_492) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_492).overflow = false
    rw [c1p492_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_492) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_492).overflow = false
    rw [c1p492_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_492) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_492).overflow = false
    rw [c1p492_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_492) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_492).overflow = false
    rw [c1p492_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_492) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_492).overflow = false
    rw [c1p492_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_492) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_492).overflow = false
    rw [c1p492_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_492) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_492).overflow = false
    rw [c1p492_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_492) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_492).overflow = false
    rw [c1p492_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_492) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_492).overflow = false
    rw [c1p492_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_492) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_492).overflow = false
    rw [c1p492_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_492) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_492).overflow = false
    rw [c1p492_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_492) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_492).overflow = false
    rw [c1p492_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 493. -/
def start_1_493 : Level := canon clock1 493

checkpoints c1p493 := sched1 from start_1_493

theorem period_1_493 : Period clock1 493 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_493 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p493_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_493) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_493).overflow = false
    rw [c1p493_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_493) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_493).overflow = false
    rw [c1p493_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_493) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_493).overflow = false
    rw [c1p493_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_493) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_493).overflow = false
    rw [c1p493_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_493) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_493).overflow = false
    rw [c1p493_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_493) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_493).overflow = false
    rw [c1p493_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_493) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_493).overflow = false
    rw [c1p493_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_493) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_493).overflow = false
    rw [c1p493_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_493) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_493).overflow = false
    rw [c1p493_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_493) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_493).overflow = false
    rw [c1p493_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_493) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_493).overflow = false
    rw [c1p493_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_493) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_493).overflow = false
    rw [c1p493_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_493) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_493).overflow = false
    rw [c1p493_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 494. -/
def start_1_494 : Level := canon clock1 494

checkpoints c1p494 := sched1 from start_1_494

theorem period_1_494 : Period clock1 494 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_494 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p494_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_494) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_494).overflow = false
    rw [c1p494_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_494) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_494).overflow = false
    rw [c1p494_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_494) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_494).overflow = false
    rw [c1p494_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_494) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_494).overflow = false
    rw [c1p494_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_494) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_494).overflow = false
    rw [c1p494_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_494) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_494).overflow = false
    rw [c1p494_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_494) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_494).overflow = false
    rw [c1p494_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_494) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_494).overflow = false
    rw [c1p494_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_494) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_494).overflow = false
    rw [c1p494_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_494) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_494).overflow = false
    rw [c1p494_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_494) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_494).overflow = false
    rw [c1p494_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_494) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_494).overflow = false
    rw [c1p494_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_494) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_494).overflow = false
    rw [c1p494_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 495. -/
def start_1_495 : Level := canon clock1 495

checkpoints c1p495 := sched1 from start_1_495

theorem period_1_495 : Period clock1 495 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_495 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p495_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_495) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_495).overflow = false
    rw [c1p495_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_495) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_495).overflow = false
    rw [c1p495_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_495) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_495).overflow = false
    rw [c1p495_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_495) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_495).overflow = false
    rw [c1p495_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_495) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_495).overflow = false
    rw [c1p495_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_495) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_495).overflow = false
    rw [c1p495_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_495) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_495).overflow = false
    rw [c1p495_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_495) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_495).overflow = false
    rw [c1p495_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_495) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_495).overflow = false
    rw [c1p495_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_495) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_495).overflow = false
    rw [c1p495_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_495) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_495).overflow = false
    rw [c1p495_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_495) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_495).overflow = false
    rw [c1p495_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_495) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_495).overflow = false
    rw [c1p495_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 496. -/
def start_1_496 : Level := canon clock1 496

checkpoints c1p496 := sched1 from start_1_496

theorem period_1_496 : Period clock1 496 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_496 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p496_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_496) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_496).overflow = false
    rw [c1p496_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_496) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_496).overflow = false
    rw [c1p496_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_496) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_496).overflow = false
    rw [c1p496_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_496) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_496).overflow = false
    rw [c1p496_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_496) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_496).overflow = false
    rw [c1p496_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_496) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_496).overflow = false
    rw [c1p496_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_496) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_496).overflow = false
    rw [c1p496_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_496) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_496).overflow = false
    rw [c1p496_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_496) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_496).overflow = false
    rw [c1p496_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_496) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_496).overflow = false
    rw [c1p496_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_496) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_496).overflow = false
    rw [c1p496_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_496) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_496).overflow = false
    rw [c1p496_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_496) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_496).overflow = false
    rw [c1p496_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 497. -/
def start_1_497 : Level := canon clock1 497

checkpoints c1p497 := sched1 from start_1_497

theorem period_1_497 : Period clock1 497 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_497 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p497_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_497) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_497).overflow = false
    rw [c1p497_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_497) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_497).overflow = false
    rw [c1p497_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_497) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_497).overflow = false
    rw [c1p497_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_497) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_497).overflow = false
    rw [c1p497_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_497) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_497).overflow = false
    rw [c1p497_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_497) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_497).overflow = false
    rw [c1p497_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_497) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_497).overflow = false
    rw [c1p497_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_497) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_497).overflow = false
    rw [c1p497_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_497) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_497).overflow = false
    rw [c1p497_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_497) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_497).overflow = false
    rw [c1p497_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_497) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_497).overflow = false
    rw [c1p497_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_497) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_497).overflow = false
    rw [c1p497_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_497) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_497).overflow = false
    rw [c1p497_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 498. -/
def start_1_498 : Level := canon clock1 498

checkpoints c1p498 := sched1 from start_1_498

theorem period_1_498 : Period clock1 498 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_498 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p498_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_498) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_498).overflow = false
    rw [c1p498_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_498) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_498).overflow = false
    rw [c1p498_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_498) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_498).overflow = false
    rw [c1p498_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_498) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_498).overflow = false
    rw [c1p498_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_498) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_498).overflow = false
    rw [c1p498_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_498) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_498).overflow = false
    rw [c1p498_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_498) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_498).overflow = false
    rw [c1p498_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_498) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_498).overflow = false
    rw [c1p498_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_498) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_498).overflow = false
    rw [c1p498_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_498) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_498).overflow = false
    rw [c1p498_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_498) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_498).overflow = false
    rw [c1p498_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_498) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_498).overflow = false
    rw [c1p498_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_498) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_498).overflow = false
    rw [c1p498_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 499. -/
def start_1_499 : Level := canon clock1 499

checkpoints c1p499 := sched1 from start_1_499

theorem period_1_499 : Period clock1 499 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_499 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p499_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_499) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_499).overflow = false
    rw [c1p499_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_499) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_499).overflow = false
    rw [c1p499_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_499) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_499).overflow = false
    rw [c1p499_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_499) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_499).overflow = false
    rw [c1p499_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_499) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_499).overflow = false
    rw [c1p499_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_499) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_499).overflow = false
    rw [c1p499_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_499) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_499).overflow = false
    rw [c1p499_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_499) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_499).overflow = false
    rw [c1p499_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_499) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_499).overflow = false
    rw [c1p499_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_499) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_499).overflow = false
    rw [c1p499_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_499) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_499).overflow = false
    rw [c1p499_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_499) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_499).overflow = false
    rw [c1p499_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_499) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_499).overflow = false
    rw [c1p499_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 500. -/
def start_1_500 : Level := canon clock1 500

checkpoints c1p500 := sched1 from start_1_500

theorem period_1_500 : Period clock1 500 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_500 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p500_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_500) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_500).overflow = false
    rw [c1p500_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_500) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_500).overflow = false
    rw [c1p500_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_500) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_500).overflow = false
    rw [c1p500_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_500) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_500).overflow = false
    rw [c1p500_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_500) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_500).overflow = false
    rw [c1p500_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_500) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_500).overflow = false
    rw [c1p500_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_500) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_500).overflow = false
    rw [c1p500_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_500) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_500).overflow = false
    rw [c1p500_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_500) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_500).overflow = false
    rw [c1p500_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_500) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_500).overflow = false
    rw [c1p500_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_500) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_500).overflow = false
    rw [c1p500_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_500) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_500).overflow = false
    rw [c1p500_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_500) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_500).overflow = false
    rw [c1p500_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 501. -/
def start_1_501 : Level := canon clock1 501

checkpoints c1p501 := sched1 from start_1_501

theorem period_1_501 : Period clock1 501 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_501 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p501_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_501) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_501).overflow = false
    rw [c1p501_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_501) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_501).overflow = false
    rw [c1p501_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_501) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_501).overflow = false
    rw [c1p501_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_501) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_501).overflow = false
    rw [c1p501_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_501) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_501).overflow = false
    rw [c1p501_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_501) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_501).overflow = false
    rw [c1p501_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_501) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_501).overflow = false
    rw [c1p501_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_501) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_501).overflow = false
    rw [c1p501_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_501) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_501).overflow = false
    rw [c1p501_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_501) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_501).overflow = false
    rw [c1p501_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_501) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_501).overflow = false
    rw [c1p501_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_501) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_501).overflow = false
    rw [c1p501_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_501) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_501).overflow = false
    rw [c1p501_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 502. -/
def start_1_502 : Level := canon clock1 502

checkpoints c1p502 := sched1 from start_1_502

theorem period_1_502 : Period clock1 502 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_502 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p502_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_502) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_502).overflow = false
    rw [c1p502_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_502) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_502).overflow = false
    rw [c1p502_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_502) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_502).overflow = false
    rw [c1p502_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_502) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_502).overflow = false
    rw [c1p502_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_502) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_502).overflow = false
    rw [c1p502_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_502) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_502).overflow = false
    rw [c1p502_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_502) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_502).overflow = false
    rw [c1p502_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_502) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_502).overflow = false
    rw [c1p502_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_502) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_502).overflow = false
    rw [c1p502_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_502) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_502).overflow = false
    rw [c1p502_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_502) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_502).overflow = false
    rw [c1p502_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_502) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_502).overflow = false
    rw [c1p502_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_502) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_502).overflow = false
    rw [c1p502_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 503. -/
def start_1_503 : Level := canon clock1 503

checkpoints c1p503 := sched1 from start_1_503

theorem period_1_503 : Period clock1 503 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_503 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p503_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_503) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_503).overflow = false
    rw [c1p503_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_503) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_503).overflow = false
    rw [c1p503_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_503) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_503).overflow = false
    rw [c1p503_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_503) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_503).overflow = false
    rw [c1p503_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_503) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_503).overflow = false
    rw [c1p503_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_503) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_503).overflow = false
    rw [c1p503_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_503) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_503).overflow = false
    rw [c1p503_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_503) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_503).overflow = false
    rw [c1p503_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_503) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_503).overflow = false
    rw [c1p503_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_503) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_503).overflow = false
    rw [c1p503_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_503) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_503).overflow = false
    rw [c1p503_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_503) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_503).overflow = false
    rw [c1p503_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_503) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_503).overflow = false
    rw [c1p503_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 504. -/
def start_1_504 : Level := canon clock1 504

checkpoints c1p504 := sched1 from start_1_504

theorem period_1_504 : Period clock1 504 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_504 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p504_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_504) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_504).overflow = false
    rw [c1p504_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_504) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_504).overflow = false
    rw [c1p504_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_504) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_504).overflow = false
    rw [c1p504_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_504) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_504).overflow = false
    rw [c1p504_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_504) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_504).overflow = false
    rw [c1p504_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_504) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_504).overflow = false
    rw [c1p504_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_504) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_504).overflow = false
    rw [c1p504_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_504) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_504).overflow = false
    rw [c1p504_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_504) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_504).overflow = false
    rw [c1p504_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_504) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_504).overflow = false
    rw [c1p504_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_504) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_504).overflow = false
    rw [c1p504_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_504) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_504).overflow = false
    rw [c1p504_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_504) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_504).overflow = false
    rw [c1p504_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 505. -/
def start_1_505 : Level := canon clock1 505

checkpoints c1p505 := sched1 from start_1_505

theorem period_1_505 : Period clock1 505 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_505 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p505_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_505) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_505).overflow = false
    rw [c1p505_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_505) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_505).overflow = false
    rw [c1p505_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_505) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_505).overflow = false
    rw [c1p505_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_505) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_505).overflow = false
    rw [c1p505_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_505) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_505).overflow = false
    rw [c1p505_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_505) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_505).overflow = false
    rw [c1p505_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_505) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_505).overflow = false
    rw [c1p505_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_505) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_505).overflow = false
    rw [c1p505_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_505) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_505).overflow = false
    rw [c1p505_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_505) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_505).overflow = false
    rw [c1p505_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_505) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_505).overflow = false
    rw [c1p505_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_505) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_505).overflow = false
    rw [c1p505_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_505) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_505).overflow = false
    rw [c1p505_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 506. -/
def start_1_506 : Level := canon clock1 506

checkpoints c1p506 := sched1 from start_1_506

theorem period_1_506 : Period clock1 506 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_506 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p506_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_506) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_506).overflow = false
    rw [c1p506_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_506) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_506).overflow = false
    rw [c1p506_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_506) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_506).overflow = false
    rw [c1p506_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_506) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_506).overflow = false
    rw [c1p506_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_506) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_506).overflow = false
    rw [c1p506_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_506) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_506).overflow = false
    rw [c1p506_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_506) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_506).overflow = false
    rw [c1p506_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_506) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_506).overflow = false
    rw [c1p506_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_506) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_506).overflow = false
    rw [c1p506_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_506) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_506).overflow = false
    rw [c1p506_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_506) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_506).overflow = false
    rw [c1p506_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_506) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_506).overflow = false
    rw [c1p506_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_506) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_506).overflow = false
    rw [c1p506_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 507. -/
def start_1_507 : Level := canon clock1 507

checkpoints c1p507 := sched1 from start_1_507

theorem period_1_507 : Period clock1 507 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_507 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p507_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_507) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_507).overflow = false
    rw [c1p507_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_507) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_507).overflow = false
    rw [c1p507_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_507) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_507).overflow = false
    rw [c1p507_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_507) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_507).overflow = false
    rw [c1p507_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_507) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_507).overflow = false
    rw [c1p507_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_507) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_507).overflow = false
    rw [c1p507_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_507) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_507).overflow = false
    rw [c1p507_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_507) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_507).overflow = false
    rw [c1p507_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_507) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_507).overflow = false
    rw [c1p507_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_507) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_507).overflow = false
    rw [c1p507_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_507) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_507).overflow = false
    rw [c1p507_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_507) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_507).overflow = false
    rw [c1p507_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_507) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_507).overflow = false
    rw [c1p507_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 508. -/
def start_1_508 : Level := canon clock1 508

checkpoints c1p508 := sched1 from start_1_508

theorem period_1_508 : Period clock1 508 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_508 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p508_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_508) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_508).overflow = false
    rw [c1p508_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_508) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_508).overflow = false
    rw [c1p508_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_508) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_508).overflow = false
    rw [c1p508_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_508) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_508).overflow = false
    rw [c1p508_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_508) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_508).overflow = false
    rw [c1p508_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_508) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_508).overflow = false
    rw [c1p508_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_508) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_508).overflow = false
    rw [c1p508_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_508) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_508).overflow = false
    rw [c1p508_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_508) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_508).overflow = false
    rw [c1p508_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_508) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_508).overflow = false
    rw [c1p508_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_508) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_508).overflow = false
    rw [c1p508_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_508) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_508).overflow = false
    rw [c1p508_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_508) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_508).overflow = false
    rw [c1p508_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 509. -/
def start_1_509 : Level := canon clock1 509

checkpoints c1p509 := sched1 from start_1_509

theorem period_1_509 : Period clock1 509 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_509 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p509_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_509) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_509).overflow = false
    rw [c1p509_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_509) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_509).overflow = false
    rw [c1p509_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_509) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_509).overflow = false
    rw [c1p509_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_509) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_509).overflow = false
    rw [c1p509_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_509) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_509).overflow = false
    rw [c1p509_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_509) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_509).overflow = false
    rw [c1p509_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_509) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_509).overflow = false
    rw [c1p509_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_509) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_509).overflow = false
    rw [c1p509_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_509) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_509).overflow = false
    rw [c1p509_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_509) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_509).overflow = false
    rw [c1p509_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_509) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_509).overflow = false
    rw [c1p509_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_509) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_509).overflow = false
    rw [c1p509_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_509) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_509).overflow = false
    rw [c1p509_run_13]
    circuit_decide

theorem periods_1_480 (j : ℕ) (h1 : 480 ≤ j) (h2 : j < 510) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_480, period_1_481, period_1_482, period_1_483, period_1_484, period_1_485,
    period_1_486, period_1_487, period_1_488, period_1_489, period_1_490, period_1_491,
    period_1_492, period_1_493, period_1_494, period_1_495, period_1_496, period_1_497,
    period_1_498, period_1_499, period_1_500, period_1_501, period_1_502, period_1_503,
    period_1_504, period_1_505, period_1_506, period_1_507, period_1_508, period_1_509]

assert_standard_axioms periods_1_480

end Redstone.Exhaustive.HopperClock
