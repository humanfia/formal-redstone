import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `480 ≤ j < 500` (`periods_2_480`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 480. -/
def start_2_480 : Level := canon clock2 480

checkpoints c2p480 := sched2 from start_2_480

theorem period_2_480 : Period clock2 480 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_480 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p480_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_480) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_480).overflow = false
    rw [c2p480_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_480) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_480).overflow = false
    rw [c2p480_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_480) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_480).overflow = false
    rw [c2p480_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_480) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_480).overflow = false
    rw [c2p480_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_480) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_480).overflow = false
    rw [c2p480_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_480) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_480).overflow = false
    rw [c2p480_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_480) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_480).overflow = false
    rw [c2p480_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_480) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_480).overflow = false
    rw [c2p480_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_480) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_480).overflow = false
    rw [c2p480_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_480) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_480).overflow = false
    rw [c2p480_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_480) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_480).overflow = false
    rw [c2p480_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_480) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_480).overflow = false
    rw [c2p480_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_480) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_480).overflow = false
    rw [c2p480_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_480) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_480).overflow = false
    rw [c2p480_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_480) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_480).overflow = false
    rw [c2p480_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_480) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_480).overflow = false
    rw [c2p480_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_480) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_480).overflow = false
    rw [c2p480_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_480) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_480).overflow = false
    rw [c2p480_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_480) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_480).overflow = false
    rw [c2p480_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 481. -/
def start_2_481 : Level := canon clock2 481

checkpoints c2p481 := sched2 from start_2_481

theorem period_2_481 : Period clock2 481 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_481 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p481_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_481) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_481).overflow = false
    rw [c2p481_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_481) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_481).overflow = false
    rw [c2p481_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_481) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_481).overflow = false
    rw [c2p481_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_481) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_481).overflow = false
    rw [c2p481_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_481) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_481).overflow = false
    rw [c2p481_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_481) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_481).overflow = false
    rw [c2p481_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_481) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_481).overflow = false
    rw [c2p481_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_481) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_481).overflow = false
    rw [c2p481_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_481) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_481).overflow = false
    rw [c2p481_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_481) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_481).overflow = false
    rw [c2p481_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_481) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_481).overflow = false
    rw [c2p481_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_481) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_481).overflow = false
    rw [c2p481_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_481) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_481).overflow = false
    rw [c2p481_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_481) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_481).overflow = false
    rw [c2p481_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_481) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_481).overflow = false
    rw [c2p481_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_481) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_481).overflow = false
    rw [c2p481_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_481) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_481).overflow = false
    rw [c2p481_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_481) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_481).overflow = false
    rw [c2p481_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_481) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_481).overflow = false
    rw [c2p481_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 482. -/
def start_2_482 : Level := canon clock2 482

checkpoints c2p482 := sched2 from start_2_482

theorem period_2_482 : Period clock2 482 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_482 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p482_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_482) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_482).overflow = false
    rw [c2p482_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_482) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_482).overflow = false
    rw [c2p482_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_482) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_482).overflow = false
    rw [c2p482_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_482) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_482).overflow = false
    rw [c2p482_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_482) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_482).overflow = false
    rw [c2p482_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_482) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_482).overflow = false
    rw [c2p482_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_482) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_482).overflow = false
    rw [c2p482_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_482) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_482).overflow = false
    rw [c2p482_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_482) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_482).overflow = false
    rw [c2p482_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_482) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_482).overflow = false
    rw [c2p482_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_482) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_482).overflow = false
    rw [c2p482_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_482) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_482).overflow = false
    rw [c2p482_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_482) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_482).overflow = false
    rw [c2p482_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_482) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_482).overflow = false
    rw [c2p482_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_482) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_482).overflow = false
    rw [c2p482_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_482) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_482).overflow = false
    rw [c2p482_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_482) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_482).overflow = false
    rw [c2p482_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_482) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_482).overflow = false
    rw [c2p482_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_482) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_482).overflow = false
    rw [c2p482_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 483. -/
def start_2_483 : Level := canon clock2 483

checkpoints c2p483 := sched2 from start_2_483

theorem period_2_483 : Period clock2 483 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_483 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p483_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_483) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_483).overflow = false
    rw [c2p483_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_483) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_483).overflow = false
    rw [c2p483_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_483) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_483).overflow = false
    rw [c2p483_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_483) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_483).overflow = false
    rw [c2p483_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_483) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_483).overflow = false
    rw [c2p483_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_483) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_483).overflow = false
    rw [c2p483_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_483) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_483).overflow = false
    rw [c2p483_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_483) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_483).overflow = false
    rw [c2p483_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_483) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_483).overflow = false
    rw [c2p483_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_483) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_483).overflow = false
    rw [c2p483_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_483) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_483).overflow = false
    rw [c2p483_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_483) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_483).overflow = false
    rw [c2p483_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_483) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_483).overflow = false
    rw [c2p483_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_483) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_483).overflow = false
    rw [c2p483_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_483) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_483).overflow = false
    rw [c2p483_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_483) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_483).overflow = false
    rw [c2p483_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_483) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_483).overflow = false
    rw [c2p483_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_483) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_483).overflow = false
    rw [c2p483_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_483) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_483).overflow = false
    rw [c2p483_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 484. -/
def start_2_484 : Level := canon clock2 484

checkpoints c2p484 := sched2 from start_2_484

theorem period_2_484 : Period clock2 484 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_484 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p484_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_484) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_484).overflow = false
    rw [c2p484_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_484) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_484).overflow = false
    rw [c2p484_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_484) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_484).overflow = false
    rw [c2p484_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_484) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_484).overflow = false
    rw [c2p484_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_484) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_484).overflow = false
    rw [c2p484_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_484) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_484).overflow = false
    rw [c2p484_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_484) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_484).overflow = false
    rw [c2p484_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_484) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_484).overflow = false
    rw [c2p484_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_484) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_484).overflow = false
    rw [c2p484_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_484) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_484).overflow = false
    rw [c2p484_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_484) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_484).overflow = false
    rw [c2p484_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_484) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_484).overflow = false
    rw [c2p484_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_484) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_484).overflow = false
    rw [c2p484_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_484) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_484).overflow = false
    rw [c2p484_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_484) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_484).overflow = false
    rw [c2p484_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_484) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_484).overflow = false
    rw [c2p484_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_484) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_484).overflow = false
    rw [c2p484_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_484) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_484).overflow = false
    rw [c2p484_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_484) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_484).overflow = false
    rw [c2p484_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 485. -/
def start_2_485 : Level := canon clock2 485

checkpoints c2p485 := sched2 from start_2_485

theorem period_2_485 : Period clock2 485 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_485 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p485_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_485) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_485).overflow = false
    rw [c2p485_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_485) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_485).overflow = false
    rw [c2p485_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_485) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_485).overflow = false
    rw [c2p485_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_485) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_485).overflow = false
    rw [c2p485_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_485) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_485).overflow = false
    rw [c2p485_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_485) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_485).overflow = false
    rw [c2p485_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_485) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_485).overflow = false
    rw [c2p485_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_485) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_485).overflow = false
    rw [c2p485_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_485) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_485).overflow = false
    rw [c2p485_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_485) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_485).overflow = false
    rw [c2p485_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_485) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_485).overflow = false
    rw [c2p485_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_485) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_485).overflow = false
    rw [c2p485_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_485) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_485).overflow = false
    rw [c2p485_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_485) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_485).overflow = false
    rw [c2p485_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_485) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_485).overflow = false
    rw [c2p485_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_485) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_485).overflow = false
    rw [c2p485_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_485) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_485).overflow = false
    rw [c2p485_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_485) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_485).overflow = false
    rw [c2p485_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_485) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_485).overflow = false
    rw [c2p485_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 486. -/
def start_2_486 : Level := canon clock2 486

checkpoints c2p486 := sched2 from start_2_486

theorem period_2_486 : Period clock2 486 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_486 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p486_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_486) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_486).overflow = false
    rw [c2p486_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_486) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_486).overflow = false
    rw [c2p486_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_486) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_486).overflow = false
    rw [c2p486_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_486) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_486).overflow = false
    rw [c2p486_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_486) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_486).overflow = false
    rw [c2p486_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_486) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_486).overflow = false
    rw [c2p486_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_486) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_486).overflow = false
    rw [c2p486_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_486) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_486).overflow = false
    rw [c2p486_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_486) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_486).overflow = false
    rw [c2p486_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_486) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_486).overflow = false
    rw [c2p486_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_486) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_486).overflow = false
    rw [c2p486_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_486) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_486).overflow = false
    rw [c2p486_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_486) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_486).overflow = false
    rw [c2p486_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_486) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_486).overflow = false
    rw [c2p486_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_486) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_486).overflow = false
    rw [c2p486_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_486) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_486).overflow = false
    rw [c2p486_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_486) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_486).overflow = false
    rw [c2p486_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_486) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_486).overflow = false
    rw [c2p486_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_486) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_486).overflow = false
    rw [c2p486_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 487. -/
def start_2_487 : Level := canon clock2 487

checkpoints c2p487 := sched2 from start_2_487

theorem period_2_487 : Period clock2 487 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_487 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p487_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_487) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_487).overflow = false
    rw [c2p487_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_487) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_487).overflow = false
    rw [c2p487_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_487) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_487).overflow = false
    rw [c2p487_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_487) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_487).overflow = false
    rw [c2p487_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_487) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_487).overflow = false
    rw [c2p487_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_487) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_487).overflow = false
    rw [c2p487_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_487) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_487).overflow = false
    rw [c2p487_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_487) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_487).overflow = false
    rw [c2p487_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_487) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_487).overflow = false
    rw [c2p487_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_487) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_487).overflow = false
    rw [c2p487_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_487) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_487).overflow = false
    rw [c2p487_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_487) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_487).overflow = false
    rw [c2p487_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_487) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_487).overflow = false
    rw [c2p487_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_487) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_487).overflow = false
    rw [c2p487_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_487) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_487).overflow = false
    rw [c2p487_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_487) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_487).overflow = false
    rw [c2p487_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_487) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_487).overflow = false
    rw [c2p487_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_487) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_487).overflow = false
    rw [c2p487_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_487) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_487).overflow = false
    rw [c2p487_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 488. -/
def start_2_488 : Level := canon clock2 488

checkpoints c2p488 := sched2 from start_2_488

theorem period_2_488 : Period clock2 488 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_488 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p488_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_488) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_488).overflow = false
    rw [c2p488_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_488) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_488).overflow = false
    rw [c2p488_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_488) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_488).overflow = false
    rw [c2p488_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_488) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_488).overflow = false
    rw [c2p488_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_488) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_488).overflow = false
    rw [c2p488_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_488) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_488).overflow = false
    rw [c2p488_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_488) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_488).overflow = false
    rw [c2p488_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_488) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_488).overflow = false
    rw [c2p488_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_488) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_488).overflow = false
    rw [c2p488_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_488) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_488).overflow = false
    rw [c2p488_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_488) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_488).overflow = false
    rw [c2p488_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_488) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_488).overflow = false
    rw [c2p488_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_488) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_488).overflow = false
    rw [c2p488_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_488) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_488).overflow = false
    rw [c2p488_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_488) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_488).overflow = false
    rw [c2p488_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_488) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_488).overflow = false
    rw [c2p488_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_488) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_488).overflow = false
    rw [c2p488_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_488) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_488).overflow = false
    rw [c2p488_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_488) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_488).overflow = false
    rw [c2p488_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 489. -/
def start_2_489 : Level := canon clock2 489

checkpoints c2p489 := sched2 from start_2_489

theorem period_2_489 : Period clock2 489 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_489 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p489_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_489) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_489).overflow = false
    rw [c2p489_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_489) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_489).overflow = false
    rw [c2p489_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_489) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_489).overflow = false
    rw [c2p489_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_489) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_489).overflow = false
    rw [c2p489_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_489) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_489).overflow = false
    rw [c2p489_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_489) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_489).overflow = false
    rw [c2p489_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_489) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_489).overflow = false
    rw [c2p489_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_489) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_489).overflow = false
    rw [c2p489_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_489) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_489).overflow = false
    rw [c2p489_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_489) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_489).overflow = false
    rw [c2p489_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_489) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_489).overflow = false
    rw [c2p489_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_489) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_489).overflow = false
    rw [c2p489_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_489) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_489).overflow = false
    rw [c2p489_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_489) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_489).overflow = false
    rw [c2p489_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_489) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_489).overflow = false
    rw [c2p489_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_489) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_489).overflow = false
    rw [c2p489_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_489) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_489).overflow = false
    rw [c2p489_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_489) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_489).overflow = false
    rw [c2p489_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_489) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_489).overflow = false
    rw [c2p489_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 490. -/
def start_2_490 : Level := canon clock2 490

checkpoints c2p490 := sched2 from start_2_490

theorem period_2_490 : Period clock2 490 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_490 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p490_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_490) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_490).overflow = false
    rw [c2p490_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_490) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_490).overflow = false
    rw [c2p490_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_490) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_490).overflow = false
    rw [c2p490_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_490) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_490).overflow = false
    rw [c2p490_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_490) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_490).overflow = false
    rw [c2p490_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_490) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_490).overflow = false
    rw [c2p490_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_490) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_490).overflow = false
    rw [c2p490_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_490) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_490).overflow = false
    rw [c2p490_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_490) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_490).overflow = false
    rw [c2p490_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_490) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_490).overflow = false
    rw [c2p490_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_490) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_490).overflow = false
    rw [c2p490_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_490) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_490).overflow = false
    rw [c2p490_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_490) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_490).overflow = false
    rw [c2p490_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_490) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_490).overflow = false
    rw [c2p490_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_490) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_490).overflow = false
    rw [c2p490_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_490) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_490).overflow = false
    rw [c2p490_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_490) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_490).overflow = false
    rw [c2p490_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_490) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_490).overflow = false
    rw [c2p490_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_490) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_490).overflow = false
    rw [c2p490_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 491. -/
def start_2_491 : Level := canon clock2 491

checkpoints c2p491 := sched2 from start_2_491

theorem period_2_491 : Period clock2 491 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_491 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p491_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_491) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_491).overflow = false
    rw [c2p491_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_491) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_491).overflow = false
    rw [c2p491_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_491) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_491).overflow = false
    rw [c2p491_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_491) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_491).overflow = false
    rw [c2p491_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_491) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_491).overflow = false
    rw [c2p491_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_491) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_491).overflow = false
    rw [c2p491_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_491) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_491).overflow = false
    rw [c2p491_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_491) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_491).overflow = false
    rw [c2p491_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_491) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_491).overflow = false
    rw [c2p491_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_491) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_491).overflow = false
    rw [c2p491_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_491) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_491).overflow = false
    rw [c2p491_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_491) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_491).overflow = false
    rw [c2p491_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_491) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_491).overflow = false
    rw [c2p491_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_491) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_491).overflow = false
    rw [c2p491_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_491) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_491).overflow = false
    rw [c2p491_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_491) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_491).overflow = false
    rw [c2p491_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_491) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_491).overflow = false
    rw [c2p491_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_491) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_491).overflow = false
    rw [c2p491_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_491) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_491).overflow = false
    rw [c2p491_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 492. -/
def start_2_492 : Level := canon clock2 492

checkpoints c2p492 := sched2 from start_2_492

theorem period_2_492 : Period clock2 492 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_492 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p492_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_492) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_492).overflow = false
    rw [c2p492_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_492) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_492).overflow = false
    rw [c2p492_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_492) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_492).overflow = false
    rw [c2p492_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_492) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_492).overflow = false
    rw [c2p492_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_492) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_492).overflow = false
    rw [c2p492_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_492) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_492).overflow = false
    rw [c2p492_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_492) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_492).overflow = false
    rw [c2p492_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_492) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_492).overflow = false
    rw [c2p492_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_492) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_492).overflow = false
    rw [c2p492_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_492) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_492).overflow = false
    rw [c2p492_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_492) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_492).overflow = false
    rw [c2p492_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_492) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_492).overflow = false
    rw [c2p492_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_492) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_492).overflow = false
    rw [c2p492_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_492) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_492).overflow = false
    rw [c2p492_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_492) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_492).overflow = false
    rw [c2p492_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_492) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_492).overflow = false
    rw [c2p492_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_492) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_492).overflow = false
    rw [c2p492_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_492) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_492).overflow = false
    rw [c2p492_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_492) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_492).overflow = false
    rw [c2p492_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 493. -/
def start_2_493 : Level := canon clock2 493

checkpoints c2p493 := sched2 from start_2_493

theorem period_2_493 : Period clock2 493 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_493 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p493_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_493) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_493).overflow = false
    rw [c2p493_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_493) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_493).overflow = false
    rw [c2p493_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_493) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_493).overflow = false
    rw [c2p493_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_493) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_493).overflow = false
    rw [c2p493_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_493) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_493).overflow = false
    rw [c2p493_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_493) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_493).overflow = false
    rw [c2p493_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_493) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_493).overflow = false
    rw [c2p493_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_493) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_493).overflow = false
    rw [c2p493_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_493) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_493).overflow = false
    rw [c2p493_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_493) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_493).overflow = false
    rw [c2p493_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_493) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_493).overflow = false
    rw [c2p493_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_493) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_493).overflow = false
    rw [c2p493_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_493) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_493).overflow = false
    rw [c2p493_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_493) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_493).overflow = false
    rw [c2p493_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_493) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_493).overflow = false
    rw [c2p493_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_493) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_493).overflow = false
    rw [c2p493_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_493) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_493).overflow = false
    rw [c2p493_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_493) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_493).overflow = false
    rw [c2p493_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_493) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_493).overflow = false
    rw [c2p493_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 494. -/
def start_2_494 : Level := canon clock2 494

checkpoints c2p494 := sched2 from start_2_494

theorem period_2_494 : Period clock2 494 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_494 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p494_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_494) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_494).overflow = false
    rw [c2p494_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_494) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_494).overflow = false
    rw [c2p494_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_494) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_494).overflow = false
    rw [c2p494_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_494) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_494).overflow = false
    rw [c2p494_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_494) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_494).overflow = false
    rw [c2p494_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_494) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_494).overflow = false
    rw [c2p494_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_494) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_494).overflow = false
    rw [c2p494_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_494) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_494).overflow = false
    rw [c2p494_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_494) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_494).overflow = false
    rw [c2p494_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_494) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_494).overflow = false
    rw [c2p494_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_494) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_494).overflow = false
    rw [c2p494_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_494) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_494).overflow = false
    rw [c2p494_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_494) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_494).overflow = false
    rw [c2p494_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_494) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_494).overflow = false
    rw [c2p494_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_494) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_494).overflow = false
    rw [c2p494_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_494) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_494).overflow = false
    rw [c2p494_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_494) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_494).overflow = false
    rw [c2p494_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_494) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_494).overflow = false
    rw [c2p494_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_494) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_494).overflow = false
    rw [c2p494_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 495. -/
def start_2_495 : Level := canon clock2 495

checkpoints c2p495 := sched2 from start_2_495

theorem period_2_495 : Period clock2 495 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_495 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p495_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_495) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_495).overflow = false
    rw [c2p495_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_495) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_495).overflow = false
    rw [c2p495_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_495) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_495).overflow = false
    rw [c2p495_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_495) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_495).overflow = false
    rw [c2p495_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_495) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_495).overflow = false
    rw [c2p495_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_495) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_495).overflow = false
    rw [c2p495_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_495) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_495).overflow = false
    rw [c2p495_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_495) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_495).overflow = false
    rw [c2p495_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_495) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_495).overflow = false
    rw [c2p495_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_495) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_495).overflow = false
    rw [c2p495_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_495) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_495).overflow = false
    rw [c2p495_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_495) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_495).overflow = false
    rw [c2p495_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_495) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_495).overflow = false
    rw [c2p495_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_495) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_495).overflow = false
    rw [c2p495_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_495) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_495).overflow = false
    rw [c2p495_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_495) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_495).overflow = false
    rw [c2p495_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_495) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_495).overflow = false
    rw [c2p495_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_495) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_495).overflow = false
    rw [c2p495_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_495) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_495).overflow = false
    rw [c2p495_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 496. -/
def start_2_496 : Level := canon clock2 496

checkpoints c2p496 := sched2 from start_2_496

theorem period_2_496 : Period clock2 496 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_496 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p496_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_496) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_496).overflow = false
    rw [c2p496_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_496) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_496).overflow = false
    rw [c2p496_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_496) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_496).overflow = false
    rw [c2p496_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_496) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_496).overflow = false
    rw [c2p496_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_496) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_496).overflow = false
    rw [c2p496_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_496) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_496).overflow = false
    rw [c2p496_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_496) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_496).overflow = false
    rw [c2p496_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_496) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_496).overflow = false
    rw [c2p496_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_496) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_496).overflow = false
    rw [c2p496_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_496) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_496).overflow = false
    rw [c2p496_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_496) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_496).overflow = false
    rw [c2p496_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_496) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_496).overflow = false
    rw [c2p496_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_496) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_496).overflow = false
    rw [c2p496_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_496) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_496).overflow = false
    rw [c2p496_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_496) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_496).overflow = false
    rw [c2p496_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_496) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_496).overflow = false
    rw [c2p496_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_496) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_496).overflow = false
    rw [c2p496_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_496) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_496).overflow = false
    rw [c2p496_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_496) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_496).overflow = false
    rw [c2p496_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 497. -/
def start_2_497 : Level := canon clock2 497

checkpoints c2p497 := sched2 from start_2_497

theorem period_2_497 : Period clock2 497 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_497 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p497_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_497) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_497).overflow = false
    rw [c2p497_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_497) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_497).overflow = false
    rw [c2p497_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_497) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_497).overflow = false
    rw [c2p497_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_497) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_497).overflow = false
    rw [c2p497_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_497) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_497).overflow = false
    rw [c2p497_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_497) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_497).overflow = false
    rw [c2p497_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_497) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_497).overflow = false
    rw [c2p497_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_497) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_497).overflow = false
    rw [c2p497_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_497) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_497).overflow = false
    rw [c2p497_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_497) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_497).overflow = false
    rw [c2p497_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_497) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_497).overflow = false
    rw [c2p497_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_497) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_497).overflow = false
    rw [c2p497_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_497) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_497).overflow = false
    rw [c2p497_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_497) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_497).overflow = false
    rw [c2p497_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_497) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_497).overflow = false
    rw [c2p497_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_497) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_497).overflow = false
    rw [c2p497_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_497) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_497).overflow = false
    rw [c2p497_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_497) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_497).overflow = false
    rw [c2p497_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_497) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_497).overflow = false
    rw [c2p497_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 498. -/
def start_2_498 : Level := canon clock2 498

checkpoints c2p498 := sched2 from start_2_498

theorem period_2_498 : Period clock2 498 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_498 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p498_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_498) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_498).overflow = false
    rw [c2p498_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_498) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_498).overflow = false
    rw [c2p498_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_498) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_498).overflow = false
    rw [c2p498_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_498) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_498).overflow = false
    rw [c2p498_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_498) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_498).overflow = false
    rw [c2p498_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_498) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_498).overflow = false
    rw [c2p498_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_498) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_498).overflow = false
    rw [c2p498_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_498) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_498).overflow = false
    rw [c2p498_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_498) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_498).overflow = false
    rw [c2p498_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_498) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_498).overflow = false
    rw [c2p498_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_498) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_498).overflow = false
    rw [c2p498_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_498) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_498).overflow = false
    rw [c2p498_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_498) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_498).overflow = false
    rw [c2p498_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_498) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_498).overflow = false
    rw [c2p498_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_498) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_498).overflow = false
    rw [c2p498_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_498) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_498).overflow = false
    rw [c2p498_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_498) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_498).overflow = false
    rw [c2p498_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_498) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_498).overflow = false
    rw [c2p498_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_498) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_498).overflow = false
    rw [c2p498_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 499. -/
def start_2_499 : Level := canon clock2 499

checkpoints c2p499 := sched2 from start_2_499

theorem period_2_499 : Period clock2 499 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_499 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p499_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_499) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_499).overflow = false
    rw [c2p499_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_499) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_499).overflow = false
    rw [c2p499_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_499) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_499).overflow = false
    rw [c2p499_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_499) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_499).overflow = false
    rw [c2p499_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_499) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_499).overflow = false
    rw [c2p499_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_499) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_499).overflow = false
    rw [c2p499_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_499) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_499).overflow = false
    rw [c2p499_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_499) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_499).overflow = false
    rw [c2p499_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_499) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_499).overflow = false
    rw [c2p499_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_499) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_499).overflow = false
    rw [c2p499_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_499) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_499).overflow = false
    rw [c2p499_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_499) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_499).overflow = false
    rw [c2p499_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_499) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_499).overflow = false
    rw [c2p499_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_499) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_499).overflow = false
    rw [c2p499_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_499) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_499).overflow = false
    rw [c2p499_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_499) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_499).overflow = false
    rw [c2p499_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_499) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_499).overflow = false
    rw [c2p499_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_499) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_499).overflow = false
    rw [c2p499_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_499) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_499).overflow = false
    rw [c2p499_run_19]
    circuit_decide

theorem periods_2_480 (j : ℕ) (h1 : 480 ≤ j) (h2 : j < 500) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_480, period_2_481, period_2_482, period_2_483, period_2_484, period_2_485,
    period_2_486, period_2_487, period_2_488, period_2_489, period_2_490, period_2_491,
    period_2_492, period_2_493, period_2_494, period_2_495, period_2_496, period_2_497,
    period_2_498, period_2_499]

assert_standard_axioms periods_2_480

end Redstone.Exhaustive.HopperClock
