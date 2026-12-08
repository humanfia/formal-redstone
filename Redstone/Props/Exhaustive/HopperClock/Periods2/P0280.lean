import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `280 ≤ j < 300` (`periods_2_280`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 280. -/
def start_2_280 : Level := canon clock2 280

checkpoints c2p280 := sched2 from start_2_280

theorem period_2_280 : Period clock2 280 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_280 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p280_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_280) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_280).overflow = false
    rw [c2p280_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_280) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_280).overflow = false
    rw [c2p280_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_280) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_280).overflow = false
    rw [c2p280_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_280) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_280).overflow = false
    rw [c2p280_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_280) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_280).overflow = false
    rw [c2p280_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_280) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_280).overflow = false
    rw [c2p280_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_280) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_280).overflow = false
    rw [c2p280_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_280) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_280).overflow = false
    rw [c2p280_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_280) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_280).overflow = false
    rw [c2p280_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_280) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_280).overflow = false
    rw [c2p280_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_280) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_280).overflow = false
    rw [c2p280_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_280) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_280).overflow = false
    rw [c2p280_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_280) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_280).overflow = false
    rw [c2p280_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_280) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_280).overflow = false
    rw [c2p280_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_280) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_280).overflow = false
    rw [c2p280_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_280) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_280).overflow = false
    rw [c2p280_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_280) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_280).overflow = false
    rw [c2p280_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_280) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_280).overflow = false
    rw [c2p280_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_280) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_280).overflow = false
    rw [c2p280_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 281. -/
def start_2_281 : Level := canon clock2 281

checkpoints c2p281 := sched2 from start_2_281

theorem period_2_281 : Period clock2 281 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_281 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p281_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_281) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_281).overflow = false
    rw [c2p281_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_281) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_281).overflow = false
    rw [c2p281_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_281) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_281).overflow = false
    rw [c2p281_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_281) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_281).overflow = false
    rw [c2p281_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_281) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_281).overflow = false
    rw [c2p281_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_281) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_281).overflow = false
    rw [c2p281_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_281) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_281).overflow = false
    rw [c2p281_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_281) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_281).overflow = false
    rw [c2p281_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_281) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_281).overflow = false
    rw [c2p281_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_281) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_281).overflow = false
    rw [c2p281_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_281) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_281).overflow = false
    rw [c2p281_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_281) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_281).overflow = false
    rw [c2p281_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_281) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_281).overflow = false
    rw [c2p281_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_281) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_281).overflow = false
    rw [c2p281_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_281) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_281).overflow = false
    rw [c2p281_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_281) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_281).overflow = false
    rw [c2p281_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_281) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_281).overflow = false
    rw [c2p281_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_281) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_281).overflow = false
    rw [c2p281_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_281) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_281).overflow = false
    rw [c2p281_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 282. -/
def start_2_282 : Level := canon clock2 282

checkpoints c2p282 := sched2 from start_2_282

theorem period_2_282 : Period clock2 282 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_282 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p282_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_282) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_282).overflow = false
    rw [c2p282_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_282) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_282).overflow = false
    rw [c2p282_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_282) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_282).overflow = false
    rw [c2p282_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_282) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_282).overflow = false
    rw [c2p282_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_282) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_282).overflow = false
    rw [c2p282_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_282) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_282).overflow = false
    rw [c2p282_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_282) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_282).overflow = false
    rw [c2p282_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_282) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_282).overflow = false
    rw [c2p282_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_282) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_282).overflow = false
    rw [c2p282_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_282) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_282).overflow = false
    rw [c2p282_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_282) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_282).overflow = false
    rw [c2p282_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_282) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_282).overflow = false
    rw [c2p282_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_282) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_282).overflow = false
    rw [c2p282_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_282) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_282).overflow = false
    rw [c2p282_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_282) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_282).overflow = false
    rw [c2p282_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_282) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_282).overflow = false
    rw [c2p282_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_282) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_282).overflow = false
    rw [c2p282_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_282) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_282).overflow = false
    rw [c2p282_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_282) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_282).overflow = false
    rw [c2p282_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 283. -/
def start_2_283 : Level := canon clock2 283

checkpoints c2p283 := sched2 from start_2_283

theorem period_2_283 : Period clock2 283 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_283 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p283_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_283) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_283).overflow = false
    rw [c2p283_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_283) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_283).overflow = false
    rw [c2p283_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_283) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_283).overflow = false
    rw [c2p283_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_283) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_283).overflow = false
    rw [c2p283_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_283) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_283).overflow = false
    rw [c2p283_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_283) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_283).overflow = false
    rw [c2p283_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_283) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_283).overflow = false
    rw [c2p283_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_283) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_283).overflow = false
    rw [c2p283_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_283) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_283).overflow = false
    rw [c2p283_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_283) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_283).overflow = false
    rw [c2p283_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_283) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_283).overflow = false
    rw [c2p283_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_283) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_283).overflow = false
    rw [c2p283_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_283) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_283).overflow = false
    rw [c2p283_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_283) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_283).overflow = false
    rw [c2p283_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_283) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_283).overflow = false
    rw [c2p283_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_283) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_283).overflow = false
    rw [c2p283_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_283) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_283).overflow = false
    rw [c2p283_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_283) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_283).overflow = false
    rw [c2p283_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_283) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_283).overflow = false
    rw [c2p283_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 284. -/
def start_2_284 : Level := canon clock2 284

checkpoints c2p284 := sched2 from start_2_284

theorem period_2_284 : Period clock2 284 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_284 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p284_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_284) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_284).overflow = false
    rw [c2p284_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_284) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_284).overflow = false
    rw [c2p284_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_284) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_284).overflow = false
    rw [c2p284_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_284) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_284).overflow = false
    rw [c2p284_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_284) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_284).overflow = false
    rw [c2p284_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_284) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_284).overflow = false
    rw [c2p284_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_284) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_284).overflow = false
    rw [c2p284_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_284) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_284).overflow = false
    rw [c2p284_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_284) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_284).overflow = false
    rw [c2p284_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_284) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_284).overflow = false
    rw [c2p284_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_284) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_284).overflow = false
    rw [c2p284_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_284) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_284).overflow = false
    rw [c2p284_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_284) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_284).overflow = false
    rw [c2p284_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_284) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_284).overflow = false
    rw [c2p284_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_284) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_284).overflow = false
    rw [c2p284_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_284) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_284).overflow = false
    rw [c2p284_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_284) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_284).overflow = false
    rw [c2p284_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_284) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_284).overflow = false
    rw [c2p284_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_284) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_284).overflow = false
    rw [c2p284_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 285. -/
def start_2_285 : Level := canon clock2 285

checkpoints c2p285 := sched2 from start_2_285

theorem period_2_285 : Period clock2 285 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_285 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p285_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_285) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_285).overflow = false
    rw [c2p285_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_285) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_285).overflow = false
    rw [c2p285_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_285) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_285).overflow = false
    rw [c2p285_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_285) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_285).overflow = false
    rw [c2p285_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_285) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_285).overflow = false
    rw [c2p285_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_285) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_285).overflow = false
    rw [c2p285_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_285) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_285).overflow = false
    rw [c2p285_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_285) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_285).overflow = false
    rw [c2p285_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_285) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_285).overflow = false
    rw [c2p285_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_285) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_285).overflow = false
    rw [c2p285_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_285) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_285).overflow = false
    rw [c2p285_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_285) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_285).overflow = false
    rw [c2p285_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_285) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_285).overflow = false
    rw [c2p285_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_285) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_285).overflow = false
    rw [c2p285_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_285) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_285).overflow = false
    rw [c2p285_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_285) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_285).overflow = false
    rw [c2p285_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_285) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_285).overflow = false
    rw [c2p285_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_285) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_285).overflow = false
    rw [c2p285_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_285) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_285).overflow = false
    rw [c2p285_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 286. -/
def start_2_286 : Level := canon clock2 286

checkpoints c2p286 := sched2 from start_2_286

theorem period_2_286 : Period clock2 286 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_286 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p286_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_286) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_286).overflow = false
    rw [c2p286_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_286) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_286).overflow = false
    rw [c2p286_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_286) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_286).overflow = false
    rw [c2p286_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_286) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_286).overflow = false
    rw [c2p286_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_286) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_286).overflow = false
    rw [c2p286_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_286) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_286).overflow = false
    rw [c2p286_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_286) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_286).overflow = false
    rw [c2p286_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_286) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_286).overflow = false
    rw [c2p286_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_286) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_286).overflow = false
    rw [c2p286_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_286) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_286).overflow = false
    rw [c2p286_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_286) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_286).overflow = false
    rw [c2p286_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_286) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_286).overflow = false
    rw [c2p286_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_286) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_286).overflow = false
    rw [c2p286_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_286) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_286).overflow = false
    rw [c2p286_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_286) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_286).overflow = false
    rw [c2p286_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_286) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_286).overflow = false
    rw [c2p286_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_286) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_286).overflow = false
    rw [c2p286_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_286) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_286).overflow = false
    rw [c2p286_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_286) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_286).overflow = false
    rw [c2p286_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 287. -/
def start_2_287 : Level := canon clock2 287

checkpoints c2p287 := sched2 from start_2_287

theorem period_2_287 : Period clock2 287 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_287 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p287_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_287) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_287).overflow = false
    rw [c2p287_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_287) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_287).overflow = false
    rw [c2p287_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_287) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_287).overflow = false
    rw [c2p287_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_287) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_287).overflow = false
    rw [c2p287_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_287) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_287).overflow = false
    rw [c2p287_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_287) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_287).overflow = false
    rw [c2p287_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_287) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_287).overflow = false
    rw [c2p287_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_287) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_287).overflow = false
    rw [c2p287_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_287) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_287).overflow = false
    rw [c2p287_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_287) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_287).overflow = false
    rw [c2p287_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_287) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_287).overflow = false
    rw [c2p287_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_287) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_287).overflow = false
    rw [c2p287_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_287) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_287).overflow = false
    rw [c2p287_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_287) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_287).overflow = false
    rw [c2p287_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_287) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_287).overflow = false
    rw [c2p287_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_287) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_287).overflow = false
    rw [c2p287_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_287) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_287).overflow = false
    rw [c2p287_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_287) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_287).overflow = false
    rw [c2p287_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_287) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_287).overflow = false
    rw [c2p287_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 288. -/
def start_2_288 : Level := canon clock2 288

checkpoints c2p288 := sched2 from start_2_288

theorem period_2_288 : Period clock2 288 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_288 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p288_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_288) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_288).overflow = false
    rw [c2p288_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_288) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_288).overflow = false
    rw [c2p288_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_288) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_288).overflow = false
    rw [c2p288_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_288) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_288).overflow = false
    rw [c2p288_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_288) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_288).overflow = false
    rw [c2p288_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_288) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_288).overflow = false
    rw [c2p288_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_288) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_288).overflow = false
    rw [c2p288_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_288) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_288).overflow = false
    rw [c2p288_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_288) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_288).overflow = false
    rw [c2p288_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_288) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_288).overflow = false
    rw [c2p288_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_288) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_288).overflow = false
    rw [c2p288_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_288) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_288).overflow = false
    rw [c2p288_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_288) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_288).overflow = false
    rw [c2p288_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_288) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_288).overflow = false
    rw [c2p288_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_288) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_288).overflow = false
    rw [c2p288_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_288) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_288).overflow = false
    rw [c2p288_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_288) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_288).overflow = false
    rw [c2p288_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_288) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_288).overflow = false
    rw [c2p288_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_288) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_288).overflow = false
    rw [c2p288_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 289. -/
def start_2_289 : Level := canon clock2 289

checkpoints c2p289 := sched2 from start_2_289

theorem period_2_289 : Period clock2 289 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_289 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p289_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_289) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_289).overflow = false
    rw [c2p289_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_289) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_289).overflow = false
    rw [c2p289_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_289) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_289).overflow = false
    rw [c2p289_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_289) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_289).overflow = false
    rw [c2p289_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_289) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_289).overflow = false
    rw [c2p289_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_289) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_289).overflow = false
    rw [c2p289_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_289) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_289).overflow = false
    rw [c2p289_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_289) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_289).overflow = false
    rw [c2p289_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_289) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_289).overflow = false
    rw [c2p289_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_289) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_289).overflow = false
    rw [c2p289_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_289) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_289).overflow = false
    rw [c2p289_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_289) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_289).overflow = false
    rw [c2p289_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_289) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_289).overflow = false
    rw [c2p289_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_289) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_289).overflow = false
    rw [c2p289_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_289) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_289).overflow = false
    rw [c2p289_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_289) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_289).overflow = false
    rw [c2p289_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_289) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_289).overflow = false
    rw [c2p289_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_289) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_289).overflow = false
    rw [c2p289_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_289) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_289).overflow = false
    rw [c2p289_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 290. -/
def start_2_290 : Level := canon clock2 290

checkpoints c2p290 := sched2 from start_2_290

theorem period_2_290 : Period clock2 290 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_290 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p290_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_290) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_290).overflow = false
    rw [c2p290_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_290) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_290).overflow = false
    rw [c2p290_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_290) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_290).overflow = false
    rw [c2p290_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_290) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_290).overflow = false
    rw [c2p290_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_290) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_290).overflow = false
    rw [c2p290_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_290) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_290).overflow = false
    rw [c2p290_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_290) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_290).overflow = false
    rw [c2p290_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_290) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_290).overflow = false
    rw [c2p290_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_290) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_290).overflow = false
    rw [c2p290_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_290) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_290).overflow = false
    rw [c2p290_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_290) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_290).overflow = false
    rw [c2p290_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_290) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_290).overflow = false
    rw [c2p290_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_290) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_290).overflow = false
    rw [c2p290_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_290) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_290).overflow = false
    rw [c2p290_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_290) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_290).overflow = false
    rw [c2p290_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_290) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_290).overflow = false
    rw [c2p290_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_290) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_290).overflow = false
    rw [c2p290_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_290) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_290).overflow = false
    rw [c2p290_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_290) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_290).overflow = false
    rw [c2p290_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 291. -/
def start_2_291 : Level := canon clock2 291

checkpoints c2p291 := sched2 from start_2_291

theorem period_2_291 : Period clock2 291 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_291 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p291_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_291) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_291).overflow = false
    rw [c2p291_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_291) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_291).overflow = false
    rw [c2p291_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_291) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_291).overflow = false
    rw [c2p291_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_291) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_291).overflow = false
    rw [c2p291_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_291) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_291).overflow = false
    rw [c2p291_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_291) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_291).overflow = false
    rw [c2p291_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_291) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_291).overflow = false
    rw [c2p291_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_291) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_291).overflow = false
    rw [c2p291_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_291) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_291).overflow = false
    rw [c2p291_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_291) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_291).overflow = false
    rw [c2p291_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_291) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_291).overflow = false
    rw [c2p291_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_291) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_291).overflow = false
    rw [c2p291_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_291) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_291).overflow = false
    rw [c2p291_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_291) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_291).overflow = false
    rw [c2p291_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_291) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_291).overflow = false
    rw [c2p291_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_291) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_291).overflow = false
    rw [c2p291_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_291) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_291).overflow = false
    rw [c2p291_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_291) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_291).overflow = false
    rw [c2p291_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_291) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_291).overflow = false
    rw [c2p291_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 292. -/
def start_2_292 : Level := canon clock2 292

checkpoints c2p292 := sched2 from start_2_292

theorem period_2_292 : Period clock2 292 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_292 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p292_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_292) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_292).overflow = false
    rw [c2p292_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_292) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_292).overflow = false
    rw [c2p292_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_292) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_292).overflow = false
    rw [c2p292_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_292) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_292).overflow = false
    rw [c2p292_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_292) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_292).overflow = false
    rw [c2p292_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_292) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_292).overflow = false
    rw [c2p292_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_292) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_292).overflow = false
    rw [c2p292_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_292) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_292).overflow = false
    rw [c2p292_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_292) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_292).overflow = false
    rw [c2p292_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_292) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_292).overflow = false
    rw [c2p292_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_292) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_292).overflow = false
    rw [c2p292_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_292) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_292).overflow = false
    rw [c2p292_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_292) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_292).overflow = false
    rw [c2p292_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_292) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_292).overflow = false
    rw [c2p292_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_292) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_292).overflow = false
    rw [c2p292_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_292) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_292).overflow = false
    rw [c2p292_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_292) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_292).overflow = false
    rw [c2p292_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_292) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_292).overflow = false
    rw [c2p292_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_292) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_292).overflow = false
    rw [c2p292_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 293. -/
def start_2_293 : Level := canon clock2 293

checkpoints c2p293 := sched2 from start_2_293

theorem period_2_293 : Period clock2 293 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_293 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p293_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_293) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_293).overflow = false
    rw [c2p293_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_293) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_293).overflow = false
    rw [c2p293_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_293) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_293).overflow = false
    rw [c2p293_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_293) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_293).overflow = false
    rw [c2p293_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_293) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_293).overflow = false
    rw [c2p293_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_293) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_293).overflow = false
    rw [c2p293_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_293) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_293).overflow = false
    rw [c2p293_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_293) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_293).overflow = false
    rw [c2p293_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_293) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_293).overflow = false
    rw [c2p293_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_293) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_293).overflow = false
    rw [c2p293_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_293) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_293).overflow = false
    rw [c2p293_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_293) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_293).overflow = false
    rw [c2p293_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_293) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_293).overflow = false
    rw [c2p293_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_293) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_293).overflow = false
    rw [c2p293_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_293) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_293).overflow = false
    rw [c2p293_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_293) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_293).overflow = false
    rw [c2p293_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_293) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_293).overflow = false
    rw [c2p293_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_293) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_293).overflow = false
    rw [c2p293_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_293) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_293).overflow = false
    rw [c2p293_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 294. -/
def start_2_294 : Level := canon clock2 294

checkpoints c2p294 := sched2 from start_2_294

theorem period_2_294 : Period clock2 294 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_294 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p294_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_294) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_294).overflow = false
    rw [c2p294_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_294) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_294).overflow = false
    rw [c2p294_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_294) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_294).overflow = false
    rw [c2p294_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_294) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_294).overflow = false
    rw [c2p294_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_294) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_294).overflow = false
    rw [c2p294_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_294) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_294).overflow = false
    rw [c2p294_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_294) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_294).overflow = false
    rw [c2p294_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_294) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_294).overflow = false
    rw [c2p294_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_294) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_294).overflow = false
    rw [c2p294_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_294) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_294).overflow = false
    rw [c2p294_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_294) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_294).overflow = false
    rw [c2p294_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_294) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_294).overflow = false
    rw [c2p294_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_294) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_294).overflow = false
    rw [c2p294_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_294) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_294).overflow = false
    rw [c2p294_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_294) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_294).overflow = false
    rw [c2p294_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_294) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_294).overflow = false
    rw [c2p294_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_294) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_294).overflow = false
    rw [c2p294_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_294) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_294).overflow = false
    rw [c2p294_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_294) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_294).overflow = false
    rw [c2p294_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 295. -/
def start_2_295 : Level := canon clock2 295

checkpoints c2p295 := sched2 from start_2_295

theorem period_2_295 : Period clock2 295 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_295 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p295_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_295) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_295).overflow = false
    rw [c2p295_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_295) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_295).overflow = false
    rw [c2p295_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_295) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_295).overflow = false
    rw [c2p295_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_295) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_295).overflow = false
    rw [c2p295_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_295) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_295).overflow = false
    rw [c2p295_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_295) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_295).overflow = false
    rw [c2p295_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_295) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_295).overflow = false
    rw [c2p295_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_295) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_295).overflow = false
    rw [c2p295_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_295) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_295).overflow = false
    rw [c2p295_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_295) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_295).overflow = false
    rw [c2p295_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_295) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_295).overflow = false
    rw [c2p295_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_295) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_295).overflow = false
    rw [c2p295_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_295) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_295).overflow = false
    rw [c2p295_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_295) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_295).overflow = false
    rw [c2p295_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_295) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_295).overflow = false
    rw [c2p295_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_295) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_295).overflow = false
    rw [c2p295_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_295) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_295).overflow = false
    rw [c2p295_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_295) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_295).overflow = false
    rw [c2p295_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_295) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_295).overflow = false
    rw [c2p295_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 296. -/
def start_2_296 : Level := canon clock2 296

checkpoints c2p296 := sched2 from start_2_296

theorem period_2_296 : Period clock2 296 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_296 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p296_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_296) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_296).overflow = false
    rw [c2p296_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_296) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_296).overflow = false
    rw [c2p296_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_296) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_296).overflow = false
    rw [c2p296_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_296) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_296).overflow = false
    rw [c2p296_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_296) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_296).overflow = false
    rw [c2p296_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_296) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_296).overflow = false
    rw [c2p296_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_296) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_296).overflow = false
    rw [c2p296_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_296) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_296).overflow = false
    rw [c2p296_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_296) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_296).overflow = false
    rw [c2p296_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_296) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_296).overflow = false
    rw [c2p296_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_296) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_296).overflow = false
    rw [c2p296_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_296) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_296).overflow = false
    rw [c2p296_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_296) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_296).overflow = false
    rw [c2p296_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_296) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_296).overflow = false
    rw [c2p296_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_296) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_296).overflow = false
    rw [c2p296_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_296) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_296).overflow = false
    rw [c2p296_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_296) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_296).overflow = false
    rw [c2p296_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_296) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_296).overflow = false
    rw [c2p296_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_296) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_296).overflow = false
    rw [c2p296_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 297. -/
def start_2_297 : Level := canon clock2 297

checkpoints c2p297 := sched2 from start_2_297

theorem period_2_297 : Period clock2 297 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_297 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p297_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_297) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_297).overflow = false
    rw [c2p297_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_297) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_297).overflow = false
    rw [c2p297_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_297) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_297).overflow = false
    rw [c2p297_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_297) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_297).overflow = false
    rw [c2p297_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_297) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_297).overflow = false
    rw [c2p297_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_297) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_297).overflow = false
    rw [c2p297_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_297) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_297).overflow = false
    rw [c2p297_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_297) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_297).overflow = false
    rw [c2p297_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_297) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_297).overflow = false
    rw [c2p297_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_297) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_297).overflow = false
    rw [c2p297_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_297) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_297).overflow = false
    rw [c2p297_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_297) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_297).overflow = false
    rw [c2p297_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_297) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_297).overflow = false
    rw [c2p297_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_297) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_297).overflow = false
    rw [c2p297_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_297) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_297).overflow = false
    rw [c2p297_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_297) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_297).overflow = false
    rw [c2p297_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_297) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_297).overflow = false
    rw [c2p297_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_297) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_297).overflow = false
    rw [c2p297_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_297) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_297).overflow = false
    rw [c2p297_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 298. -/
def start_2_298 : Level := canon clock2 298

checkpoints c2p298 := sched2 from start_2_298

theorem period_2_298 : Period clock2 298 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_298 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p298_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_298) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_298).overflow = false
    rw [c2p298_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_298) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_298).overflow = false
    rw [c2p298_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_298) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_298).overflow = false
    rw [c2p298_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_298) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_298).overflow = false
    rw [c2p298_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_298) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_298).overflow = false
    rw [c2p298_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_298) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_298).overflow = false
    rw [c2p298_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_298) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_298).overflow = false
    rw [c2p298_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_298) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_298).overflow = false
    rw [c2p298_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_298) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_298).overflow = false
    rw [c2p298_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_298) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_298).overflow = false
    rw [c2p298_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_298) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_298).overflow = false
    rw [c2p298_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_298) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_298).overflow = false
    rw [c2p298_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_298) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_298).overflow = false
    rw [c2p298_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_298) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_298).overflow = false
    rw [c2p298_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_298) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_298).overflow = false
    rw [c2p298_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_298) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_298).overflow = false
    rw [c2p298_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_298) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_298).overflow = false
    rw [c2p298_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_298) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_298).overflow = false
    rw [c2p298_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_298) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_298).overflow = false
    rw [c2p298_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 299. -/
def start_2_299 : Level := canon clock2 299

checkpoints c2p299 := sched2 from start_2_299

theorem period_2_299 : Period clock2 299 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_299 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p299_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_299) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_299).overflow = false
    rw [c2p299_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_299) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_299).overflow = false
    rw [c2p299_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_299) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_299).overflow = false
    rw [c2p299_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_299) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_299).overflow = false
    rw [c2p299_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_299) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_299).overflow = false
    rw [c2p299_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_299) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_299).overflow = false
    rw [c2p299_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_299) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_299).overflow = false
    rw [c2p299_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_299) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_299).overflow = false
    rw [c2p299_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_299) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_299).overflow = false
    rw [c2p299_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_299) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_299).overflow = false
    rw [c2p299_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_299) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_299).overflow = false
    rw [c2p299_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_299) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_299).overflow = false
    rw [c2p299_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_299) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_299).overflow = false
    rw [c2p299_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_299) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_299).overflow = false
    rw [c2p299_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_299) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_299).overflow = false
    rw [c2p299_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_299) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_299).overflow = false
    rw [c2p299_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_299) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_299).overflow = false
    rw [c2p299_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_299) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_299).overflow = false
    rw [c2p299_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_299) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_299).overflow = false
    rw [c2p299_run_19]
    circuit_decide

theorem periods_2_280 (j : ℕ) (h1 : 280 ≤ j) (h2 : j < 300) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_280, period_2_281, period_2_282, period_2_283, period_2_284, period_2_285,
    period_2_286, period_2_287, period_2_288, period_2_289, period_2_290, period_2_291,
    period_2_292, period_2_293, period_2_294, period_2_295, period_2_296, period_2_297,
    period_2_298, period_2_299]

assert_standard_axioms periods_2_280

end Redstone.Exhaustive.HopperClock
