import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `380 ≤ j < 400` (`periods_2_380`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 380. -/
def start_2_380 : Level := canon clock2 380

checkpoints c2p380 := sched2 from start_2_380

theorem period_2_380 : Period clock2 380 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_380 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p380_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_380) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_380).overflow = false
    rw [c2p380_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_380) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_380).overflow = false
    rw [c2p380_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_380) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_380).overflow = false
    rw [c2p380_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_380) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_380).overflow = false
    rw [c2p380_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_380) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_380).overflow = false
    rw [c2p380_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_380) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_380).overflow = false
    rw [c2p380_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_380) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_380).overflow = false
    rw [c2p380_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_380) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_380).overflow = false
    rw [c2p380_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_380) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_380).overflow = false
    rw [c2p380_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_380) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_380).overflow = false
    rw [c2p380_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_380) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_380).overflow = false
    rw [c2p380_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_380) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_380).overflow = false
    rw [c2p380_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_380) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_380).overflow = false
    rw [c2p380_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_380) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_380).overflow = false
    rw [c2p380_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_380) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_380).overflow = false
    rw [c2p380_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_380) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_380).overflow = false
    rw [c2p380_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_380) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_380).overflow = false
    rw [c2p380_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_380) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_380).overflow = false
    rw [c2p380_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_380) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_380).overflow = false
    rw [c2p380_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 381. -/
def start_2_381 : Level := canon clock2 381

checkpoints c2p381 := sched2 from start_2_381

theorem period_2_381 : Period clock2 381 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_381 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p381_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_381) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_381).overflow = false
    rw [c2p381_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_381) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_381).overflow = false
    rw [c2p381_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_381) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_381).overflow = false
    rw [c2p381_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_381) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_381).overflow = false
    rw [c2p381_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_381) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_381).overflow = false
    rw [c2p381_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_381) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_381).overflow = false
    rw [c2p381_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_381) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_381).overflow = false
    rw [c2p381_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_381) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_381).overflow = false
    rw [c2p381_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_381) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_381).overflow = false
    rw [c2p381_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_381) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_381).overflow = false
    rw [c2p381_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_381) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_381).overflow = false
    rw [c2p381_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_381) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_381).overflow = false
    rw [c2p381_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_381) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_381).overflow = false
    rw [c2p381_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_381) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_381).overflow = false
    rw [c2p381_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_381) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_381).overflow = false
    rw [c2p381_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_381) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_381).overflow = false
    rw [c2p381_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_381) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_381).overflow = false
    rw [c2p381_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_381) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_381).overflow = false
    rw [c2p381_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_381) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_381).overflow = false
    rw [c2p381_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 382. -/
def start_2_382 : Level := canon clock2 382

checkpoints c2p382 := sched2 from start_2_382

theorem period_2_382 : Period clock2 382 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_382 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p382_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_382) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_382).overflow = false
    rw [c2p382_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_382) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_382).overflow = false
    rw [c2p382_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_382) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_382).overflow = false
    rw [c2p382_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_382) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_382).overflow = false
    rw [c2p382_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_382) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_382).overflow = false
    rw [c2p382_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_382) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_382).overflow = false
    rw [c2p382_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_382) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_382).overflow = false
    rw [c2p382_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_382) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_382).overflow = false
    rw [c2p382_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_382) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_382).overflow = false
    rw [c2p382_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_382) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_382).overflow = false
    rw [c2p382_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_382) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_382).overflow = false
    rw [c2p382_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_382) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_382).overflow = false
    rw [c2p382_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_382) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_382).overflow = false
    rw [c2p382_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_382) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_382).overflow = false
    rw [c2p382_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_382) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_382).overflow = false
    rw [c2p382_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_382) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_382).overflow = false
    rw [c2p382_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_382) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_382).overflow = false
    rw [c2p382_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_382) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_382).overflow = false
    rw [c2p382_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_382) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_382).overflow = false
    rw [c2p382_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 383. -/
def start_2_383 : Level := canon clock2 383

checkpoints c2p383 := sched2 from start_2_383

theorem period_2_383 : Period clock2 383 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_383 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p383_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_383) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_383).overflow = false
    rw [c2p383_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_383) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_383).overflow = false
    rw [c2p383_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_383) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_383).overflow = false
    rw [c2p383_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_383) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_383).overflow = false
    rw [c2p383_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_383) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_383).overflow = false
    rw [c2p383_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_383) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_383).overflow = false
    rw [c2p383_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_383) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_383).overflow = false
    rw [c2p383_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_383) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_383).overflow = false
    rw [c2p383_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_383) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_383).overflow = false
    rw [c2p383_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_383) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_383).overflow = false
    rw [c2p383_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_383) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_383).overflow = false
    rw [c2p383_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_383) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_383).overflow = false
    rw [c2p383_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_383) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_383).overflow = false
    rw [c2p383_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_383) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_383).overflow = false
    rw [c2p383_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_383) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_383).overflow = false
    rw [c2p383_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_383) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_383).overflow = false
    rw [c2p383_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_383) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_383).overflow = false
    rw [c2p383_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_383) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_383).overflow = false
    rw [c2p383_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_383) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_383).overflow = false
    rw [c2p383_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 384. -/
def start_2_384 : Level := canon clock2 384

checkpoints c2p384 := sched2 from start_2_384

theorem period_2_384 : Period clock2 384 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_384 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p384_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_384) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_384).overflow = false
    rw [c2p384_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_384) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_384).overflow = false
    rw [c2p384_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_384) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_384).overflow = false
    rw [c2p384_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_384) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_384).overflow = false
    rw [c2p384_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_384) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_384).overflow = false
    rw [c2p384_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_384) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_384).overflow = false
    rw [c2p384_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_384) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_384).overflow = false
    rw [c2p384_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_384) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_384).overflow = false
    rw [c2p384_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_384) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_384).overflow = false
    rw [c2p384_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_384) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_384).overflow = false
    rw [c2p384_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_384) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_384).overflow = false
    rw [c2p384_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_384) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_384).overflow = false
    rw [c2p384_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_384) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_384).overflow = false
    rw [c2p384_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_384) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_384).overflow = false
    rw [c2p384_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_384) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_384).overflow = false
    rw [c2p384_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_384) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_384).overflow = false
    rw [c2p384_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_384) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_384).overflow = false
    rw [c2p384_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_384) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_384).overflow = false
    rw [c2p384_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_384) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_384).overflow = false
    rw [c2p384_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 385. -/
def start_2_385 : Level := canon clock2 385

checkpoints c2p385 := sched2 from start_2_385

theorem period_2_385 : Period clock2 385 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_385 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p385_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_385) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_385).overflow = false
    rw [c2p385_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_385) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_385).overflow = false
    rw [c2p385_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_385) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_385).overflow = false
    rw [c2p385_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_385) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_385).overflow = false
    rw [c2p385_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_385) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_385).overflow = false
    rw [c2p385_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_385) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_385).overflow = false
    rw [c2p385_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_385) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_385).overflow = false
    rw [c2p385_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_385) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_385).overflow = false
    rw [c2p385_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_385) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_385).overflow = false
    rw [c2p385_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_385) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_385).overflow = false
    rw [c2p385_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_385) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_385).overflow = false
    rw [c2p385_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_385) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_385).overflow = false
    rw [c2p385_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_385) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_385).overflow = false
    rw [c2p385_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_385) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_385).overflow = false
    rw [c2p385_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_385) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_385).overflow = false
    rw [c2p385_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_385) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_385).overflow = false
    rw [c2p385_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_385) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_385).overflow = false
    rw [c2p385_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_385) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_385).overflow = false
    rw [c2p385_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_385) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_385).overflow = false
    rw [c2p385_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 386. -/
def start_2_386 : Level := canon clock2 386

checkpoints c2p386 := sched2 from start_2_386

theorem period_2_386 : Period clock2 386 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_386 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p386_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_386) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_386).overflow = false
    rw [c2p386_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_386) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_386).overflow = false
    rw [c2p386_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_386) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_386).overflow = false
    rw [c2p386_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_386) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_386).overflow = false
    rw [c2p386_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_386) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_386).overflow = false
    rw [c2p386_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_386) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_386).overflow = false
    rw [c2p386_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_386) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_386).overflow = false
    rw [c2p386_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_386) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_386).overflow = false
    rw [c2p386_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_386) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_386).overflow = false
    rw [c2p386_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_386) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_386).overflow = false
    rw [c2p386_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_386) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_386).overflow = false
    rw [c2p386_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_386) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_386).overflow = false
    rw [c2p386_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_386) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_386).overflow = false
    rw [c2p386_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_386) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_386).overflow = false
    rw [c2p386_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_386) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_386).overflow = false
    rw [c2p386_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_386) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_386).overflow = false
    rw [c2p386_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_386) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_386).overflow = false
    rw [c2p386_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_386) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_386).overflow = false
    rw [c2p386_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_386) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_386).overflow = false
    rw [c2p386_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 387. -/
def start_2_387 : Level := canon clock2 387

checkpoints c2p387 := sched2 from start_2_387

theorem period_2_387 : Period clock2 387 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_387 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p387_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_387) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_387).overflow = false
    rw [c2p387_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_387) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_387).overflow = false
    rw [c2p387_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_387) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_387).overflow = false
    rw [c2p387_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_387) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_387).overflow = false
    rw [c2p387_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_387) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_387).overflow = false
    rw [c2p387_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_387) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_387).overflow = false
    rw [c2p387_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_387) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_387).overflow = false
    rw [c2p387_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_387) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_387).overflow = false
    rw [c2p387_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_387) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_387).overflow = false
    rw [c2p387_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_387) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_387).overflow = false
    rw [c2p387_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_387) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_387).overflow = false
    rw [c2p387_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_387) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_387).overflow = false
    rw [c2p387_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_387) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_387).overflow = false
    rw [c2p387_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_387) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_387).overflow = false
    rw [c2p387_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_387) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_387).overflow = false
    rw [c2p387_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_387) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_387).overflow = false
    rw [c2p387_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_387) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_387).overflow = false
    rw [c2p387_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_387) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_387).overflow = false
    rw [c2p387_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_387) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_387).overflow = false
    rw [c2p387_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 388. -/
def start_2_388 : Level := canon clock2 388

checkpoints c2p388 := sched2 from start_2_388

theorem period_2_388 : Period clock2 388 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_388 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p388_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_388) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_388).overflow = false
    rw [c2p388_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_388) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_388).overflow = false
    rw [c2p388_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_388) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_388).overflow = false
    rw [c2p388_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_388) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_388).overflow = false
    rw [c2p388_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_388) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_388).overflow = false
    rw [c2p388_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_388) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_388).overflow = false
    rw [c2p388_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_388) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_388).overflow = false
    rw [c2p388_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_388) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_388).overflow = false
    rw [c2p388_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_388) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_388).overflow = false
    rw [c2p388_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_388) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_388).overflow = false
    rw [c2p388_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_388) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_388).overflow = false
    rw [c2p388_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_388) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_388).overflow = false
    rw [c2p388_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_388) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_388).overflow = false
    rw [c2p388_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_388) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_388).overflow = false
    rw [c2p388_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_388) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_388).overflow = false
    rw [c2p388_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_388) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_388).overflow = false
    rw [c2p388_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_388) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_388).overflow = false
    rw [c2p388_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_388) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_388).overflow = false
    rw [c2p388_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_388) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_388).overflow = false
    rw [c2p388_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 389. -/
def start_2_389 : Level := canon clock2 389

checkpoints c2p389 := sched2 from start_2_389

theorem period_2_389 : Period clock2 389 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_389 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p389_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_389) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_389).overflow = false
    rw [c2p389_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_389) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_389).overflow = false
    rw [c2p389_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_389) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_389).overflow = false
    rw [c2p389_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_389) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_389).overflow = false
    rw [c2p389_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_389) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_389).overflow = false
    rw [c2p389_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_389) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_389).overflow = false
    rw [c2p389_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_389) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_389).overflow = false
    rw [c2p389_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_389) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_389).overflow = false
    rw [c2p389_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_389) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_389).overflow = false
    rw [c2p389_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_389) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_389).overflow = false
    rw [c2p389_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_389) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_389).overflow = false
    rw [c2p389_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_389) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_389).overflow = false
    rw [c2p389_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_389) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_389).overflow = false
    rw [c2p389_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_389) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_389).overflow = false
    rw [c2p389_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_389) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_389).overflow = false
    rw [c2p389_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_389) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_389).overflow = false
    rw [c2p389_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_389) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_389).overflow = false
    rw [c2p389_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_389) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_389).overflow = false
    rw [c2p389_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_389) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_389).overflow = false
    rw [c2p389_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 390. -/
def start_2_390 : Level := canon clock2 390

checkpoints c2p390 := sched2 from start_2_390

theorem period_2_390 : Period clock2 390 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_390 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p390_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_390) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_390).overflow = false
    rw [c2p390_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_390) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_390).overflow = false
    rw [c2p390_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_390) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_390).overflow = false
    rw [c2p390_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_390) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_390).overflow = false
    rw [c2p390_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_390) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_390).overflow = false
    rw [c2p390_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_390) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_390).overflow = false
    rw [c2p390_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_390) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_390).overflow = false
    rw [c2p390_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_390) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_390).overflow = false
    rw [c2p390_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_390) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_390).overflow = false
    rw [c2p390_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_390) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_390).overflow = false
    rw [c2p390_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_390) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_390).overflow = false
    rw [c2p390_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_390) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_390).overflow = false
    rw [c2p390_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_390) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_390).overflow = false
    rw [c2p390_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_390) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_390).overflow = false
    rw [c2p390_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_390) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_390).overflow = false
    rw [c2p390_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_390) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_390).overflow = false
    rw [c2p390_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_390) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_390).overflow = false
    rw [c2p390_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_390) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_390).overflow = false
    rw [c2p390_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_390) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_390).overflow = false
    rw [c2p390_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 391. -/
def start_2_391 : Level := canon clock2 391

checkpoints c2p391 := sched2 from start_2_391

theorem period_2_391 : Period clock2 391 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_391 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p391_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_391) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_391).overflow = false
    rw [c2p391_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_391) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_391).overflow = false
    rw [c2p391_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_391) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_391).overflow = false
    rw [c2p391_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_391) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_391).overflow = false
    rw [c2p391_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_391) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_391).overflow = false
    rw [c2p391_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_391) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_391).overflow = false
    rw [c2p391_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_391) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_391).overflow = false
    rw [c2p391_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_391) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_391).overflow = false
    rw [c2p391_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_391) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_391).overflow = false
    rw [c2p391_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_391) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_391).overflow = false
    rw [c2p391_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_391) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_391).overflow = false
    rw [c2p391_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_391) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_391).overflow = false
    rw [c2p391_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_391) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_391).overflow = false
    rw [c2p391_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_391) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_391).overflow = false
    rw [c2p391_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_391) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_391).overflow = false
    rw [c2p391_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_391) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_391).overflow = false
    rw [c2p391_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_391) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_391).overflow = false
    rw [c2p391_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_391) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_391).overflow = false
    rw [c2p391_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_391) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_391).overflow = false
    rw [c2p391_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 392. -/
def start_2_392 : Level := canon clock2 392

checkpoints c2p392 := sched2 from start_2_392

theorem period_2_392 : Period clock2 392 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_392 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p392_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_392) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_392).overflow = false
    rw [c2p392_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_392) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_392).overflow = false
    rw [c2p392_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_392) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_392).overflow = false
    rw [c2p392_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_392) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_392).overflow = false
    rw [c2p392_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_392) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_392).overflow = false
    rw [c2p392_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_392) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_392).overflow = false
    rw [c2p392_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_392) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_392).overflow = false
    rw [c2p392_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_392) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_392).overflow = false
    rw [c2p392_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_392) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_392).overflow = false
    rw [c2p392_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_392) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_392).overflow = false
    rw [c2p392_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_392) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_392).overflow = false
    rw [c2p392_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_392) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_392).overflow = false
    rw [c2p392_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_392) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_392).overflow = false
    rw [c2p392_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_392) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_392).overflow = false
    rw [c2p392_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_392) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_392).overflow = false
    rw [c2p392_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_392) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_392).overflow = false
    rw [c2p392_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_392) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_392).overflow = false
    rw [c2p392_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_392) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_392).overflow = false
    rw [c2p392_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_392) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_392).overflow = false
    rw [c2p392_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 393. -/
def start_2_393 : Level := canon clock2 393

checkpoints c2p393 := sched2 from start_2_393

theorem period_2_393 : Period clock2 393 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_393 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p393_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_393) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_393).overflow = false
    rw [c2p393_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_393) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_393).overflow = false
    rw [c2p393_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_393) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_393).overflow = false
    rw [c2p393_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_393) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_393).overflow = false
    rw [c2p393_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_393) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_393).overflow = false
    rw [c2p393_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_393) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_393).overflow = false
    rw [c2p393_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_393) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_393).overflow = false
    rw [c2p393_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_393) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_393).overflow = false
    rw [c2p393_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_393) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_393).overflow = false
    rw [c2p393_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_393) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_393).overflow = false
    rw [c2p393_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_393) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_393).overflow = false
    rw [c2p393_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_393) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_393).overflow = false
    rw [c2p393_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_393) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_393).overflow = false
    rw [c2p393_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_393) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_393).overflow = false
    rw [c2p393_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_393) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_393).overflow = false
    rw [c2p393_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_393) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_393).overflow = false
    rw [c2p393_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_393) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_393).overflow = false
    rw [c2p393_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_393) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_393).overflow = false
    rw [c2p393_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_393) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_393).overflow = false
    rw [c2p393_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 394. -/
def start_2_394 : Level := canon clock2 394

checkpoints c2p394 := sched2 from start_2_394

theorem period_2_394 : Period clock2 394 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_394 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p394_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_394) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_394).overflow = false
    rw [c2p394_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_394) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_394).overflow = false
    rw [c2p394_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_394) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_394).overflow = false
    rw [c2p394_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_394) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_394).overflow = false
    rw [c2p394_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_394) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_394).overflow = false
    rw [c2p394_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_394) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_394).overflow = false
    rw [c2p394_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_394) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_394).overflow = false
    rw [c2p394_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_394) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_394).overflow = false
    rw [c2p394_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_394) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_394).overflow = false
    rw [c2p394_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_394) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_394).overflow = false
    rw [c2p394_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_394) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_394).overflow = false
    rw [c2p394_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_394) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_394).overflow = false
    rw [c2p394_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_394) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_394).overflow = false
    rw [c2p394_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_394) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_394).overflow = false
    rw [c2p394_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_394) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_394).overflow = false
    rw [c2p394_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_394) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_394).overflow = false
    rw [c2p394_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_394) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_394).overflow = false
    rw [c2p394_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_394) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_394).overflow = false
    rw [c2p394_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_394) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_394).overflow = false
    rw [c2p394_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 395. -/
def start_2_395 : Level := canon clock2 395

checkpoints c2p395 := sched2 from start_2_395

theorem period_2_395 : Period clock2 395 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_395 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p395_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_395) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_395).overflow = false
    rw [c2p395_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_395) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_395).overflow = false
    rw [c2p395_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_395) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_395).overflow = false
    rw [c2p395_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_395) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_395).overflow = false
    rw [c2p395_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_395) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_395).overflow = false
    rw [c2p395_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_395) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_395).overflow = false
    rw [c2p395_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_395) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_395).overflow = false
    rw [c2p395_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_395) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_395).overflow = false
    rw [c2p395_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_395) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_395).overflow = false
    rw [c2p395_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_395) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_395).overflow = false
    rw [c2p395_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_395) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_395).overflow = false
    rw [c2p395_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_395) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_395).overflow = false
    rw [c2p395_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_395) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_395).overflow = false
    rw [c2p395_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_395) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_395).overflow = false
    rw [c2p395_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_395) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_395).overflow = false
    rw [c2p395_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_395) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_395).overflow = false
    rw [c2p395_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_395) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_395).overflow = false
    rw [c2p395_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_395) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_395).overflow = false
    rw [c2p395_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_395) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_395).overflow = false
    rw [c2p395_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 396. -/
def start_2_396 : Level := canon clock2 396

checkpoints c2p396 := sched2 from start_2_396

theorem period_2_396 : Period clock2 396 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_396 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p396_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_396) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_396).overflow = false
    rw [c2p396_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_396) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_396).overflow = false
    rw [c2p396_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_396) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_396).overflow = false
    rw [c2p396_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_396) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_396).overflow = false
    rw [c2p396_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_396) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_396).overflow = false
    rw [c2p396_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_396) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_396).overflow = false
    rw [c2p396_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_396) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_396).overflow = false
    rw [c2p396_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_396) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_396).overflow = false
    rw [c2p396_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_396) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_396).overflow = false
    rw [c2p396_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_396) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_396).overflow = false
    rw [c2p396_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_396) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_396).overflow = false
    rw [c2p396_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_396) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_396).overflow = false
    rw [c2p396_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_396) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_396).overflow = false
    rw [c2p396_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_396) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_396).overflow = false
    rw [c2p396_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_396) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_396).overflow = false
    rw [c2p396_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_396) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_396).overflow = false
    rw [c2p396_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_396) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_396).overflow = false
    rw [c2p396_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_396) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_396).overflow = false
    rw [c2p396_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_396) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_396).overflow = false
    rw [c2p396_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 397. -/
def start_2_397 : Level := canon clock2 397

checkpoints c2p397 := sched2 from start_2_397

theorem period_2_397 : Period clock2 397 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_397 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p397_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_397) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_397).overflow = false
    rw [c2p397_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_397) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_397).overflow = false
    rw [c2p397_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_397) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_397).overflow = false
    rw [c2p397_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_397) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_397).overflow = false
    rw [c2p397_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_397) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_397).overflow = false
    rw [c2p397_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_397) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_397).overflow = false
    rw [c2p397_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_397) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_397).overflow = false
    rw [c2p397_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_397) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_397).overflow = false
    rw [c2p397_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_397) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_397).overflow = false
    rw [c2p397_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_397) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_397).overflow = false
    rw [c2p397_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_397) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_397).overflow = false
    rw [c2p397_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_397) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_397).overflow = false
    rw [c2p397_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_397) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_397).overflow = false
    rw [c2p397_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_397) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_397).overflow = false
    rw [c2p397_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_397) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_397).overflow = false
    rw [c2p397_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_397) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_397).overflow = false
    rw [c2p397_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_397) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_397).overflow = false
    rw [c2p397_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_397) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_397).overflow = false
    rw [c2p397_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_397) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_397).overflow = false
    rw [c2p397_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 398. -/
def start_2_398 : Level := canon clock2 398

checkpoints c2p398 := sched2 from start_2_398

theorem period_2_398 : Period clock2 398 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_398 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p398_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_398) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_398).overflow = false
    rw [c2p398_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_398) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_398).overflow = false
    rw [c2p398_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_398) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_398).overflow = false
    rw [c2p398_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_398) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_398).overflow = false
    rw [c2p398_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_398) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_398).overflow = false
    rw [c2p398_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_398) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_398).overflow = false
    rw [c2p398_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_398) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_398).overflow = false
    rw [c2p398_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_398) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_398).overflow = false
    rw [c2p398_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_398) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_398).overflow = false
    rw [c2p398_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_398) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_398).overflow = false
    rw [c2p398_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_398) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_398).overflow = false
    rw [c2p398_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_398) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_398).overflow = false
    rw [c2p398_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_398) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_398).overflow = false
    rw [c2p398_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_398) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_398).overflow = false
    rw [c2p398_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_398) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_398).overflow = false
    rw [c2p398_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_398) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_398).overflow = false
    rw [c2p398_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_398) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_398).overflow = false
    rw [c2p398_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_398) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_398).overflow = false
    rw [c2p398_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_398) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_398).overflow = false
    rw [c2p398_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 399. -/
def start_2_399 : Level := canon clock2 399

checkpoints c2p399 := sched2 from start_2_399

theorem period_2_399 : Period clock2 399 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_399 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p399_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_399) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_399).overflow = false
    rw [c2p399_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_399) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_399).overflow = false
    rw [c2p399_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_399) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_399).overflow = false
    rw [c2p399_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_399) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_399).overflow = false
    rw [c2p399_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_399) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_399).overflow = false
    rw [c2p399_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_399) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_399).overflow = false
    rw [c2p399_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_399) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_399).overflow = false
    rw [c2p399_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_399) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_399).overflow = false
    rw [c2p399_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_399) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_399).overflow = false
    rw [c2p399_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_399) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_399).overflow = false
    rw [c2p399_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_399) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_399).overflow = false
    rw [c2p399_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_399) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_399).overflow = false
    rw [c2p399_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_399) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_399).overflow = false
    rw [c2p399_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_399) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_399).overflow = false
    rw [c2p399_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_399) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_399).overflow = false
    rw [c2p399_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_399) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_399).overflow = false
    rw [c2p399_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_399) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_399).overflow = false
    rw [c2p399_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_399) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_399).overflow = false
    rw [c2p399_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_399) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_399).overflow = false
    rw [c2p399_run_19]
    circuit_decide

theorem periods_2_380 (j : ℕ) (h1 : 380 ≤ j) (h2 : j < 400) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_380, period_2_381, period_2_382, period_2_383, period_2_384, period_2_385,
    period_2_386, period_2_387, period_2_388, period_2_389, period_2_390, period_2_391,
    period_2_392, period_2_393, period_2_394, period_2_395, period_2_396, period_2_397,
    period_2_398, period_2_399]

assert_standard_axioms periods_2_380

end Redstone.Exhaustive.HopperClock
