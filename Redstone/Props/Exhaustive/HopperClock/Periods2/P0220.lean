import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `220 ≤ j < 240` (`periods_2_220`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 220. -/
def start_2_220 : Level := canon clock2 220

checkpoints c2p220 := sched2 from start_2_220

theorem period_2_220 : Period clock2 220 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_220 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p220_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_220) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_220).overflow = false
    rw [c2p220_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_220) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_220).overflow = false
    rw [c2p220_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_220) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_220).overflow = false
    rw [c2p220_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_220) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_220).overflow = false
    rw [c2p220_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_220) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_220).overflow = false
    rw [c2p220_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_220) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_220).overflow = false
    rw [c2p220_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_220) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_220).overflow = false
    rw [c2p220_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_220) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_220).overflow = false
    rw [c2p220_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_220) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_220).overflow = false
    rw [c2p220_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_220) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_220).overflow = false
    rw [c2p220_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_220) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_220).overflow = false
    rw [c2p220_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_220) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_220).overflow = false
    rw [c2p220_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_220) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_220).overflow = false
    rw [c2p220_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_220) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_220).overflow = false
    rw [c2p220_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_220) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_220).overflow = false
    rw [c2p220_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_220) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_220).overflow = false
    rw [c2p220_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_220) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_220).overflow = false
    rw [c2p220_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_220) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_220).overflow = false
    rw [c2p220_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_220) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_220).overflow = false
    rw [c2p220_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 221. -/
def start_2_221 : Level := canon clock2 221

checkpoints c2p221 := sched2 from start_2_221

theorem period_2_221 : Period clock2 221 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_221 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p221_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_221) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_221).overflow = false
    rw [c2p221_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_221) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_221).overflow = false
    rw [c2p221_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_221) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_221).overflow = false
    rw [c2p221_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_221) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_221).overflow = false
    rw [c2p221_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_221) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_221).overflow = false
    rw [c2p221_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_221) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_221).overflow = false
    rw [c2p221_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_221) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_221).overflow = false
    rw [c2p221_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_221) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_221).overflow = false
    rw [c2p221_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_221) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_221).overflow = false
    rw [c2p221_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_221) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_221).overflow = false
    rw [c2p221_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_221) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_221).overflow = false
    rw [c2p221_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_221) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_221).overflow = false
    rw [c2p221_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_221) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_221).overflow = false
    rw [c2p221_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_221) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_221).overflow = false
    rw [c2p221_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_221) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_221).overflow = false
    rw [c2p221_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_221) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_221).overflow = false
    rw [c2p221_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_221) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_221).overflow = false
    rw [c2p221_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_221) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_221).overflow = false
    rw [c2p221_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_221) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_221).overflow = false
    rw [c2p221_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 222. -/
def start_2_222 : Level := canon clock2 222

checkpoints c2p222 := sched2 from start_2_222

theorem period_2_222 : Period clock2 222 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_222 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p222_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_222) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_222).overflow = false
    rw [c2p222_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_222) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_222).overflow = false
    rw [c2p222_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_222) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_222).overflow = false
    rw [c2p222_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_222) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_222).overflow = false
    rw [c2p222_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_222) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_222).overflow = false
    rw [c2p222_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_222) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_222).overflow = false
    rw [c2p222_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_222) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_222).overflow = false
    rw [c2p222_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_222) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_222).overflow = false
    rw [c2p222_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_222) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_222).overflow = false
    rw [c2p222_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_222) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_222).overflow = false
    rw [c2p222_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_222) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_222).overflow = false
    rw [c2p222_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_222) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_222).overflow = false
    rw [c2p222_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_222) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_222).overflow = false
    rw [c2p222_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_222) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_222).overflow = false
    rw [c2p222_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_222) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_222).overflow = false
    rw [c2p222_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_222) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_222).overflow = false
    rw [c2p222_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_222) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_222).overflow = false
    rw [c2p222_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_222) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_222).overflow = false
    rw [c2p222_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_222) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_222).overflow = false
    rw [c2p222_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 223. -/
def start_2_223 : Level := canon clock2 223

checkpoints c2p223 := sched2 from start_2_223

theorem period_2_223 : Period clock2 223 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_223 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p223_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_223) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_223).overflow = false
    rw [c2p223_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_223) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_223).overflow = false
    rw [c2p223_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_223) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_223).overflow = false
    rw [c2p223_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_223) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_223).overflow = false
    rw [c2p223_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_223) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_223).overflow = false
    rw [c2p223_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_223) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_223).overflow = false
    rw [c2p223_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_223) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_223).overflow = false
    rw [c2p223_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_223) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_223).overflow = false
    rw [c2p223_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_223) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_223).overflow = false
    rw [c2p223_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_223) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_223).overflow = false
    rw [c2p223_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_223) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_223).overflow = false
    rw [c2p223_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_223) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_223).overflow = false
    rw [c2p223_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_223) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_223).overflow = false
    rw [c2p223_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_223) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_223).overflow = false
    rw [c2p223_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_223) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_223).overflow = false
    rw [c2p223_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_223) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_223).overflow = false
    rw [c2p223_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_223) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_223).overflow = false
    rw [c2p223_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_223) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_223).overflow = false
    rw [c2p223_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_223) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_223).overflow = false
    rw [c2p223_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 224. -/
def start_2_224 : Level := canon clock2 224

checkpoints c2p224 := sched2 from start_2_224

theorem period_2_224 : Period clock2 224 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_224 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p224_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_224) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_224).overflow = false
    rw [c2p224_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_224) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_224).overflow = false
    rw [c2p224_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_224) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_224).overflow = false
    rw [c2p224_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_224) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_224).overflow = false
    rw [c2p224_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_224) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_224).overflow = false
    rw [c2p224_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_224) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_224).overflow = false
    rw [c2p224_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_224) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_224).overflow = false
    rw [c2p224_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_224) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_224).overflow = false
    rw [c2p224_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_224) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_224).overflow = false
    rw [c2p224_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_224) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_224).overflow = false
    rw [c2p224_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_224) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_224).overflow = false
    rw [c2p224_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_224) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_224).overflow = false
    rw [c2p224_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_224) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_224).overflow = false
    rw [c2p224_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_224) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_224).overflow = false
    rw [c2p224_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_224) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_224).overflow = false
    rw [c2p224_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_224) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_224).overflow = false
    rw [c2p224_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_224) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_224).overflow = false
    rw [c2p224_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_224) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_224).overflow = false
    rw [c2p224_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_224) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_224).overflow = false
    rw [c2p224_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 225. -/
def start_2_225 : Level := canon clock2 225

checkpoints c2p225 := sched2 from start_2_225

theorem period_2_225 : Period clock2 225 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_225 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p225_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_225) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_225).overflow = false
    rw [c2p225_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_225) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_225).overflow = false
    rw [c2p225_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_225) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_225).overflow = false
    rw [c2p225_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_225) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_225).overflow = false
    rw [c2p225_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_225) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_225).overflow = false
    rw [c2p225_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_225) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_225).overflow = false
    rw [c2p225_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_225) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_225).overflow = false
    rw [c2p225_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_225) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_225).overflow = false
    rw [c2p225_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_225) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_225).overflow = false
    rw [c2p225_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_225) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_225).overflow = false
    rw [c2p225_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_225) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_225).overflow = false
    rw [c2p225_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_225) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_225).overflow = false
    rw [c2p225_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_225) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_225).overflow = false
    rw [c2p225_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_225) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_225).overflow = false
    rw [c2p225_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_225) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_225).overflow = false
    rw [c2p225_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_225) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_225).overflow = false
    rw [c2p225_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_225) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_225).overflow = false
    rw [c2p225_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_225) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_225).overflow = false
    rw [c2p225_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_225) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_225).overflow = false
    rw [c2p225_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 226. -/
def start_2_226 : Level := canon clock2 226

checkpoints c2p226 := sched2 from start_2_226

theorem period_2_226 : Period clock2 226 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_226 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p226_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_226) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_226).overflow = false
    rw [c2p226_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_226) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_226).overflow = false
    rw [c2p226_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_226) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_226).overflow = false
    rw [c2p226_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_226) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_226).overflow = false
    rw [c2p226_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_226) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_226).overflow = false
    rw [c2p226_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_226) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_226).overflow = false
    rw [c2p226_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_226) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_226).overflow = false
    rw [c2p226_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_226) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_226).overflow = false
    rw [c2p226_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_226) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_226).overflow = false
    rw [c2p226_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_226) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_226).overflow = false
    rw [c2p226_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_226) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_226).overflow = false
    rw [c2p226_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_226) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_226).overflow = false
    rw [c2p226_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_226) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_226).overflow = false
    rw [c2p226_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_226) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_226).overflow = false
    rw [c2p226_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_226) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_226).overflow = false
    rw [c2p226_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_226) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_226).overflow = false
    rw [c2p226_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_226) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_226).overflow = false
    rw [c2p226_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_226) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_226).overflow = false
    rw [c2p226_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_226) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_226).overflow = false
    rw [c2p226_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 227. -/
def start_2_227 : Level := canon clock2 227

checkpoints c2p227 := sched2 from start_2_227

theorem period_2_227 : Period clock2 227 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_227 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p227_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_227) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_227).overflow = false
    rw [c2p227_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_227) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_227).overflow = false
    rw [c2p227_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_227) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_227).overflow = false
    rw [c2p227_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_227) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_227).overflow = false
    rw [c2p227_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_227) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_227).overflow = false
    rw [c2p227_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_227) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_227).overflow = false
    rw [c2p227_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_227) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_227).overflow = false
    rw [c2p227_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_227) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_227).overflow = false
    rw [c2p227_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_227) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_227).overflow = false
    rw [c2p227_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_227) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_227).overflow = false
    rw [c2p227_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_227) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_227).overflow = false
    rw [c2p227_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_227) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_227).overflow = false
    rw [c2p227_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_227) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_227).overflow = false
    rw [c2p227_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_227) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_227).overflow = false
    rw [c2p227_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_227) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_227).overflow = false
    rw [c2p227_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_227) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_227).overflow = false
    rw [c2p227_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_227) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_227).overflow = false
    rw [c2p227_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_227) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_227).overflow = false
    rw [c2p227_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_227) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_227).overflow = false
    rw [c2p227_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 228. -/
def start_2_228 : Level := canon clock2 228

checkpoints c2p228 := sched2 from start_2_228

theorem period_2_228 : Period clock2 228 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_228 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p228_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_228) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_228).overflow = false
    rw [c2p228_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_228) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_228).overflow = false
    rw [c2p228_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_228) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_228).overflow = false
    rw [c2p228_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_228) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_228).overflow = false
    rw [c2p228_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_228) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_228).overflow = false
    rw [c2p228_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_228) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_228).overflow = false
    rw [c2p228_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_228) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_228).overflow = false
    rw [c2p228_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_228) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_228).overflow = false
    rw [c2p228_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_228) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_228).overflow = false
    rw [c2p228_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_228) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_228).overflow = false
    rw [c2p228_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_228) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_228).overflow = false
    rw [c2p228_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_228) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_228).overflow = false
    rw [c2p228_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_228) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_228).overflow = false
    rw [c2p228_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_228) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_228).overflow = false
    rw [c2p228_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_228) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_228).overflow = false
    rw [c2p228_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_228) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_228).overflow = false
    rw [c2p228_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_228) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_228).overflow = false
    rw [c2p228_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_228) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_228).overflow = false
    rw [c2p228_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_228) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_228).overflow = false
    rw [c2p228_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 229. -/
def start_2_229 : Level := canon clock2 229

checkpoints c2p229 := sched2 from start_2_229

theorem period_2_229 : Period clock2 229 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_229 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p229_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_229) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_229).overflow = false
    rw [c2p229_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_229) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_229).overflow = false
    rw [c2p229_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_229) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_229).overflow = false
    rw [c2p229_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_229) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_229).overflow = false
    rw [c2p229_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_229) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_229).overflow = false
    rw [c2p229_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_229) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_229).overflow = false
    rw [c2p229_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_229) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_229).overflow = false
    rw [c2p229_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_229) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_229).overflow = false
    rw [c2p229_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_229) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_229).overflow = false
    rw [c2p229_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_229) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_229).overflow = false
    rw [c2p229_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_229) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_229).overflow = false
    rw [c2p229_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_229) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_229).overflow = false
    rw [c2p229_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_229) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_229).overflow = false
    rw [c2p229_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_229) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_229).overflow = false
    rw [c2p229_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_229) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_229).overflow = false
    rw [c2p229_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_229) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_229).overflow = false
    rw [c2p229_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_229) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_229).overflow = false
    rw [c2p229_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_229) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_229).overflow = false
    rw [c2p229_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_229) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_229).overflow = false
    rw [c2p229_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 230. -/
def start_2_230 : Level := canon clock2 230

checkpoints c2p230 := sched2 from start_2_230

theorem period_2_230 : Period clock2 230 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_230 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p230_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_230) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_230).overflow = false
    rw [c2p230_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_230) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_230).overflow = false
    rw [c2p230_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_230) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_230).overflow = false
    rw [c2p230_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_230) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_230).overflow = false
    rw [c2p230_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_230) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_230).overflow = false
    rw [c2p230_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_230) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_230).overflow = false
    rw [c2p230_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_230) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_230).overflow = false
    rw [c2p230_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_230) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_230).overflow = false
    rw [c2p230_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_230) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_230).overflow = false
    rw [c2p230_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_230) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_230).overflow = false
    rw [c2p230_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_230) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_230).overflow = false
    rw [c2p230_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_230) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_230).overflow = false
    rw [c2p230_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_230) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_230).overflow = false
    rw [c2p230_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_230) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_230).overflow = false
    rw [c2p230_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_230) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_230).overflow = false
    rw [c2p230_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_230) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_230).overflow = false
    rw [c2p230_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_230) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_230).overflow = false
    rw [c2p230_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_230) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_230).overflow = false
    rw [c2p230_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_230) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_230).overflow = false
    rw [c2p230_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 231. -/
def start_2_231 : Level := canon clock2 231

checkpoints c2p231 := sched2 from start_2_231

theorem period_2_231 : Period clock2 231 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_231 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p231_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_231) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_231).overflow = false
    rw [c2p231_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_231) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_231).overflow = false
    rw [c2p231_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_231) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_231).overflow = false
    rw [c2p231_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_231) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_231).overflow = false
    rw [c2p231_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_231) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_231).overflow = false
    rw [c2p231_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_231) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_231).overflow = false
    rw [c2p231_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_231) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_231).overflow = false
    rw [c2p231_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_231) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_231).overflow = false
    rw [c2p231_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_231) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_231).overflow = false
    rw [c2p231_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_231) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_231).overflow = false
    rw [c2p231_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_231) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_231).overflow = false
    rw [c2p231_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_231) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_231).overflow = false
    rw [c2p231_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_231) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_231).overflow = false
    rw [c2p231_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_231) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_231).overflow = false
    rw [c2p231_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_231) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_231).overflow = false
    rw [c2p231_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_231) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_231).overflow = false
    rw [c2p231_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_231) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_231).overflow = false
    rw [c2p231_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_231) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_231).overflow = false
    rw [c2p231_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_231) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_231).overflow = false
    rw [c2p231_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 232. -/
def start_2_232 : Level := canon clock2 232

checkpoints c2p232 := sched2 from start_2_232

theorem period_2_232 : Period clock2 232 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_232 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p232_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_232) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_232).overflow = false
    rw [c2p232_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_232) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_232).overflow = false
    rw [c2p232_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_232) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_232).overflow = false
    rw [c2p232_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_232) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_232).overflow = false
    rw [c2p232_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_232) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_232).overflow = false
    rw [c2p232_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_232) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_232).overflow = false
    rw [c2p232_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_232) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_232).overflow = false
    rw [c2p232_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_232) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_232).overflow = false
    rw [c2p232_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_232) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_232).overflow = false
    rw [c2p232_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_232) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_232).overflow = false
    rw [c2p232_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_232) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_232).overflow = false
    rw [c2p232_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_232) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_232).overflow = false
    rw [c2p232_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_232) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_232).overflow = false
    rw [c2p232_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_232) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_232).overflow = false
    rw [c2p232_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_232) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_232).overflow = false
    rw [c2p232_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_232) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_232).overflow = false
    rw [c2p232_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_232) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_232).overflow = false
    rw [c2p232_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_232) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_232).overflow = false
    rw [c2p232_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_232) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_232).overflow = false
    rw [c2p232_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 233. -/
def start_2_233 : Level := canon clock2 233

checkpoints c2p233 := sched2 from start_2_233

theorem period_2_233 : Period clock2 233 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_233 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p233_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_233) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_233).overflow = false
    rw [c2p233_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_233) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_233).overflow = false
    rw [c2p233_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_233) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_233).overflow = false
    rw [c2p233_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_233) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_233).overflow = false
    rw [c2p233_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_233) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_233).overflow = false
    rw [c2p233_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_233) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_233).overflow = false
    rw [c2p233_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_233) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_233).overflow = false
    rw [c2p233_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_233) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_233).overflow = false
    rw [c2p233_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_233) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_233).overflow = false
    rw [c2p233_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_233) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_233).overflow = false
    rw [c2p233_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_233) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_233).overflow = false
    rw [c2p233_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_233) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_233).overflow = false
    rw [c2p233_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_233) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_233).overflow = false
    rw [c2p233_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_233) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_233).overflow = false
    rw [c2p233_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_233) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_233).overflow = false
    rw [c2p233_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_233) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_233).overflow = false
    rw [c2p233_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_233) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_233).overflow = false
    rw [c2p233_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_233) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_233).overflow = false
    rw [c2p233_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_233) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_233).overflow = false
    rw [c2p233_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 234. -/
def start_2_234 : Level := canon clock2 234

checkpoints c2p234 := sched2 from start_2_234

theorem period_2_234 : Period clock2 234 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_234 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p234_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_234) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_234).overflow = false
    rw [c2p234_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_234) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_234).overflow = false
    rw [c2p234_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_234) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_234).overflow = false
    rw [c2p234_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_234) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_234).overflow = false
    rw [c2p234_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_234) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_234).overflow = false
    rw [c2p234_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_234) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_234).overflow = false
    rw [c2p234_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_234) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_234).overflow = false
    rw [c2p234_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_234) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_234).overflow = false
    rw [c2p234_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_234) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_234).overflow = false
    rw [c2p234_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_234) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_234).overflow = false
    rw [c2p234_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_234) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_234).overflow = false
    rw [c2p234_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_234) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_234).overflow = false
    rw [c2p234_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_234) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_234).overflow = false
    rw [c2p234_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_234) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_234).overflow = false
    rw [c2p234_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_234) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_234).overflow = false
    rw [c2p234_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_234) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_234).overflow = false
    rw [c2p234_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_234) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_234).overflow = false
    rw [c2p234_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_234) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_234).overflow = false
    rw [c2p234_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_234) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_234).overflow = false
    rw [c2p234_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 235. -/
def start_2_235 : Level := canon clock2 235

checkpoints c2p235 := sched2 from start_2_235

theorem period_2_235 : Period clock2 235 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_235 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p235_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_235) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_235).overflow = false
    rw [c2p235_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_235) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_235).overflow = false
    rw [c2p235_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_235) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_235).overflow = false
    rw [c2p235_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_235) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_235).overflow = false
    rw [c2p235_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_235) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_235).overflow = false
    rw [c2p235_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_235) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_235).overflow = false
    rw [c2p235_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_235) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_235).overflow = false
    rw [c2p235_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_235) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_235).overflow = false
    rw [c2p235_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_235) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_235).overflow = false
    rw [c2p235_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_235) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_235).overflow = false
    rw [c2p235_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_235) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_235).overflow = false
    rw [c2p235_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_235) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_235).overflow = false
    rw [c2p235_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_235) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_235).overflow = false
    rw [c2p235_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_235) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_235).overflow = false
    rw [c2p235_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_235) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_235).overflow = false
    rw [c2p235_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_235) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_235).overflow = false
    rw [c2p235_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_235) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_235).overflow = false
    rw [c2p235_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_235) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_235).overflow = false
    rw [c2p235_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_235) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_235).overflow = false
    rw [c2p235_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 236. -/
def start_2_236 : Level := canon clock2 236

checkpoints c2p236 := sched2 from start_2_236

theorem period_2_236 : Period clock2 236 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_236 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p236_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_236) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_236).overflow = false
    rw [c2p236_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_236) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_236).overflow = false
    rw [c2p236_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_236) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_236).overflow = false
    rw [c2p236_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_236) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_236).overflow = false
    rw [c2p236_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_236) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_236).overflow = false
    rw [c2p236_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_236) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_236).overflow = false
    rw [c2p236_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_236) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_236).overflow = false
    rw [c2p236_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_236) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_236).overflow = false
    rw [c2p236_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_236) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_236).overflow = false
    rw [c2p236_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_236) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_236).overflow = false
    rw [c2p236_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_236) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_236).overflow = false
    rw [c2p236_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_236) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_236).overflow = false
    rw [c2p236_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_236) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_236).overflow = false
    rw [c2p236_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_236) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_236).overflow = false
    rw [c2p236_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_236) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_236).overflow = false
    rw [c2p236_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_236) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_236).overflow = false
    rw [c2p236_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_236) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_236).overflow = false
    rw [c2p236_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_236) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_236).overflow = false
    rw [c2p236_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_236) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_236).overflow = false
    rw [c2p236_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 237. -/
def start_2_237 : Level := canon clock2 237

checkpoints c2p237 := sched2 from start_2_237

theorem period_2_237 : Period clock2 237 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_237 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p237_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_237) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_237).overflow = false
    rw [c2p237_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_237) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_237).overflow = false
    rw [c2p237_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_237) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_237).overflow = false
    rw [c2p237_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_237) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_237).overflow = false
    rw [c2p237_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_237) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_237).overflow = false
    rw [c2p237_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_237) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_237).overflow = false
    rw [c2p237_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_237) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_237).overflow = false
    rw [c2p237_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_237) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_237).overflow = false
    rw [c2p237_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_237) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_237).overflow = false
    rw [c2p237_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_237) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_237).overflow = false
    rw [c2p237_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_237) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_237).overflow = false
    rw [c2p237_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_237) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_237).overflow = false
    rw [c2p237_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_237) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_237).overflow = false
    rw [c2p237_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_237) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_237).overflow = false
    rw [c2p237_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_237) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_237).overflow = false
    rw [c2p237_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_237) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_237).overflow = false
    rw [c2p237_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_237) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_237).overflow = false
    rw [c2p237_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_237) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_237).overflow = false
    rw [c2p237_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_237) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_237).overflow = false
    rw [c2p237_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 238. -/
def start_2_238 : Level := canon clock2 238

checkpoints c2p238 := sched2 from start_2_238

theorem period_2_238 : Period clock2 238 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_238 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p238_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_238) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_238).overflow = false
    rw [c2p238_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_238) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_238).overflow = false
    rw [c2p238_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_238) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_238).overflow = false
    rw [c2p238_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_238) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_238).overflow = false
    rw [c2p238_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_238) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_238).overflow = false
    rw [c2p238_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_238) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_238).overflow = false
    rw [c2p238_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_238) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_238).overflow = false
    rw [c2p238_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_238) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_238).overflow = false
    rw [c2p238_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_238) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_238).overflow = false
    rw [c2p238_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_238) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_238).overflow = false
    rw [c2p238_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_238) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_238).overflow = false
    rw [c2p238_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_238) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_238).overflow = false
    rw [c2p238_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_238) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_238).overflow = false
    rw [c2p238_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_238) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_238).overflow = false
    rw [c2p238_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_238) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_238).overflow = false
    rw [c2p238_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_238) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_238).overflow = false
    rw [c2p238_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_238) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_238).overflow = false
    rw [c2p238_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_238) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_238).overflow = false
    rw [c2p238_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_238) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_238).overflow = false
    rw [c2p238_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 239. -/
def start_2_239 : Level := canon clock2 239

checkpoints c2p239 := sched2 from start_2_239

theorem period_2_239 : Period clock2 239 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_239 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p239_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_239) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_239).overflow = false
    rw [c2p239_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_239) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_239).overflow = false
    rw [c2p239_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_239) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_239).overflow = false
    rw [c2p239_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_239) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_239).overflow = false
    rw [c2p239_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_239) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_239).overflow = false
    rw [c2p239_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_239) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_239).overflow = false
    rw [c2p239_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_239) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_239).overflow = false
    rw [c2p239_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_239) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_239).overflow = false
    rw [c2p239_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_239) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_239).overflow = false
    rw [c2p239_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_239) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_239).overflow = false
    rw [c2p239_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_239) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_239).overflow = false
    rw [c2p239_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_239) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_239).overflow = false
    rw [c2p239_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_239) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_239).overflow = false
    rw [c2p239_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_239) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_239).overflow = false
    rw [c2p239_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_239) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_239).overflow = false
    rw [c2p239_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_239) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_239).overflow = false
    rw [c2p239_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_239) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_239).overflow = false
    rw [c2p239_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_239) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_239).overflow = false
    rw [c2p239_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_239) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_239).overflow = false
    rw [c2p239_run_19]
    circuit_decide

theorem periods_2_220 (j : ℕ) (h1 : 220 ≤ j) (h2 : j < 240) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_220, period_2_221, period_2_222, period_2_223, period_2_224, period_2_225,
    period_2_226, period_2_227, period_2_228, period_2_229, period_2_230, period_2_231,
    period_2_232, period_2_233, period_2_234, period_2_235, period_2_236, period_2_237,
    period_2_238, period_2_239]

assert_standard_axioms periods_2_220

end Redstone.Exhaustive.HopperClock
