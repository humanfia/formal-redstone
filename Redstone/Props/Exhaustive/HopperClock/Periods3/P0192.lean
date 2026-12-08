import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `192 ≤ j < 204` (`periods_3_192`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 192. -/
def start_3_192 : Level := canon clock3 192

checkpoints c3p192 := sched3 from start_3_192

theorem period_3_192 : Period clock3 192 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_192 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p192_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_192).overflow = false
    rw [c3p192_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_192).overflow = false
    rw [c3p192_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_192).overflow = false
    rw [c3p192_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_192).overflow = false
    rw [c3p192_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_192).overflow = false
    rw [c3p192_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_192).overflow = false
    rw [c3p192_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_192).overflow = false
    rw [c3p192_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_192).overflow = false
    rw [c3p192_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_192).overflow = false
    rw [c3p192_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_192).overflow = false
    rw [c3p192_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_192).overflow = false
    rw [c3p192_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_192).overflow = false
    rw [c3p192_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_192).overflow = false
    rw [c3p192_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_192).overflow = false
    rw [c3p192_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_192).overflow = false
    rw [c3p192_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_192).overflow = false
    rw [c3p192_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_192).overflow = false
    rw [c3p192_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_192).overflow = false
    rw [c3p192_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_192).overflow = false
    rw [c3p192_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_192).overflow = false
    rw [c3p192_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_192).overflow = false
    rw [c3p192_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_192).overflow = false
    rw [c3p192_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_192).overflow = false
    rw [c3p192_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_192).overflow = false
    rw [c3p192_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_192).overflow = false
    rw [c3p192_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_192).overflow = false
    rw [c3p192_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_192).overflow = false
    rw [c3p192_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_192).overflow = false
    rw [c3p192_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_192).overflow = false
    rw [c3p192_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_192).overflow = false
    rw [c3p192_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_192).overflow = false
    rw [c3p192_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_192).overflow = false
    rw [c3p192_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_192).overflow = false
    rw [c3p192_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_192).overflow = false
    rw [c3p192_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_192) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_192).overflow = false
    rw [c3p192_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 193. -/
def start_3_193 : Level := canon clock3 193

checkpoints c3p193 := sched3 from start_3_193

theorem period_3_193 : Period clock3 193 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_193 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p193_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_193).overflow = false
    rw [c3p193_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_193).overflow = false
    rw [c3p193_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_193).overflow = false
    rw [c3p193_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_193).overflow = false
    rw [c3p193_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_193).overflow = false
    rw [c3p193_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_193).overflow = false
    rw [c3p193_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_193).overflow = false
    rw [c3p193_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_193).overflow = false
    rw [c3p193_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_193).overflow = false
    rw [c3p193_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_193).overflow = false
    rw [c3p193_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_193).overflow = false
    rw [c3p193_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_193).overflow = false
    rw [c3p193_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_193).overflow = false
    rw [c3p193_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_193).overflow = false
    rw [c3p193_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_193).overflow = false
    rw [c3p193_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_193).overflow = false
    rw [c3p193_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_193).overflow = false
    rw [c3p193_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_193).overflow = false
    rw [c3p193_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_193).overflow = false
    rw [c3p193_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_193).overflow = false
    rw [c3p193_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_193).overflow = false
    rw [c3p193_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_193).overflow = false
    rw [c3p193_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_193).overflow = false
    rw [c3p193_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_193).overflow = false
    rw [c3p193_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_193).overflow = false
    rw [c3p193_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_193).overflow = false
    rw [c3p193_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_193).overflow = false
    rw [c3p193_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_193).overflow = false
    rw [c3p193_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_193).overflow = false
    rw [c3p193_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_193).overflow = false
    rw [c3p193_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_193).overflow = false
    rw [c3p193_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_193).overflow = false
    rw [c3p193_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_193).overflow = false
    rw [c3p193_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_193).overflow = false
    rw [c3p193_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_193) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_193).overflow = false
    rw [c3p193_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 194. -/
def start_3_194 : Level := canon clock3 194

checkpoints c3p194 := sched3 from start_3_194

theorem period_3_194 : Period clock3 194 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_194 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p194_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_194).overflow = false
    rw [c3p194_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_194).overflow = false
    rw [c3p194_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_194).overflow = false
    rw [c3p194_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_194).overflow = false
    rw [c3p194_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_194).overflow = false
    rw [c3p194_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_194).overflow = false
    rw [c3p194_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_194).overflow = false
    rw [c3p194_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_194).overflow = false
    rw [c3p194_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_194).overflow = false
    rw [c3p194_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_194).overflow = false
    rw [c3p194_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_194).overflow = false
    rw [c3p194_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_194).overflow = false
    rw [c3p194_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_194).overflow = false
    rw [c3p194_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_194).overflow = false
    rw [c3p194_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_194).overflow = false
    rw [c3p194_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_194).overflow = false
    rw [c3p194_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_194).overflow = false
    rw [c3p194_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_194).overflow = false
    rw [c3p194_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_194).overflow = false
    rw [c3p194_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_194).overflow = false
    rw [c3p194_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_194).overflow = false
    rw [c3p194_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_194).overflow = false
    rw [c3p194_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_194).overflow = false
    rw [c3p194_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_194).overflow = false
    rw [c3p194_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_194).overflow = false
    rw [c3p194_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_194).overflow = false
    rw [c3p194_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_194).overflow = false
    rw [c3p194_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_194).overflow = false
    rw [c3p194_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_194).overflow = false
    rw [c3p194_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_194).overflow = false
    rw [c3p194_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_194).overflow = false
    rw [c3p194_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_194).overflow = false
    rw [c3p194_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_194).overflow = false
    rw [c3p194_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_194).overflow = false
    rw [c3p194_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_194) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_194).overflow = false
    rw [c3p194_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 195. -/
def start_3_195 : Level := canon clock3 195

checkpoints c3p195 := sched3 from start_3_195

theorem period_3_195 : Period clock3 195 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_195 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p195_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_195).overflow = false
    rw [c3p195_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_195).overflow = false
    rw [c3p195_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_195).overflow = false
    rw [c3p195_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_195).overflow = false
    rw [c3p195_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_195).overflow = false
    rw [c3p195_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_195).overflow = false
    rw [c3p195_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_195).overflow = false
    rw [c3p195_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_195).overflow = false
    rw [c3p195_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_195).overflow = false
    rw [c3p195_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_195).overflow = false
    rw [c3p195_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_195).overflow = false
    rw [c3p195_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_195).overflow = false
    rw [c3p195_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_195).overflow = false
    rw [c3p195_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_195).overflow = false
    rw [c3p195_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_195).overflow = false
    rw [c3p195_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_195).overflow = false
    rw [c3p195_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_195).overflow = false
    rw [c3p195_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_195).overflow = false
    rw [c3p195_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_195).overflow = false
    rw [c3p195_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_195).overflow = false
    rw [c3p195_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_195).overflow = false
    rw [c3p195_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_195).overflow = false
    rw [c3p195_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_195).overflow = false
    rw [c3p195_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_195).overflow = false
    rw [c3p195_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_195).overflow = false
    rw [c3p195_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_195).overflow = false
    rw [c3p195_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_195).overflow = false
    rw [c3p195_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_195).overflow = false
    rw [c3p195_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_195).overflow = false
    rw [c3p195_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_195).overflow = false
    rw [c3p195_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_195).overflow = false
    rw [c3p195_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_195).overflow = false
    rw [c3p195_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_195).overflow = false
    rw [c3p195_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_195).overflow = false
    rw [c3p195_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_195) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_195).overflow = false
    rw [c3p195_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 196. -/
def start_3_196 : Level := canon clock3 196

checkpoints c3p196 := sched3 from start_3_196

theorem period_3_196 : Period clock3 196 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_196 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p196_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_196).overflow = false
    rw [c3p196_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_196).overflow = false
    rw [c3p196_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_196).overflow = false
    rw [c3p196_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_196).overflow = false
    rw [c3p196_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_196).overflow = false
    rw [c3p196_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_196).overflow = false
    rw [c3p196_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_196).overflow = false
    rw [c3p196_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_196).overflow = false
    rw [c3p196_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_196).overflow = false
    rw [c3p196_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_196).overflow = false
    rw [c3p196_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_196).overflow = false
    rw [c3p196_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_196).overflow = false
    rw [c3p196_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_196).overflow = false
    rw [c3p196_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_196).overflow = false
    rw [c3p196_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_196).overflow = false
    rw [c3p196_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_196).overflow = false
    rw [c3p196_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_196).overflow = false
    rw [c3p196_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_196).overflow = false
    rw [c3p196_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_196).overflow = false
    rw [c3p196_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_196).overflow = false
    rw [c3p196_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_196).overflow = false
    rw [c3p196_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_196).overflow = false
    rw [c3p196_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_196).overflow = false
    rw [c3p196_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_196).overflow = false
    rw [c3p196_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_196).overflow = false
    rw [c3p196_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_196).overflow = false
    rw [c3p196_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_196).overflow = false
    rw [c3p196_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_196).overflow = false
    rw [c3p196_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_196).overflow = false
    rw [c3p196_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_196).overflow = false
    rw [c3p196_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_196).overflow = false
    rw [c3p196_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_196).overflow = false
    rw [c3p196_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_196).overflow = false
    rw [c3p196_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_196).overflow = false
    rw [c3p196_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_196) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_196).overflow = false
    rw [c3p196_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 197. -/
def start_3_197 : Level := canon clock3 197

checkpoints c3p197 := sched3 from start_3_197

theorem period_3_197 : Period clock3 197 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_197 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p197_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_197).overflow = false
    rw [c3p197_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_197).overflow = false
    rw [c3p197_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_197).overflow = false
    rw [c3p197_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_197).overflow = false
    rw [c3p197_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_197).overflow = false
    rw [c3p197_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_197).overflow = false
    rw [c3p197_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_197).overflow = false
    rw [c3p197_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_197).overflow = false
    rw [c3p197_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_197).overflow = false
    rw [c3p197_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_197).overflow = false
    rw [c3p197_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_197).overflow = false
    rw [c3p197_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_197).overflow = false
    rw [c3p197_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_197).overflow = false
    rw [c3p197_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_197).overflow = false
    rw [c3p197_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_197).overflow = false
    rw [c3p197_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_197).overflow = false
    rw [c3p197_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_197).overflow = false
    rw [c3p197_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_197).overflow = false
    rw [c3p197_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_197).overflow = false
    rw [c3p197_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_197).overflow = false
    rw [c3p197_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_197).overflow = false
    rw [c3p197_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_197).overflow = false
    rw [c3p197_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_197).overflow = false
    rw [c3p197_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_197).overflow = false
    rw [c3p197_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_197).overflow = false
    rw [c3p197_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_197).overflow = false
    rw [c3p197_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_197).overflow = false
    rw [c3p197_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_197).overflow = false
    rw [c3p197_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_197).overflow = false
    rw [c3p197_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_197).overflow = false
    rw [c3p197_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_197).overflow = false
    rw [c3p197_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_197).overflow = false
    rw [c3p197_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_197).overflow = false
    rw [c3p197_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_197).overflow = false
    rw [c3p197_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_197) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_197).overflow = false
    rw [c3p197_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 198. -/
def start_3_198 : Level := canon clock3 198

checkpoints c3p198 := sched3 from start_3_198

theorem period_3_198 : Period clock3 198 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_198 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p198_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_198).overflow = false
    rw [c3p198_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_198).overflow = false
    rw [c3p198_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_198).overflow = false
    rw [c3p198_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_198).overflow = false
    rw [c3p198_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_198).overflow = false
    rw [c3p198_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_198).overflow = false
    rw [c3p198_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_198).overflow = false
    rw [c3p198_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_198).overflow = false
    rw [c3p198_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_198).overflow = false
    rw [c3p198_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_198).overflow = false
    rw [c3p198_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_198).overflow = false
    rw [c3p198_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_198).overflow = false
    rw [c3p198_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_198).overflow = false
    rw [c3p198_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_198).overflow = false
    rw [c3p198_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_198).overflow = false
    rw [c3p198_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_198).overflow = false
    rw [c3p198_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_198).overflow = false
    rw [c3p198_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_198).overflow = false
    rw [c3p198_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_198).overflow = false
    rw [c3p198_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_198).overflow = false
    rw [c3p198_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_198).overflow = false
    rw [c3p198_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_198).overflow = false
    rw [c3p198_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_198).overflow = false
    rw [c3p198_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_198).overflow = false
    rw [c3p198_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_198).overflow = false
    rw [c3p198_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_198).overflow = false
    rw [c3p198_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_198).overflow = false
    rw [c3p198_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_198).overflow = false
    rw [c3p198_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_198).overflow = false
    rw [c3p198_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_198).overflow = false
    rw [c3p198_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_198).overflow = false
    rw [c3p198_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_198).overflow = false
    rw [c3p198_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_198).overflow = false
    rw [c3p198_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_198).overflow = false
    rw [c3p198_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_198) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_198).overflow = false
    rw [c3p198_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 199. -/
def start_3_199 : Level := canon clock3 199

checkpoints c3p199 := sched3 from start_3_199

theorem period_3_199 : Period clock3 199 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_199 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p199_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_199).overflow = false
    rw [c3p199_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_199).overflow = false
    rw [c3p199_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_199).overflow = false
    rw [c3p199_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_199).overflow = false
    rw [c3p199_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_199).overflow = false
    rw [c3p199_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_199).overflow = false
    rw [c3p199_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_199).overflow = false
    rw [c3p199_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_199).overflow = false
    rw [c3p199_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_199).overflow = false
    rw [c3p199_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_199).overflow = false
    rw [c3p199_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_199).overflow = false
    rw [c3p199_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_199).overflow = false
    rw [c3p199_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_199).overflow = false
    rw [c3p199_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_199).overflow = false
    rw [c3p199_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_199).overflow = false
    rw [c3p199_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_199).overflow = false
    rw [c3p199_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_199).overflow = false
    rw [c3p199_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_199).overflow = false
    rw [c3p199_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_199).overflow = false
    rw [c3p199_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_199).overflow = false
    rw [c3p199_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_199).overflow = false
    rw [c3p199_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_199).overflow = false
    rw [c3p199_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_199).overflow = false
    rw [c3p199_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_199).overflow = false
    rw [c3p199_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_199).overflow = false
    rw [c3p199_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_199).overflow = false
    rw [c3p199_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_199).overflow = false
    rw [c3p199_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_199).overflow = false
    rw [c3p199_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_199).overflow = false
    rw [c3p199_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_199).overflow = false
    rw [c3p199_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_199).overflow = false
    rw [c3p199_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_199).overflow = false
    rw [c3p199_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_199).overflow = false
    rw [c3p199_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_199).overflow = false
    rw [c3p199_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_199) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_199).overflow = false
    rw [c3p199_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 200. -/
def start_3_200 : Level := canon clock3 200

checkpoints c3p200 := sched3 from start_3_200

theorem period_3_200 : Period clock3 200 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_200 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p200_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_200).overflow = false
    rw [c3p200_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_200).overflow = false
    rw [c3p200_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_200).overflow = false
    rw [c3p200_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_200).overflow = false
    rw [c3p200_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_200).overflow = false
    rw [c3p200_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_200).overflow = false
    rw [c3p200_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_200).overflow = false
    rw [c3p200_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_200).overflow = false
    rw [c3p200_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_200).overflow = false
    rw [c3p200_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_200).overflow = false
    rw [c3p200_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_200).overflow = false
    rw [c3p200_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_200).overflow = false
    rw [c3p200_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_200).overflow = false
    rw [c3p200_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_200).overflow = false
    rw [c3p200_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_200).overflow = false
    rw [c3p200_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_200).overflow = false
    rw [c3p200_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_200).overflow = false
    rw [c3p200_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_200).overflow = false
    rw [c3p200_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_200).overflow = false
    rw [c3p200_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_200).overflow = false
    rw [c3p200_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_200).overflow = false
    rw [c3p200_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_200).overflow = false
    rw [c3p200_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_200).overflow = false
    rw [c3p200_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_200).overflow = false
    rw [c3p200_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_200).overflow = false
    rw [c3p200_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_200).overflow = false
    rw [c3p200_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_200).overflow = false
    rw [c3p200_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_200).overflow = false
    rw [c3p200_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_200).overflow = false
    rw [c3p200_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_200).overflow = false
    rw [c3p200_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_200).overflow = false
    rw [c3p200_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_200).overflow = false
    rw [c3p200_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_200).overflow = false
    rw [c3p200_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_200).overflow = false
    rw [c3p200_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_200) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_200).overflow = false
    rw [c3p200_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 201. -/
def start_3_201 : Level := canon clock3 201

checkpoints c3p201 := sched3 from start_3_201

theorem period_3_201 : Period clock3 201 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_201 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p201_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_201).overflow = false
    rw [c3p201_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_201).overflow = false
    rw [c3p201_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_201).overflow = false
    rw [c3p201_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_201).overflow = false
    rw [c3p201_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_201).overflow = false
    rw [c3p201_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_201).overflow = false
    rw [c3p201_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_201).overflow = false
    rw [c3p201_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_201).overflow = false
    rw [c3p201_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_201).overflow = false
    rw [c3p201_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_201).overflow = false
    rw [c3p201_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_201).overflow = false
    rw [c3p201_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_201).overflow = false
    rw [c3p201_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_201).overflow = false
    rw [c3p201_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_201).overflow = false
    rw [c3p201_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_201).overflow = false
    rw [c3p201_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_201).overflow = false
    rw [c3p201_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_201).overflow = false
    rw [c3p201_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_201).overflow = false
    rw [c3p201_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_201).overflow = false
    rw [c3p201_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_201).overflow = false
    rw [c3p201_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_201).overflow = false
    rw [c3p201_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_201).overflow = false
    rw [c3p201_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_201).overflow = false
    rw [c3p201_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_201).overflow = false
    rw [c3p201_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_201).overflow = false
    rw [c3p201_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_201).overflow = false
    rw [c3p201_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_201).overflow = false
    rw [c3p201_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_201).overflow = false
    rw [c3p201_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_201).overflow = false
    rw [c3p201_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_201).overflow = false
    rw [c3p201_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_201).overflow = false
    rw [c3p201_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_201).overflow = false
    rw [c3p201_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_201).overflow = false
    rw [c3p201_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_201).overflow = false
    rw [c3p201_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_201) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_201).overflow = false
    rw [c3p201_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 202. -/
def start_3_202 : Level := canon clock3 202

checkpoints c3p202 := sched3 from start_3_202

theorem period_3_202 : Period clock3 202 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_202 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p202_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_202).overflow = false
    rw [c3p202_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_202).overflow = false
    rw [c3p202_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_202).overflow = false
    rw [c3p202_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_202).overflow = false
    rw [c3p202_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_202).overflow = false
    rw [c3p202_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_202).overflow = false
    rw [c3p202_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_202).overflow = false
    rw [c3p202_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_202).overflow = false
    rw [c3p202_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_202).overflow = false
    rw [c3p202_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_202).overflow = false
    rw [c3p202_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_202).overflow = false
    rw [c3p202_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_202).overflow = false
    rw [c3p202_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_202).overflow = false
    rw [c3p202_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_202).overflow = false
    rw [c3p202_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_202).overflow = false
    rw [c3p202_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_202).overflow = false
    rw [c3p202_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_202).overflow = false
    rw [c3p202_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_202).overflow = false
    rw [c3p202_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_202).overflow = false
    rw [c3p202_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_202).overflow = false
    rw [c3p202_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_202).overflow = false
    rw [c3p202_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_202).overflow = false
    rw [c3p202_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_202).overflow = false
    rw [c3p202_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_202).overflow = false
    rw [c3p202_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_202).overflow = false
    rw [c3p202_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_202).overflow = false
    rw [c3p202_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_202).overflow = false
    rw [c3p202_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_202).overflow = false
    rw [c3p202_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_202).overflow = false
    rw [c3p202_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_202).overflow = false
    rw [c3p202_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_202).overflow = false
    rw [c3p202_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_202).overflow = false
    rw [c3p202_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_202).overflow = false
    rw [c3p202_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_202).overflow = false
    rw [c3p202_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_202) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_202).overflow = false
    rw [c3p202_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 203. -/
def start_3_203 : Level := canon clock3 203

checkpoints c3p203 := sched3 from start_3_203

theorem period_3_203 : Period clock3 203 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_203 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p203_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_203).overflow = false
    rw [c3p203_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_203).overflow = false
    rw [c3p203_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_203).overflow = false
    rw [c3p203_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_203).overflow = false
    rw [c3p203_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_203).overflow = false
    rw [c3p203_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_203).overflow = false
    rw [c3p203_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_203).overflow = false
    rw [c3p203_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_203).overflow = false
    rw [c3p203_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_203).overflow = false
    rw [c3p203_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_203).overflow = false
    rw [c3p203_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_203).overflow = false
    rw [c3p203_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_203).overflow = false
    rw [c3p203_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_203).overflow = false
    rw [c3p203_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_203).overflow = false
    rw [c3p203_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_203).overflow = false
    rw [c3p203_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_203).overflow = false
    rw [c3p203_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_203).overflow = false
    rw [c3p203_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_203).overflow = false
    rw [c3p203_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_203).overflow = false
    rw [c3p203_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_203).overflow = false
    rw [c3p203_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_203).overflow = false
    rw [c3p203_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_203).overflow = false
    rw [c3p203_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_203).overflow = false
    rw [c3p203_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_203).overflow = false
    rw [c3p203_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_203).overflow = false
    rw [c3p203_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_203).overflow = false
    rw [c3p203_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_203).overflow = false
    rw [c3p203_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_203).overflow = false
    rw [c3p203_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_203).overflow = false
    rw [c3p203_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_203).overflow = false
    rw [c3p203_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_203).overflow = false
    rw [c3p203_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_203).overflow = false
    rw [c3p203_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_203).overflow = false
    rw [c3p203_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_203).overflow = false
    rw [c3p203_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_203) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_203).overflow = false
    rw [c3p203_run_35]
    circuit_decide

theorem periods_3_192 (j : ℕ) (h1 : 192 ≤ j) (h2 : j < 204) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_192, period_3_193, period_3_194, period_3_195, period_3_196, period_3_197,
    period_3_198, period_3_199, period_3_200, period_3_201, period_3_202, period_3_203]

assert_standard_axioms periods_3_192

end Redstone.Exhaustive.HopperClock
