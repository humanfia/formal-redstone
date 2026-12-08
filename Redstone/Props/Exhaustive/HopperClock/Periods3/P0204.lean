import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `204 ≤ j < 216` (`periods_3_204`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 204. -/
def start_3_204 : Level := canon clock3 204

checkpoints c3p204 := sched3 from start_3_204

theorem period_3_204 : Period clock3 204 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_204 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p204_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_204).overflow = false
    rw [c3p204_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_204).overflow = false
    rw [c3p204_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_204).overflow = false
    rw [c3p204_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_204).overflow = false
    rw [c3p204_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_204).overflow = false
    rw [c3p204_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_204).overflow = false
    rw [c3p204_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_204).overflow = false
    rw [c3p204_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_204).overflow = false
    rw [c3p204_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_204).overflow = false
    rw [c3p204_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_204).overflow = false
    rw [c3p204_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_204).overflow = false
    rw [c3p204_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_204).overflow = false
    rw [c3p204_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_204).overflow = false
    rw [c3p204_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_204).overflow = false
    rw [c3p204_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_204).overflow = false
    rw [c3p204_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_204).overflow = false
    rw [c3p204_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_204).overflow = false
    rw [c3p204_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_204).overflow = false
    rw [c3p204_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_204).overflow = false
    rw [c3p204_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_204).overflow = false
    rw [c3p204_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_204).overflow = false
    rw [c3p204_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_204).overflow = false
    rw [c3p204_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_204).overflow = false
    rw [c3p204_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_204).overflow = false
    rw [c3p204_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_204).overflow = false
    rw [c3p204_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_204).overflow = false
    rw [c3p204_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_204).overflow = false
    rw [c3p204_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_204).overflow = false
    rw [c3p204_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_204).overflow = false
    rw [c3p204_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_204).overflow = false
    rw [c3p204_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_204).overflow = false
    rw [c3p204_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_204).overflow = false
    rw [c3p204_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_204).overflow = false
    rw [c3p204_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_204).overflow = false
    rw [c3p204_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_204) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_204).overflow = false
    rw [c3p204_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 205. -/
def start_3_205 : Level := canon clock3 205

checkpoints c3p205 := sched3 from start_3_205

theorem period_3_205 : Period clock3 205 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_205 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p205_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_205).overflow = false
    rw [c3p205_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_205).overflow = false
    rw [c3p205_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_205).overflow = false
    rw [c3p205_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_205).overflow = false
    rw [c3p205_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_205).overflow = false
    rw [c3p205_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_205).overflow = false
    rw [c3p205_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_205).overflow = false
    rw [c3p205_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_205).overflow = false
    rw [c3p205_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_205).overflow = false
    rw [c3p205_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_205).overflow = false
    rw [c3p205_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_205).overflow = false
    rw [c3p205_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_205).overflow = false
    rw [c3p205_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_205).overflow = false
    rw [c3p205_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_205).overflow = false
    rw [c3p205_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_205).overflow = false
    rw [c3p205_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_205).overflow = false
    rw [c3p205_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_205).overflow = false
    rw [c3p205_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_205).overflow = false
    rw [c3p205_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_205).overflow = false
    rw [c3p205_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_205).overflow = false
    rw [c3p205_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_205).overflow = false
    rw [c3p205_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_205).overflow = false
    rw [c3p205_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_205).overflow = false
    rw [c3p205_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_205).overflow = false
    rw [c3p205_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_205).overflow = false
    rw [c3p205_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_205).overflow = false
    rw [c3p205_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_205).overflow = false
    rw [c3p205_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_205).overflow = false
    rw [c3p205_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_205).overflow = false
    rw [c3p205_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_205).overflow = false
    rw [c3p205_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_205).overflow = false
    rw [c3p205_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_205).overflow = false
    rw [c3p205_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_205).overflow = false
    rw [c3p205_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_205).overflow = false
    rw [c3p205_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_205) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_205).overflow = false
    rw [c3p205_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 206. -/
def start_3_206 : Level := canon clock3 206

checkpoints c3p206 := sched3 from start_3_206

theorem period_3_206 : Period clock3 206 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_206 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p206_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_206).overflow = false
    rw [c3p206_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_206).overflow = false
    rw [c3p206_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_206).overflow = false
    rw [c3p206_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_206).overflow = false
    rw [c3p206_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_206).overflow = false
    rw [c3p206_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_206).overflow = false
    rw [c3p206_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_206).overflow = false
    rw [c3p206_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_206).overflow = false
    rw [c3p206_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_206).overflow = false
    rw [c3p206_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_206).overflow = false
    rw [c3p206_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_206).overflow = false
    rw [c3p206_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_206).overflow = false
    rw [c3p206_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_206).overflow = false
    rw [c3p206_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_206).overflow = false
    rw [c3p206_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_206).overflow = false
    rw [c3p206_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_206).overflow = false
    rw [c3p206_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_206).overflow = false
    rw [c3p206_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_206).overflow = false
    rw [c3p206_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_206).overflow = false
    rw [c3p206_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_206).overflow = false
    rw [c3p206_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_206).overflow = false
    rw [c3p206_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_206).overflow = false
    rw [c3p206_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_206).overflow = false
    rw [c3p206_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_206).overflow = false
    rw [c3p206_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_206).overflow = false
    rw [c3p206_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_206).overflow = false
    rw [c3p206_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_206).overflow = false
    rw [c3p206_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_206).overflow = false
    rw [c3p206_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_206).overflow = false
    rw [c3p206_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_206).overflow = false
    rw [c3p206_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_206).overflow = false
    rw [c3p206_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_206).overflow = false
    rw [c3p206_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_206).overflow = false
    rw [c3p206_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_206).overflow = false
    rw [c3p206_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_206) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_206).overflow = false
    rw [c3p206_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 207. -/
def start_3_207 : Level := canon clock3 207

checkpoints c3p207 := sched3 from start_3_207

theorem period_3_207 : Period clock3 207 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_207 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p207_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_207).overflow = false
    rw [c3p207_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_207).overflow = false
    rw [c3p207_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_207).overflow = false
    rw [c3p207_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_207).overflow = false
    rw [c3p207_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_207).overflow = false
    rw [c3p207_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_207).overflow = false
    rw [c3p207_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_207).overflow = false
    rw [c3p207_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_207).overflow = false
    rw [c3p207_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_207).overflow = false
    rw [c3p207_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_207).overflow = false
    rw [c3p207_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_207).overflow = false
    rw [c3p207_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_207).overflow = false
    rw [c3p207_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_207).overflow = false
    rw [c3p207_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_207).overflow = false
    rw [c3p207_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_207).overflow = false
    rw [c3p207_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_207).overflow = false
    rw [c3p207_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_207).overflow = false
    rw [c3p207_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_207).overflow = false
    rw [c3p207_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_207).overflow = false
    rw [c3p207_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_207).overflow = false
    rw [c3p207_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_207).overflow = false
    rw [c3p207_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_207).overflow = false
    rw [c3p207_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_207).overflow = false
    rw [c3p207_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_207).overflow = false
    rw [c3p207_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_207).overflow = false
    rw [c3p207_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_207).overflow = false
    rw [c3p207_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_207).overflow = false
    rw [c3p207_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_207).overflow = false
    rw [c3p207_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_207).overflow = false
    rw [c3p207_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_207).overflow = false
    rw [c3p207_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_207).overflow = false
    rw [c3p207_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_207).overflow = false
    rw [c3p207_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_207).overflow = false
    rw [c3p207_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_207).overflow = false
    rw [c3p207_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_207) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_207).overflow = false
    rw [c3p207_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 208. -/
def start_3_208 : Level := canon clock3 208

checkpoints c3p208 := sched3 from start_3_208

theorem period_3_208 : Period clock3 208 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_208 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p208_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_208).overflow = false
    rw [c3p208_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_208).overflow = false
    rw [c3p208_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_208).overflow = false
    rw [c3p208_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_208).overflow = false
    rw [c3p208_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_208).overflow = false
    rw [c3p208_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_208).overflow = false
    rw [c3p208_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_208).overflow = false
    rw [c3p208_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_208).overflow = false
    rw [c3p208_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_208).overflow = false
    rw [c3p208_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_208).overflow = false
    rw [c3p208_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_208).overflow = false
    rw [c3p208_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_208).overflow = false
    rw [c3p208_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_208).overflow = false
    rw [c3p208_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_208).overflow = false
    rw [c3p208_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_208).overflow = false
    rw [c3p208_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_208).overflow = false
    rw [c3p208_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_208).overflow = false
    rw [c3p208_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_208).overflow = false
    rw [c3p208_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_208).overflow = false
    rw [c3p208_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_208).overflow = false
    rw [c3p208_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_208).overflow = false
    rw [c3p208_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_208).overflow = false
    rw [c3p208_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_208).overflow = false
    rw [c3p208_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_208).overflow = false
    rw [c3p208_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_208).overflow = false
    rw [c3p208_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_208).overflow = false
    rw [c3p208_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_208).overflow = false
    rw [c3p208_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_208).overflow = false
    rw [c3p208_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_208).overflow = false
    rw [c3p208_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_208).overflow = false
    rw [c3p208_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_208).overflow = false
    rw [c3p208_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_208).overflow = false
    rw [c3p208_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_208).overflow = false
    rw [c3p208_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_208).overflow = false
    rw [c3p208_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_208) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_208).overflow = false
    rw [c3p208_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 209. -/
def start_3_209 : Level := canon clock3 209

checkpoints c3p209 := sched3 from start_3_209

theorem period_3_209 : Period clock3 209 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_209 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p209_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_209).overflow = false
    rw [c3p209_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_209).overflow = false
    rw [c3p209_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_209).overflow = false
    rw [c3p209_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_209).overflow = false
    rw [c3p209_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_209).overflow = false
    rw [c3p209_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_209).overflow = false
    rw [c3p209_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_209).overflow = false
    rw [c3p209_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_209).overflow = false
    rw [c3p209_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_209).overflow = false
    rw [c3p209_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_209).overflow = false
    rw [c3p209_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_209).overflow = false
    rw [c3p209_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_209).overflow = false
    rw [c3p209_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_209).overflow = false
    rw [c3p209_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_209).overflow = false
    rw [c3p209_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_209).overflow = false
    rw [c3p209_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_209).overflow = false
    rw [c3p209_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_209).overflow = false
    rw [c3p209_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_209).overflow = false
    rw [c3p209_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_209).overflow = false
    rw [c3p209_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_209).overflow = false
    rw [c3p209_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_209).overflow = false
    rw [c3p209_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_209).overflow = false
    rw [c3p209_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_209).overflow = false
    rw [c3p209_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_209).overflow = false
    rw [c3p209_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_209).overflow = false
    rw [c3p209_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_209).overflow = false
    rw [c3p209_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_209).overflow = false
    rw [c3p209_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_209).overflow = false
    rw [c3p209_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_209).overflow = false
    rw [c3p209_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_209).overflow = false
    rw [c3p209_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_209).overflow = false
    rw [c3p209_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_209).overflow = false
    rw [c3p209_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_209).overflow = false
    rw [c3p209_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_209).overflow = false
    rw [c3p209_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_209) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_209).overflow = false
    rw [c3p209_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 210. -/
def start_3_210 : Level := canon clock3 210

checkpoints c3p210 := sched3 from start_3_210

theorem period_3_210 : Period clock3 210 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_210 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p210_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_210).overflow = false
    rw [c3p210_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_210).overflow = false
    rw [c3p210_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_210).overflow = false
    rw [c3p210_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_210).overflow = false
    rw [c3p210_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_210).overflow = false
    rw [c3p210_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_210).overflow = false
    rw [c3p210_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_210).overflow = false
    rw [c3p210_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_210).overflow = false
    rw [c3p210_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_210).overflow = false
    rw [c3p210_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_210).overflow = false
    rw [c3p210_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_210).overflow = false
    rw [c3p210_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_210).overflow = false
    rw [c3p210_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_210).overflow = false
    rw [c3p210_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_210).overflow = false
    rw [c3p210_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_210).overflow = false
    rw [c3p210_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_210).overflow = false
    rw [c3p210_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_210).overflow = false
    rw [c3p210_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_210).overflow = false
    rw [c3p210_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_210).overflow = false
    rw [c3p210_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_210).overflow = false
    rw [c3p210_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_210).overflow = false
    rw [c3p210_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_210).overflow = false
    rw [c3p210_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_210).overflow = false
    rw [c3p210_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_210).overflow = false
    rw [c3p210_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_210).overflow = false
    rw [c3p210_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_210).overflow = false
    rw [c3p210_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_210).overflow = false
    rw [c3p210_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_210).overflow = false
    rw [c3p210_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_210).overflow = false
    rw [c3p210_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_210).overflow = false
    rw [c3p210_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_210).overflow = false
    rw [c3p210_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_210).overflow = false
    rw [c3p210_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_210).overflow = false
    rw [c3p210_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_210).overflow = false
    rw [c3p210_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_210) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_210).overflow = false
    rw [c3p210_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 211. -/
def start_3_211 : Level := canon clock3 211

checkpoints c3p211 := sched3 from start_3_211

theorem period_3_211 : Period clock3 211 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_211 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p211_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_211).overflow = false
    rw [c3p211_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_211).overflow = false
    rw [c3p211_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_211).overflow = false
    rw [c3p211_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_211).overflow = false
    rw [c3p211_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_211).overflow = false
    rw [c3p211_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_211).overflow = false
    rw [c3p211_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_211).overflow = false
    rw [c3p211_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_211).overflow = false
    rw [c3p211_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_211).overflow = false
    rw [c3p211_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_211).overflow = false
    rw [c3p211_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_211).overflow = false
    rw [c3p211_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_211).overflow = false
    rw [c3p211_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_211).overflow = false
    rw [c3p211_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_211).overflow = false
    rw [c3p211_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_211).overflow = false
    rw [c3p211_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_211).overflow = false
    rw [c3p211_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_211).overflow = false
    rw [c3p211_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_211).overflow = false
    rw [c3p211_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_211).overflow = false
    rw [c3p211_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_211).overflow = false
    rw [c3p211_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_211).overflow = false
    rw [c3p211_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_211).overflow = false
    rw [c3p211_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_211).overflow = false
    rw [c3p211_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_211).overflow = false
    rw [c3p211_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_211).overflow = false
    rw [c3p211_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_211).overflow = false
    rw [c3p211_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_211).overflow = false
    rw [c3p211_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_211).overflow = false
    rw [c3p211_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_211).overflow = false
    rw [c3p211_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_211).overflow = false
    rw [c3p211_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_211).overflow = false
    rw [c3p211_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_211).overflow = false
    rw [c3p211_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_211).overflow = false
    rw [c3p211_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_211).overflow = false
    rw [c3p211_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_211) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_211).overflow = false
    rw [c3p211_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 212. -/
def start_3_212 : Level := canon clock3 212

checkpoints c3p212 := sched3 from start_3_212

theorem period_3_212 : Period clock3 212 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_212 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p212_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_212).overflow = false
    rw [c3p212_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_212).overflow = false
    rw [c3p212_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_212).overflow = false
    rw [c3p212_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_212).overflow = false
    rw [c3p212_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_212).overflow = false
    rw [c3p212_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_212).overflow = false
    rw [c3p212_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_212).overflow = false
    rw [c3p212_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_212).overflow = false
    rw [c3p212_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_212).overflow = false
    rw [c3p212_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_212).overflow = false
    rw [c3p212_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_212).overflow = false
    rw [c3p212_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_212).overflow = false
    rw [c3p212_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_212).overflow = false
    rw [c3p212_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_212).overflow = false
    rw [c3p212_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_212).overflow = false
    rw [c3p212_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_212).overflow = false
    rw [c3p212_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_212).overflow = false
    rw [c3p212_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_212).overflow = false
    rw [c3p212_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_212).overflow = false
    rw [c3p212_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_212).overflow = false
    rw [c3p212_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_212).overflow = false
    rw [c3p212_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_212).overflow = false
    rw [c3p212_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_212).overflow = false
    rw [c3p212_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_212).overflow = false
    rw [c3p212_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_212).overflow = false
    rw [c3p212_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_212).overflow = false
    rw [c3p212_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_212).overflow = false
    rw [c3p212_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_212).overflow = false
    rw [c3p212_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_212).overflow = false
    rw [c3p212_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_212).overflow = false
    rw [c3p212_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_212).overflow = false
    rw [c3p212_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_212).overflow = false
    rw [c3p212_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_212).overflow = false
    rw [c3p212_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_212).overflow = false
    rw [c3p212_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_212) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_212).overflow = false
    rw [c3p212_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 213. -/
def start_3_213 : Level := canon clock3 213

checkpoints c3p213 := sched3 from start_3_213

theorem period_3_213 : Period clock3 213 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_213 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p213_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_213).overflow = false
    rw [c3p213_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_213).overflow = false
    rw [c3p213_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_213).overflow = false
    rw [c3p213_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_213).overflow = false
    rw [c3p213_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_213).overflow = false
    rw [c3p213_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_213).overflow = false
    rw [c3p213_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_213).overflow = false
    rw [c3p213_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_213).overflow = false
    rw [c3p213_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_213).overflow = false
    rw [c3p213_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_213).overflow = false
    rw [c3p213_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_213).overflow = false
    rw [c3p213_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_213).overflow = false
    rw [c3p213_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_213).overflow = false
    rw [c3p213_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_213).overflow = false
    rw [c3p213_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_213).overflow = false
    rw [c3p213_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_213).overflow = false
    rw [c3p213_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_213).overflow = false
    rw [c3p213_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_213).overflow = false
    rw [c3p213_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_213).overflow = false
    rw [c3p213_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_213).overflow = false
    rw [c3p213_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_213).overflow = false
    rw [c3p213_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_213).overflow = false
    rw [c3p213_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_213).overflow = false
    rw [c3p213_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_213).overflow = false
    rw [c3p213_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_213).overflow = false
    rw [c3p213_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_213).overflow = false
    rw [c3p213_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_213).overflow = false
    rw [c3p213_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_213).overflow = false
    rw [c3p213_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_213).overflow = false
    rw [c3p213_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_213).overflow = false
    rw [c3p213_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_213).overflow = false
    rw [c3p213_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_213).overflow = false
    rw [c3p213_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_213).overflow = false
    rw [c3p213_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_213).overflow = false
    rw [c3p213_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_213) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_213).overflow = false
    rw [c3p213_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 214. -/
def start_3_214 : Level := canon clock3 214

checkpoints c3p214 := sched3 from start_3_214

theorem period_3_214 : Period clock3 214 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_214 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p214_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_214).overflow = false
    rw [c3p214_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_214).overflow = false
    rw [c3p214_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_214).overflow = false
    rw [c3p214_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_214).overflow = false
    rw [c3p214_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_214).overflow = false
    rw [c3p214_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_214).overflow = false
    rw [c3p214_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_214).overflow = false
    rw [c3p214_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_214).overflow = false
    rw [c3p214_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_214).overflow = false
    rw [c3p214_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_214).overflow = false
    rw [c3p214_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_214).overflow = false
    rw [c3p214_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_214).overflow = false
    rw [c3p214_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_214).overflow = false
    rw [c3p214_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_214).overflow = false
    rw [c3p214_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_214).overflow = false
    rw [c3p214_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_214).overflow = false
    rw [c3p214_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_214).overflow = false
    rw [c3p214_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_214).overflow = false
    rw [c3p214_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_214).overflow = false
    rw [c3p214_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_214).overflow = false
    rw [c3p214_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_214).overflow = false
    rw [c3p214_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_214).overflow = false
    rw [c3p214_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_214).overflow = false
    rw [c3p214_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_214).overflow = false
    rw [c3p214_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_214).overflow = false
    rw [c3p214_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_214).overflow = false
    rw [c3p214_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_214).overflow = false
    rw [c3p214_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_214).overflow = false
    rw [c3p214_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_214).overflow = false
    rw [c3p214_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_214).overflow = false
    rw [c3p214_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_214).overflow = false
    rw [c3p214_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_214).overflow = false
    rw [c3p214_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_214).overflow = false
    rw [c3p214_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_214).overflow = false
    rw [c3p214_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_214) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_214).overflow = false
    rw [c3p214_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 215. -/
def start_3_215 : Level := canon clock3 215

checkpoints c3p215 := sched3 from start_3_215

theorem period_3_215 : Period clock3 215 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_215 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p215_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_215).overflow = false
    rw [c3p215_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_215).overflow = false
    rw [c3p215_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_215).overflow = false
    rw [c3p215_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_215).overflow = false
    rw [c3p215_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_215).overflow = false
    rw [c3p215_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_215).overflow = false
    rw [c3p215_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_215).overflow = false
    rw [c3p215_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_215).overflow = false
    rw [c3p215_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_215).overflow = false
    rw [c3p215_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_215).overflow = false
    rw [c3p215_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_215).overflow = false
    rw [c3p215_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_215).overflow = false
    rw [c3p215_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_215).overflow = false
    rw [c3p215_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_215).overflow = false
    rw [c3p215_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_215).overflow = false
    rw [c3p215_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_215).overflow = false
    rw [c3p215_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_215).overflow = false
    rw [c3p215_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_215).overflow = false
    rw [c3p215_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_215).overflow = false
    rw [c3p215_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_215).overflow = false
    rw [c3p215_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_215).overflow = false
    rw [c3p215_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_215).overflow = false
    rw [c3p215_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_215).overflow = false
    rw [c3p215_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_215).overflow = false
    rw [c3p215_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_215).overflow = false
    rw [c3p215_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_215).overflow = false
    rw [c3p215_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_215).overflow = false
    rw [c3p215_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_215).overflow = false
    rw [c3p215_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_215).overflow = false
    rw [c3p215_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_215).overflow = false
    rw [c3p215_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_215).overflow = false
    rw [c3p215_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_215).overflow = false
    rw [c3p215_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_215).overflow = false
    rw [c3p215_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_215).overflow = false
    rw [c3p215_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_215) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_215).overflow = false
    rw [c3p215_run_35]
    circuit_decide

theorem periods_3_204 (j : ℕ) (h1 : 204 ≤ j) (h2 : j < 216) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_204, period_3_205, period_3_206, period_3_207, period_3_208, period_3_209,
    period_3_210, period_3_211, period_3_212, period_3_213, period_3_214, period_3_215]

assert_standard_axioms periods_3_204

end Redstone.Exhaustive.HopperClock
