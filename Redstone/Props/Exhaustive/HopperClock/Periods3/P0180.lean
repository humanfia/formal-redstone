import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `180 ≤ j < 192` (`periods_3_180`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 180. -/
def start_3_180 : Level := canon clock3 180

checkpoints c3p180 := sched3 from start_3_180

theorem period_3_180 : Period clock3 180 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_180 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p180_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_180).overflow = false
    rw [c3p180_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_180).overflow = false
    rw [c3p180_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_180).overflow = false
    rw [c3p180_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_180).overflow = false
    rw [c3p180_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_180).overflow = false
    rw [c3p180_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_180).overflow = false
    rw [c3p180_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_180).overflow = false
    rw [c3p180_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_180).overflow = false
    rw [c3p180_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_180).overflow = false
    rw [c3p180_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_180).overflow = false
    rw [c3p180_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_180).overflow = false
    rw [c3p180_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_180).overflow = false
    rw [c3p180_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_180).overflow = false
    rw [c3p180_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_180).overflow = false
    rw [c3p180_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_180).overflow = false
    rw [c3p180_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_180).overflow = false
    rw [c3p180_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_180).overflow = false
    rw [c3p180_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_180).overflow = false
    rw [c3p180_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_180).overflow = false
    rw [c3p180_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_180).overflow = false
    rw [c3p180_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_180).overflow = false
    rw [c3p180_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_180).overflow = false
    rw [c3p180_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_180).overflow = false
    rw [c3p180_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_180).overflow = false
    rw [c3p180_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_180).overflow = false
    rw [c3p180_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_180).overflow = false
    rw [c3p180_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_180).overflow = false
    rw [c3p180_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_180).overflow = false
    rw [c3p180_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_180).overflow = false
    rw [c3p180_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_180).overflow = false
    rw [c3p180_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_180).overflow = false
    rw [c3p180_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_180).overflow = false
    rw [c3p180_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_180).overflow = false
    rw [c3p180_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_180).overflow = false
    rw [c3p180_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_180) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_180).overflow = false
    rw [c3p180_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 181. -/
def start_3_181 : Level := canon clock3 181

checkpoints c3p181 := sched3 from start_3_181

theorem period_3_181 : Period clock3 181 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_181 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p181_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_181).overflow = false
    rw [c3p181_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_181).overflow = false
    rw [c3p181_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_181).overflow = false
    rw [c3p181_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_181).overflow = false
    rw [c3p181_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_181).overflow = false
    rw [c3p181_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_181).overflow = false
    rw [c3p181_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_181).overflow = false
    rw [c3p181_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_181).overflow = false
    rw [c3p181_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_181).overflow = false
    rw [c3p181_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_181).overflow = false
    rw [c3p181_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_181).overflow = false
    rw [c3p181_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_181).overflow = false
    rw [c3p181_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_181).overflow = false
    rw [c3p181_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_181).overflow = false
    rw [c3p181_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_181).overflow = false
    rw [c3p181_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_181).overflow = false
    rw [c3p181_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_181).overflow = false
    rw [c3p181_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_181).overflow = false
    rw [c3p181_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_181).overflow = false
    rw [c3p181_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_181).overflow = false
    rw [c3p181_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_181).overflow = false
    rw [c3p181_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_181).overflow = false
    rw [c3p181_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_181).overflow = false
    rw [c3p181_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_181).overflow = false
    rw [c3p181_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_181).overflow = false
    rw [c3p181_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_181).overflow = false
    rw [c3p181_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_181).overflow = false
    rw [c3p181_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_181).overflow = false
    rw [c3p181_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_181).overflow = false
    rw [c3p181_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_181).overflow = false
    rw [c3p181_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_181).overflow = false
    rw [c3p181_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_181).overflow = false
    rw [c3p181_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_181).overflow = false
    rw [c3p181_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_181).overflow = false
    rw [c3p181_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_181) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_181).overflow = false
    rw [c3p181_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 182. -/
def start_3_182 : Level := canon clock3 182

checkpoints c3p182 := sched3 from start_3_182

theorem period_3_182 : Period clock3 182 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_182 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p182_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_182).overflow = false
    rw [c3p182_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_182).overflow = false
    rw [c3p182_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_182).overflow = false
    rw [c3p182_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_182).overflow = false
    rw [c3p182_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_182).overflow = false
    rw [c3p182_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_182).overflow = false
    rw [c3p182_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_182).overflow = false
    rw [c3p182_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_182).overflow = false
    rw [c3p182_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_182).overflow = false
    rw [c3p182_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_182).overflow = false
    rw [c3p182_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_182).overflow = false
    rw [c3p182_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_182).overflow = false
    rw [c3p182_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_182).overflow = false
    rw [c3p182_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_182).overflow = false
    rw [c3p182_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_182).overflow = false
    rw [c3p182_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_182).overflow = false
    rw [c3p182_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_182).overflow = false
    rw [c3p182_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_182).overflow = false
    rw [c3p182_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_182).overflow = false
    rw [c3p182_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_182).overflow = false
    rw [c3p182_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_182).overflow = false
    rw [c3p182_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_182).overflow = false
    rw [c3p182_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_182).overflow = false
    rw [c3p182_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_182).overflow = false
    rw [c3p182_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_182).overflow = false
    rw [c3p182_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_182).overflow = false
    rw [c3p182_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_182).overflow = false
    rw [c3p182_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_182).overflow = false
    rw [c3p182_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_182).overflow = false
    rw [c3p182_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_182).overflow = false
    rw [c3p182_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_182).overflow = false
    rw [c3p182_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_182).overflow = false
    rw [c3p182_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_182).overflow = false
    rw [c3p182_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_182).overflow = false
    rw [c3p182_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_182) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_182).overflow = false
    rw [c3p182_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 183. -/
def start_3_183 : Level := canon clock3 183

checkpoints c3p183 := sched3 from start_3_183

theorem period_3_183 : Period clock3 183 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_183 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p183_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_183).overflow = false
    rw [c3p183_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_183).overflow = false
    rw [c3p183_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_183).overflow = false
    rw [c3p183_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_183).overflow = false
    rw [c3p183_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_183).overflow = false
    rw [c3p183_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_183).overflow = false
    rw [c3p183_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_183).overflow = false
    rw [c3p183_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_183).overflow = false
    rw [c3p183_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_183).overflow = false
    rw [c3p183_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_183).overflow = false
    rw [c3p183_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_183).overflow = false
    rw [c3p183_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_183).overflow = false
    rw [c3p183_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_183).overflow = false
    rw [c3p183_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_183).overflow = false
    rw [c3p183_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_183).overflow = false
    rw [c3p183_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_183).overflow = false
    rw [c3p183_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_183).overflow = false
    rw [c3p183_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_183).overflow = false
    rw [c3p183_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_183).overflow = false
    rw [c3p183_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_183).overflow = false
    rw [c3p183_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_183).overflow = false
    rw [c3p183_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_183).overflow = false
    rw [c3p183_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_183).overflow = false
    rw [c3p183_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_183).overflow = false
    rw [c3p183_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_183).overflow = false
    rw [c3p183_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_183).overflow = false
    rw [c3p183_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_183).overflow = false
    rw [c3p183_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_183).overflow = false
    rw [c3p183_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_183).overflow = false
    rw [c3p183_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_183).overflow = false
    rw [c3p183_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_183).overflow = false
    rw [c3p183_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_183).overflow = false
    rw [c3p183_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_183).overflow = false
    rw [c3p183_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_183).overflow = false
    rw [c3p183_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_183) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_183).overflow = false
    rw [c3p183_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 184. -/
def start_3_184 : Level := canon clock3 184

checkpoints c3p184 := sched3 from start_3_184

theorem period_3_184 : Period clock3 184 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_184 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p184_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_184).overflow = false
    rw [c3p184_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_184).overflow = false
    rw [c3p184_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_184).overflow = false
    rw [c3p184_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_184).overflow = false
    rw [c3p184_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_184).overflow = false
    rw [c3p184_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_184).overflow = false
    rw [c3p184_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_184).overflow = false
    rw [c3p184_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_184).overflow = false
    rw [c3p184_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_184).overflow = false
    rw [c3p184_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_184).overflow = false
    rw [c3p184_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_184).overflow = false
    rw [c3p184_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_184).overflow = false
    rw [c3p184_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_184).overflow = false
    rw [c3p184_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_184).overflow = false
    rw [c3p184_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_184).overflow = false
    rw [c3p184_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_184).overflow = false
    rw [c3p184_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_184).overflow = false
    rw [c3p184_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_184).overflow = false
    rw [c3p184_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_184).overflow = false
    rw [c3p184_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_184).overflow = false
    rw [c3p184_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_184).overflow = false
    rw [c3p184_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_184).overflow = false
    rw [c3p184_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_184).overflow = false
    rw [c3p184_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_184).overflow = false
    rw [c3p184_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_184).overflow = false
    rw [c3p184_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_184).overflow = false
    rw [c3p184_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_184).overflow = false
    rw [c3p184_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_184).overflow = false
    rw [c3p184_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_184).overflow = false
    rw [c3p184_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_184).overflow = false
    rw [c3p184_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_184).overflow = false
    rw [c3p184_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_184).overflow = false
    rw [c3p184_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_184).overflow = false
    rw [c3p184_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_184).overflow = false
    rw [c3p184_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_184) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_184).overflow = false
    rw [c3p184_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 185. -/
def start_3_185 : Level := canon clock3 185

checkpoints c3p185 := sched3 from start_3_185

theorem period_3_185 : Period clock3 185 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_185 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p185_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_185).overflow = false
    rw [c3p185_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_185).overflow = false
    rw [c3p185_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_185).overflow = false
    rw [c3p185_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_185).overflow = false
    rw [c3p185_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_185).overflow = false
    rw [c3p185_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_185).overflow = false
    rw [c3p185_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_185).overflow = false
    rw [c3p185_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_185).overflow = false
    rw [c3p185_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_185).overflow = false
    rw [c3p185_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_185).overflow = false
    rw [c3p185_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_185).overflow = false
    rw [c3p185_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_185).overflow = false
    rw [c3p185_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_185).overflow = false
    rw [c3p185_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_185).overflow = false
    rw [c3p185_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_185).overflow = false
    rw [c3p185_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_185).overflow = false
    rw [c3p185_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_185).overflow = false
    rw [c3p185_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_185).overflow = false
    rw [c3p185_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_185).overflow = false
    rw [c3p185_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_185).overflow = false
    rw [c3p185_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_185).overflow = false
    rw [c3p185_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_185).overflow = false
    rw [c3p185_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_185).overflow = false
    rw [c3p185_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_185).overflow = false
    rw [c3p185_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_185).overflow = false
    rw [c3p185_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_185).overflow = false
    rw [c3p185_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_185).overflow = false
    rw [c3p185_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_185).overflow = false
    rw [c3p185_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_185).overflow = false
    rw [c3p185_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_185).overflow = false
    rw [c3p185_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_185).overflow = false
    rw [c3p185_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_185).overflow = false
    rw [c3p185_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_185).overflow = false
    rw [c3p185_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_185).overflow = false
    rw [c3p185_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_185) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_185).overflow = false
    rw [c3p185_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 186. -/
def start_3_186 : Level := canon clock3 186

checkpoints c3p186 := sched3 from start_3_186

theorem period_3_186 : Period clock3 186 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_186 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p186_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_186).overflow = false
    rw [c3p186_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_186).overflow = false
    rw [c3p186_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_186).overflow = false
    rw [c3p186_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_186).overflow = false
    rw [c3p186_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_186).overflow = false
    rw [c3p186_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_186).overflow = false
    rw [c3p186_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_186).overflow = false
    rw [c3p186_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_186).overflow = false
    rw [c3p186_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_186).overflow = false
    rw [c3p186_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_186).overflow = false
    rw [c3p186_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_186).overflow = false
    rw [c3p186_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_186).overflow = false
    rw [c3p186_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_186).overflow = false
    rw [c3p186_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_186).overflow = false
    rw [c3p186_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_186).overflow = false
    rw [c3p186_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_186).overflow = false
    rw [c3p186_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_186).overflow = false
    rw [c3p186_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_186).overflow = false
    rw [c3p186_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_186).overflow = false
    rw [c3p186_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_186).overflow = false
    rw [c3p186_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_186).overflow = false
    rw [c3p186_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_186).overflow = false
    rw [c3p186_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_186).overflow = false
    rw [c3p186_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_186).overflow = false
    rw [c3p186_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_186).overflow = false
    rw [c3p186_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_186).overflow = false
    rw [c3p186_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_186).overflow = false
    rw [c3p186_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_186).overflow = false
    rw [c3p186_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_186).overflow = false
    rw [c3p186_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_186).overflow = false
    rw [c3p186_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_186).overflow = false
    rw [c3p186_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_186).overflow = false
    rw [c3p186_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_186).overflow = false
    rw [c3p186_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_186).overflow = false
    rw [c3p186_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_186) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_186).overflow = false
    rw [c3p186_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 187. -/
def start_3_187 : Level := canon clock3 187

checkpoints c3p187 := sched3 from start_3_187

theorem period_3_187 : Period clock3 187 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_187 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p187_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_187).overflow = false
    rw [c3p187_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_187).overflow = false
    rw [c3p187_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_187).overflow = false
    rw [c3p187_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_187).overflow = false
    rw [c3p187_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_187).overflow = false
    rw [c3p187_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_187).overflow = false
    rw [c3p187_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_187).overflow = false
    rw [c3p187_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_187).overflow = false
    rw [c3p187_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_187).overflow = false
    rw [c3p187_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_187).overflow = false
    rw [c3p187_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_187).overflow = false
    rw [c3p187_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_187).overflow = false
    rw [c3p187_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_187).overflow = false
    rw [c3p187_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_187).overflow = false
    rw [c3p187_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_187).overflow = false
    rw [c3p187_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_187).overflow = false
    rw [c3p187_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_187).overflow = false
    rw [c3p187_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_187).overflow = false
    rw [c3p187_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_187).overflow = false
    rw [c3p187_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_187).overflow = false
    rw [c3p187_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_187).overflow = false
    rw [c3p187_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_187).overflow = false
    rw [c3p187_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_187).overflow = false
    rw [c3p187_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_187).overflow = false
    rw [c3p187_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_187).overflow = false
    rw [c3p187_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_187).overflow = false
    rw [c3p187_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_187).overflow = false
    rw [c3p187_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_187).overflow = false
    rw [c3p187_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_187).overflow = false
    rw [c3p187_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_187).overflow = false
    rw [c3p187_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_187).overflow = false
    rw [c3p187_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_187).overflow = false
    rw [c3p187_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_187).overflow = false
    rw [c3p187_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_187).overflow = false
    rw [c3p187_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_187) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_187).overflow = false
    rw [c3p187_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 188. -/
def start_3_188 : Level := canon clock3 188

checkpoints c3p188 := sched3 from start_3_188

theorem period_3_188 : Period clock3 188 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_188 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p188_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_188).overflow = false
    rw [c3p188_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_188).overflow = false
    rw [c3p188_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_188).overflow = false
    rw [c3p188_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_188).overflow = false
    rw [c3p188_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_188).overflow = false
    rw [c3p188_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_188).overflow = false
    rw [c3p188_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_188).overflow = false
    rw [c3p188_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_188).overflow = false
    rw [c3p188_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_188).overflow = false
    rw [c3p188_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_188).overflow = false
    rw [c3p188_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_188).overflow = false
    rw [c3p188_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_188).overflow = false
    rw [c3p188_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_188).overflow = false
    rw [c3p188_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_188).overflow = false
    rw [c3p188_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_188).overflow = false
    rw [c3p188_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_188).overflow = false
    rw [c3p188_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_188).overflow = false
    rw [c3p188_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_188).overflow = false
    rw [c3p188_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_188).overflow = false
    rw [c3p188_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_188).overflow = false
    rw [c3p188_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_188).overflow = false
    rw [c3p188_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_188).overflow = false
    rw [c3p188_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_188).overflow = false
    rw [c3p188_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_188).overflow = false
    rw [c3p188_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_188).overflow = false
    rw [c3p188_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_188).overflow = false
    rw [c3p188_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_188).overflow = false
    rw [c3p188_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_188).overflow = false
    rw [c3p188_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_188).overflow = false
    rw [c3p188_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_188).overflow = false
    rw [c3p188_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_188).overflow = false
    rw [c3p188_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_188).overflow = false
    rw [c3p188_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_188).overflow = false
    rw [c3p188_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_188).overflow = false
    rw [c3p188_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_188) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_188).overflow = false
    rw [c3p188_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 189. -/
def start_3_189 : Level := canon clock3 189

checkpoints c3p189 := sched3 from start_3_189

theorem period_3_189 : Period clock3 189 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_189 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p189_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_189).overflow = false
    rw [c3p189_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_189).overflow = false
    rw [c3p189_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_189).overflow = false
    rw [c3p189_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_189).overflow = false
    rw [c3p189_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_189).overflow = false
    rw [c3p189_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_189).overflow = false
    rw [c3p189_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_189).overflow = false
    rw [c3p189_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_189).overflow = false
    rw [c3p189_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_189).overflow = false
    rw [c3p189_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_189).overflow = false
    rw [c3p189_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_189).overflow = false
    rw [c3p189_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_189).overflow = false
    rw [c3p189_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_189).overflow = false
    rw [c3p189_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_189).overflow = false
    rw [c3p189_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_189).overflow = false
    rw [c3p189_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_189).overflow = false
    rw [c3p189_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_189).overflow = false
    rw [c3p189_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_189).overflow = false
    rw [c3p189_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_189).overflow = false
    rw [c3p189_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_189).overflow = false
    rw [c3p189_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_189).overflow = false
    rw [c3p189_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_189).overflow = false
    rw [c3p189_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_189).overflow = false
    rw [c3p189_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_189).overflow = false
    rw [c3p189_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_189).overflow = false
    rw [c3p189_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_189).overflow = false
    rw [c3p189_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_189).overflow = false
    rw [c3p189_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_189).overflow = false
    rw [c3p189_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_189).overflow = false
    rw [c3p189_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_189).overflow = false
    rw [c3p189_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_189).overflow = false
    rw [c3p189_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_189).overflow = false
    rw [c3p189_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_189).overflow = false
    rw [c3p189_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_189).overflow = false
    rw [c3p189_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_189) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_189).overflow = false
    rw [c3p189_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 190. -/
def start_3_190 : Level := canon clock3 190

checkpoints c3p190 := sched3 from start_3_190

theorem period_3_190 : Period clock3 190 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_190 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p190_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_190).overflow = false
    rw [c3p190_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_190).overflow = false
    rw [c3p190_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_190).overflow = false
    rw [c3p190_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_190).overflow = false
    rw [c3p190_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_190).overflow = false
    rw [c3p190_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_190).overflow = false
    rw [c3p190_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_190).overflow = false
    rw [c3p190_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_190).overflow = false
    rw [c3p190_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_190).overflow = false
    rw [c3p190_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_190).overflow = false
    rw [c3p190_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_190).overflow = false
    rw [c3p190_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_190).overflow = false
    rw [c3p190_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_190).overflow = false
    rw [c3p190_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_190).overflow = false
    rw [c3p190_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_190).overflow = false
    rw [c3p190_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_190).overflow = false
    rw [c3p190_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_190).overflow = false
    rw [c3p190_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_190).overflow = false
    rw [c3p190_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_190).overflow = false
    rw [c3p190_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_190).overflow = false
    rw [c3p190_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_190).overflow = false
    rw [c3p190_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_190).overflow = false
    rw [c3p190_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_190).overflow = false
    rw [c3p190_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_190).overflow = false
    rw [c3p190_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_190).overflow = false
    rw [c3p190_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_190).overflow = false
    rw [c3p190_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_190).overflow = false
    rw [c3p190_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_190).overflow = false
    rw [c3p190_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_190).overflow = false
    rw [c3p190_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_190).overflow = false
    rw [c3p190_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_190).overflow = false
    rw [c3p190_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_190).overflow = false
    rw [c3p190_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_190).overflow = false
    rw [c3p190_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_190).overflow = false
    rw [c3p190_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_190) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_190).overflow = false
    rw [c3p190_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 191. -/
def start_3_191 : Level := canon clock3 191

checkpoints c3p191 := sched3 from start_3_191

theorem period_3_191 : Period clock3 191 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_191 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p191_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_191).overflow = false
    rw [c3p191_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_191).overflow = false
    rw [c3p191_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_191).overflow = false
    rw [c3p191_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_191).overflow = false
    rw [c3p191_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_191).overflow = false
    rw [c3p191_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_191).overflow = false
    rw [c3p191_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_191).overflow = false
    rw [c3p191_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_191).overflow = false
    rw [c3p191_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_191).overflow = false
    rw [c3p191_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_191).overflow = false
    rw [c3p191_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_191).overflow = false
    rw [c3p191_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_191).overflow = false
    rw [c3p191_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_191).overflow = false
    rw [c3p191_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_191).overflow = false
    rw [c3p191_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_191).overflow = false
    rw [c3p191_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_191).overflow = false
    rw [c3p191_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_191).overflow = false
    rw [c3p191_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_191).overflow = false
    rw [c3p191_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_191).overflow = false
    rw [c3p191_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_191).overflow = false
    rw [c3p191_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_191).overflow = false
    rw [c3p191_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_191).overflow = false
    rw [c3p191_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_191).overflow = false
    rw [c3p191_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_191).overflow = false
    rw [c3p191_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_191).overflow = false
    rw [c3p191_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_191).overflow = false
    rw [c3p191_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_191).overflow = false
    rw [c3p191_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_191).overflow = false
    rw [c3p191_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_191).overflow = false
    rw [c3p191_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_191).overflow = false
    rw [c3p191_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_191).overflow = false
    rw [c3p191_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_191).overflow = false
    rw [c3p191_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_191).overflow = false
    rw [c3p191_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_191).overflow = false
    rw [c3p191_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_191) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_191).overflow = false
    rw [c3p191_run_35]
    circuit_decide

theorem periods_3_180 (j : ℕ) (h1 : 180 ≤ j) (h2 : j < 192) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_180, period_3_181, period_3_182, period_3_183, period_3_184, period_3_185,
    period_3_186, period_3_187, period_3_188, period_3_189, period_3_190, period_3_191]

assert_standard_axioms periods_3_180

end Redstone.Exhaustive.HopperClock
