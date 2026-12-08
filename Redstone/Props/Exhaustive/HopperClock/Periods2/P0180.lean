import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `180 ≤ j < 200` (`periods_2_180`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 180. -/
def start_2_180 : Level := canon clock2 180

checkpoints c2p180 := sched2 from start_2_180

theorem period_2_180 : Period clock2 180 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_180 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p180_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_180) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_180).overflow = false
    rw [c2p180_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_180) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_180).overflow = false
    rw [c2p180_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_180) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_180).overflow = false
    rw [c2p180_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_180) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_180).overflow = false
    rw [c2p180_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_180) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_180).overflow = false
    rw [c2p180_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_180) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_180).overflow = false
    rw [c2p180_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_180) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_180).overflow = false
    rw [c2p180_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_180) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_180).overflow = false
    rw [c2p180_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_180) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_180).overflow = false
    rw [c2p180_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_180) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_180).overflow = false
    rw [c2p180_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_180) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_180).overflow = false
    rw [c2p180_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_180) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_180).overflow = false
    rw [c2p180_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_180) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_180).overflow = false
    rw [c2p180_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_180) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_180).overflow = false
    rw [c2p180_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_180) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_180).overflow = false
    rw [c2p180_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_180) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_180).overflow = false
    rw [c2p180_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_180) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_180).overflow = false
    rw [c2p180_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_180) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_180).overflow = false
    rw [c2p180_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_180) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_180).overflow = false
    rw [c2p180_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 181. -/
def start_2_181 : Level := canon clock2 181

checkpoints c2p181 := sched2 from start_2_181

theorem period_2_181 : Period clock2 181 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_181 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p181_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_181) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_181).overflow = false
    rw [c2p181_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_181) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_181).overflow = false
    rw [c2p181_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_181) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_181).overflow = false
    rw [c2p181_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_181) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_181).overflow = false
    rw [c2p181_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_181) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_181).overflow = false
    rw [c2p181_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_181) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_181).overflow = false
    rw [c2p181_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_181) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_181).overflow = false
    rw [c2p181_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_181) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_181).overflow = false
    rw [c2p181_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_181) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_181).overflow = false
    rw [c2p181_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_181) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_181).overflow = false
    rw [c2p181_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_181) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_181).overflow = false
    rw [c2p181_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_181) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_181).overflow = false
    rw [c2p181_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_181) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_181).overflow = false
    rw [c2p181_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_181) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_181).overflow = false
    rw [c2p181_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_181) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_181).overflow = false
    rw [c2p181_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_181) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_181).overflow = false
    rw [c2p181_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_181) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_181).overflow = false
    rw [c2p181_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_181) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_181).overflow = false
    rw [c2p181_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_181) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_181).overflow = false
    rw [c2p181_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 182. -/
def start_2_182 : Level := canon clock2 182

checkpoints c2p182 := sched2 from start_2_182

theorem period_2_182 : Period clock2 182 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_182 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p182_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_182) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_182).overflow = false
    rw [c2p182_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_182) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_182).overflow = false
    rw [c2p182_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_182) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_182).overflow = false
    rw [c2p182_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_182) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_182).overflow = false
    rw [c2p182_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_182) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_182).overflow = false
    rw [c2p182_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_182) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_182).overflow = false
    rw [c2p182_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_182) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_182).overflow = false
    rw [c2p182_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_182) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_182).overflow = false
    rw [c2p182_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_182) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_182).overflow = false
    rw [c2p182_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_182) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_182).overflow = false
    rw [c2p182_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_182) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_182).overflow = false
    rw [c2p182_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_182) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_182).overflow = false
    rw [c2p182_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_182) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_182).overflow = false
    rw [c2p182_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_182) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_182).overflow = false
    rw [c2p182_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_182) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_182).overflow = false
    rw [c2p182_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_182) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_182).overflow = false
    rw [c2p182_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_182) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_182).overflow = false
    rw [c2p182_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_182) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_182).overflow = false
    rw [c2p182_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_182) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_182).overflow = false
    rw [c2p182_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 183. -/
def start_2_183 : Level := canon clock2 183

checkpoints c2p183 := sched2 from start_2_183

theorem period_2_183 : Period clock2 183 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_183 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p183_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_183) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_183).overflow = false
    rw [c2p183_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_183) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_183).overflow = false
    rw [c2p183_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_183) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_183).overflow = false
    rw [c2p183_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_183) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_183).overflow = false
    rw [c2p183_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_183) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_183).overflow = false
    rw [c2p183_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_183) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_183).overflow = false
    rw [c2p183_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_183) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_183).overflow = false
    rw [c2p183_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_183) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_183).overflow = false
    rw [c2p183_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_183) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_183).overflow = false
    rw [c2p183_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_183) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_183).overflow = false
    rw [c2p183_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_183) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_183).overflow = false
    rw [c2p183_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_183) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_183).overflow = false
    rw [c2p183_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_183) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_183).overflow = false
    rw [c2p183_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_183) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_183).overflow = false
    rw [c2p183_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_183) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_183).overflow = false
    rw [c2p183_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_183) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_183).overflow = false
    rw [c2p183_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_183) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_183).overflow = false
    rw [c2p183_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_183) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_183).overflow = false
    rw [c2p183_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_183) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_183).overflow = false
    rw [c2p183_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 184. -/
def start_2_184 : Level := canon clock2 184

checkpoints c2p184 := sched2 from start_2_184

theorem period_2_184 : Period clock2 184 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_184 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p184_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_184) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_184).overflow = false
    rw [c2p184_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_184) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_184).overflow = false
    rw [c2p184_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_184) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_184).overflow = false
    rw [c2p184_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_184) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_184).overflow = false
    rw [c2p184_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_184) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_184).overflow = false
    rw [c2p184_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_184) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_184).overflow = false
    rw [c2p184_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_184) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_184).overflow = false
    rw [c2p184_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_184) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_184).overflow = false
    rw [c2p184_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_184) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_184).overflow = false
    rw [c2p184_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_184) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_184).overflow = false
    rw [c2p184_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_184) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_184).overflow = false
    rw [c2p184_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_184) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_184).overflow = false
    rw [c2p184_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_184) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_184).overflow = false
    rw [c2p184_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_184) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_184).overflow = false
    rw [c2p184_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_184) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_184).overflow = false
    rw [c2p184_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_184) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_184).overflow = false
    rw [c2p184_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_184) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_184).overflow = false
    rw [c2p184_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_184) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_184).overflow = false
    rw [c2p184_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_184) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_184).overflow = false
    rw [c2p184_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 185. -/
def start_2_185 : Level := canon clock2 185

checkpoints c2p185 := sched2 from start_2_185

theorem period_2_185 : Period clock2 185 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_185 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p185_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_185) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_185).overflow = false
    rw [c2p185_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_185) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_185).overflow = false
    rw [c2p185_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_185) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_185).overflow = false
    rw [c2p185_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_185) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_185).overflow = false
    rw [c2p185_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_185) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_185).overflow = false
    rw [c2p185_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_185) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_185).overflow = false
    rw [c2p185_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_185) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_185).overflow = false
    rw [c2p185_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_185) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_185).overflow = false
    rw [c2p185_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_185) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_185).overflow = false
    rw [c2p185_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_185) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_185).overflow = false
    rw [c2p185_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_185) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_185).overflow = false
    rw [c2p185_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_185) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_185).overflow = false
    rw [c2p185_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_185) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_185).overflow = false
    rw [c2p185_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_185) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_185).overflow = false
    rw [c2p185_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_185) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_185).overflow = false
    rw [c2p185_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_185) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_185).overflow = false
    rw [c2p185_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_185) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_185).overflow = false
    rw [c2p185_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_185) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_185).overflow = false
    rw [c2p185_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_185) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_185).overflow = false
    rw [c2p185_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 186. -/
def start_2_186 : Level := canon clock2 186

checkpoints c2p186 := sched2 from start_2_186

theorem period_2_186 : Period clock2 186 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_186 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p186_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_186) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_186).overflow = false
    rw [c2p186_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_186) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_186).overflow = false
    rw [c2p186_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_186) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_186).overflow = false
    rw [c2p186_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_186) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_186).overflow = false
    rw [c2p186_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_186) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_186).overflow = false
    rw [c2p186_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_186) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_186).overflow = false
    rw [c2p186_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_186) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_186).overflow = false
    rw [c2p186_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_186) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_186).overflow = false
    rw [c2p186_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_186) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_186).overflow = false
    rw [c2p186_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_186) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_186).overflow = false
    rw [c2p186_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_186) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_186).overflow = false
    rw [c2p186_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_186) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_186).overflow = false
    rw [c2p186_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_186) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_186).overflow = false
    rw [c2p186_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_186) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_186).overflow = false
    rw [c2p186_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_186) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_186).overflow = false
    rw [c2p186_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_186) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_186).overflow = false
    rw [c2p186_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_186) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_186).overflow = false
    rw [c2p186_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_186) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_186).overflow = false
    rw [c2p186_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_186) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_186).overflow = false
    rw [c2p186_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 187. -/
def start_2_187 : Level := canon clock2 187

checkpoints c2p187 := sched2 from start_2_187

theorem period_2_187 : Period clock2 187 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_187 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p187_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_187) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_187).overflow = false
    rw [c2p187_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_187) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_187).overflow = false
    rw [c2p187_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_187) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_187).overflow = false
    rw [c2p187_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_187) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_187).overflow = false
    rw [c2p187_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_187) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_187).overflow = false
    rw [c2p187_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_187) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_187).overflow = false
    rw [c2p187_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_187) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_187).overflow = false
    rw [c2p187_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_187) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_187).overflow = false
    rw [c2p187_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_187) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_187).overflow = false
    rw [c2p187_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_187) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_187).overflow = false
    rw [c2p187_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_187) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_187).overflow = false
    rw [c2p187_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_187) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_187).overflow = false
    rw [c2p187_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_187) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_187).overflow = false
    rw [c2p187_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_187) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_187).overflow = false
    rw [c2p187_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_187) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_187).overflow = false
    rw [c2p187_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_187) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_187).overflow = false
    rw [c2p187_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_187) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_187).overflow = false
    rw [c2p187_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_187) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_187).overflow = false
    rw [c2p187_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_187) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_187).overflow = false
    rw [c2p187_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 188. -/
def start_2_188 : Level := canon clock2 188

checkpoints c2p188 := sched2 from start_2_188

theorem period_2_188 : Period clock2 188 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_188 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p188_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_188) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_188).overflow = false
    rw [c2p188_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_188) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_188).overflow = false
    rw [c2p188_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_188) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_188).overflow = false
    rw [c2p188_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_188) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_188).overflow = false
    rw [c2p188_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_188) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_188).overflow = false
    rw [c2p188_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_188) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_188).overflow = false
    rw [c2p188_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_188) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_188).overflow = false
    rw [c2p188_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_188) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_188).overflow = false
    rw [c2p188_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_188) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_188).overflow = false
    rw [c2p188_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_188) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_188).overflow = false
    rw [c2p188_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_188) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_188).overflow = false
    rw [c2p188_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_188) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_188).overflow = false
    rw [c2p188_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_188) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_188).overflow = false
    rw [c2p188_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_188) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_188).overflow = false
    rw [c2p188_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_188) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_188).overflow = false
    rw [c2p188_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_188) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_188).overflow = false
    rw [c2p188_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_188) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_188).overflow = false
    rw [c2p188_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_188) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_188).overflow = false
    rw [c2p188_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_188) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_188).overflow = false
    rw [c2p188_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 189. -/
def start_2_189 : Level := canon clock2 189

checkpoints c2p189 := sched2 from start_2_189

theorem period_2_189 : Period clock2 189 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_189 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p189_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_189) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_189).overflow = false
    rw [c2p189_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_189) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_189).overflow = false
    rw [c2p189_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_189) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_189).overflow = false
    rw [c2p189_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_189) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_189).overflow = false
    rw [c2p189_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_189) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_189).overflow = false
    rw [c2p189_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_189) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_189).overflow = false
    rw [c2p189_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_189) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_189).overflow = false
    rw [c2p189_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_189) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_189).overflow = false
    rw [c2p189_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_189) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_189).overflow = false
    rw [c2p189_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_189) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_189).overflow = false
    rw [c2p189_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_189) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_189).overflow = false
    rw [c2p189_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_189) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_189).overflow = false
    rw [c2p189_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_189) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_189).overflow = false
    rw [c2p189_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_189) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_189).overflow = false
    rw [c2p189_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_189) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_189).overflow = false
    rw [c2p189_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_189) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_189).overflow = false
    rw [c2p189_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_189) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_189).overflow = false
    rw [c2p189_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_189) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_189).overflow = false
    rw [c2p189_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_189) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_189).overflow = false
    rw [c2p189_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 190. -/
def start_2_190 : Level := canon clock2 190

checkpoints c2p190 := sched2 from start_2_190

theorem period_2_190 : Period clock2 190 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_190 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p190_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_190) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_190).overflow = false
    rw [c2p190_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_190) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_190).overflow = false
    rw [c2p190_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_190) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_190).overflow = false
    rw [c2p190_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_190) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_190).overflow = false
    rw [c2p190_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_190) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_190).overflow = false
    rw [c2p190_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_190) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_190).overflow = false
    rw [c2p190_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_190) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_190).overflow = false
    rw [c2p190_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_190) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_190).overflow = false
    rw [c2p190_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_190) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_190).overflow = false
    rw [c2p190_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_190) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_190).overflow = false
    rw [c2p190_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_190) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_190).overflow = false
    rw [c2p190_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_190) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_190).overflow = false
    rw [c2p190_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_190) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_190).overflow = false
    rw [c2p190_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_190) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_190).overflow = false
    rw [c2p190_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_190) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_190).overflow = false
    rw [c2p190_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_190) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_190).overflow = false
    rw [c2p190_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_190) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_190).overflow = false
    rw [c2p190_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_190) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_190).overflow = false
    rw [c2p190_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_190) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_190).overflow = false
    rw [c2p190_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 191. -/
def start_2_191 : Level := canon clock2 191

checkpoints c2p191 := sched2 from start_2_191

theorem period_2_191 : Period clock2 191 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_191 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p191_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_191) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_191).overflow = false
    rw [c2p191_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_191) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_191).overflow = false
    rw [c2p191_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_191) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_191).overflow = false
    rw [c2p191_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_191) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_191).overflow = false
    rw [c2p191_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_191) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_191).overflow = false
    rw [c2p191_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_191) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_191).overflow = false
    rw [c2p191_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_191) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_191).overflow = false
    rw [c2p191_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_191) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_191).overflow = false
    rw [c2p191_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_191) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_191).overflow = false
    rw [c2p191_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_191) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_191).overflow = false
    rw [c2p191_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_191) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_191).overflow = false
    rw [c2p191_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_191) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_191).overflow = false
    rw [c2p191_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_191) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_191).overflow = false
    rw [c2p191_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_191) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_191).overflow = false
    rw [c2p191_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_191) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_191).overflow = false
    rw [c2p191_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_191) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_191).overflow = false
    rw [c2p191_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_191) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_191).overflow = false
    rw [c2p191_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_191) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_191).overflow = false
    rw [c2p191_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_191) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_191).overflow = false
    rw [c2p191_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 192. -/
def start_2_192 : Level := canon clock2 192

checkpoints c2p192 := sched2 from start_2_192

theorem period_2_192 : Period clock2 192 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_192 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p192_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_192) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_192).overflow = false
    rw [c2p192_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_192) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_192).overflow = false
    rw [c2p192_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_192) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_192).overflow = false
    rw [c2p192_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_192) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_192).overflow = false
    rw [c2p192_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_192) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_192).overflow = false
    rw [c2p192_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_192) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_192).overflow = false
    rw [c2p192_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_192) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_192).overflow = false
    rw [c2p192_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_192) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_192).overflow = false
    rw [c2p192_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_192) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_192).overflow = false
    rw [c2p192_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_192) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_192).overflow = false
    rw [c2p192_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_192) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_192).overflow = false
    rw [c2p192_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_192) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_192).overflow = false
    rw [c2p192_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_192) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_192).overflow = false
    rw [c2p192_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_192) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_192).overflow = false
    rw [c2p192_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_192) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_192).overflow = false
    rw [c2p192_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_192) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_192).overflow = false
    rw [c2p192_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_192) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_192).overflow = false
    rw [c2p192_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_192) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_192).overflow = false
    rw [c2p192_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_192) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_192).overflow = false
    rw [c2p192_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 193. -/
def start_2_193 : Level := canon clock2 193

checkpoints c2p193 := sched2 from start_2_193

theorem period_2_193 : Period clock2 193 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_193 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p193_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_193) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_193).overflow = false
    rw [c2p193_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_193) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_193).overflow = false
    rw [c2p193_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_193) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_193).overflow = false
    rw [c2p193_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_193) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_193).overflow = false
    rw [c2p193_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_193) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_193).overflow = false
    rw [c2p193_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_193) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_193).overflow = false
    rw [c2p193_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_193) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_193).overflow = false
    rw [c2p193_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_193) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_193).overflow = false
    rw [c2p193_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_193) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_193).overflow = false
    rw [c2p193_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_193) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_193).overflow = false
    rw [c2p193_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_193) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_193).overflow = false
    rw [c2p193_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_193) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_193).overflow = false
    rw [c2p193_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_193) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_193).overflow = false
    rw [c2p193_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_193) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_193).overflow = false
    rw [c2p193_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_193) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_193).overflow = false
    rw [c2p193_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_193) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_193).overflow = false
    rw [c2p193_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_193) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_193).overflow = false
    rw [c2p193_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_193) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_193).overflow = false
    rw [c2p193_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_193) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_193).overflow = false
    rw [c2p193_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 194. -/
def start_2_194 : Level := canon clock2 194

checkpoints c2p194 := sched2 from start_2_194

theorem period_2_194 : Period clock2 194 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_194 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p194_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_194) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_194).overflow = false
    rw [c2p194_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_194) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_194).overflow = false
    rw [c2p194_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_194) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_194).overflow = false
    rw [c2p194_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_194) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_194).overflow = false
    rw [c2p194_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_194) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_194).overflow = false
    rw [c2p194_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_194) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_194).overflow = false
    rw [c2p194_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_194) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_194).overflow = false
    rw [c2p194_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_194) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_194).overflow = false
    rw [c2p194_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_194) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_194).overflow = false
    rw [c2p194_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_194) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_194).overflow = false
    rw [c2p194_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_194) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_194).overflow = false
    rw [c2p194_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_194) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_194).overflow = false
    rw [c2p194_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_194) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_194).overflow = false
    rw [c2p194_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_194) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_194).overflow = false
    rw [c2p194_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_194) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_194).overflow = false
    rw [c2p194_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_194) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_194).overflow = false
    rw [c2p194_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_194) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_194).overflow = false
    rw [c2p194_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_194) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_194).overflow = false
    rw [c2p194_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_194) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_194).overflow = false
    rw [c2p194_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 195. -/
def start_2_195 : Level := canon clock2 195

checkpoints c2p195 := sched2 from start_2_195

theorem period_2_195 : Period clock2 195 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_195 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p195_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_195) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_195).overflow = false
    rw [c2p195_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_195) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_195).overflow = false
    rw [c2p195_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_195) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_195).overflow = false
    rw [c2p195_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_195) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_195).overflow = false
    rw [c2p195_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_195) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_195).overflow = false
    rw [c2p195_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_195) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_195).overflow = false
    rw [c2p195_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_195) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_195).overflow = false
    rw [c2p195_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_195) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_195).overflow = false
    rw [c2p195_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_195) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_195).overflow = false
    rw [c2p195_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_195) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_195).overflow = false
    rw [c2p195_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_195) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_195).overflow = false
    rw [c2p195_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_195) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_195).overflow = false
    rw [c2p195_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_195) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_195).overflow = false
    rw [c2p195_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_195) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_195).overflow = false
    rw [c2p195_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_195) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_195).overflow = false
    rw [c2p195_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_195) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_195).overflow = false
    rw [c2p195_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_195) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_195).overflow = false
    rw [c2p195_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_195) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_195).overflow = false
    rw [c2p195_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_195) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_195).overflow = false
    rw [c2p195_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 196. -/
def start_2_196 : Level := canon clock2 196

checkpoints c2p196 := sched2 from start_2_196

theorem period_2_196 : Period clock2 196 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_196 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p196_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_196) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_196).overflow = false
    rw [c2p196_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_196) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_196).overflow = false
    rw [c2p196_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_196) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_196).overflow = false
    rw [c2p196_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_196) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_196).overflow = false
    rw [c2p196_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_196) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_196).overflow = false
    rw [c2p196_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_196) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_196).overflow = false
    rw [c2p196_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_196) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_196).overflow = false
    rw [c2p196_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_196) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_196).overflow = false
    rw [c2p196_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_196) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_196).overflow = false
    rw [c2p196_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_196) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_196).overflow = false
    rw [c2p196_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_196) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_196).overflow = false
    rw [c2p196_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_196) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_196).overflow = false
    rw [c2p196_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_196) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_196).overflow = false
    rw [c2p196_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_196) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_196).overflow = false
    rw [c2p196_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_196) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_196).overflow = false
    rw [c2p196_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_196) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_196).overflow = false
    rw [c2p196_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_196) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_196).overflow = false
    rw [c2p196_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_196) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_196).overflow = false
    rw [c2p196_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_196) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_196).overflow = false
    rw [c2p196_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 197. -/
def start_2_197 : Level := canon clock2 197

checkpoints c2p197 := sched2 from start_2_197

theorem period_2_197 : Period clock2 197 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_197 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p197_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_197) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_197).overflow = false
    rw [c2p197_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_197) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_197).overflow = false
    rw [c2p197_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_197) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_197).overflow = false
    rw [c2p197_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_197) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_197).overflow = false
    rw [c2p197_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_197) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_197).overflow = false
    rw [c2p197_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_197) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_197).overflow = false
    rw [c2p197_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_197) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_197).overflow = false
    rw [c2p197_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_197) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_197).overflow = false
    rw [c2p197_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_197) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_197).overflow = false
    rw [c2p197_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_197) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_197).overflow = false
    rw [c2p197_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_197) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_197).overflow = false
    rw [c2p197_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_197) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_197).overflow = false
    rw [c2p197_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_197) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_197).overflow = false
    rw [c2p197_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_197) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_197).overflow = false
    rw [c2p197_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_197) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_197).overflow = false
    rw [c2p197_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_197) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_197).overflow = false
    rw [c2p197_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_197) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_197).overflow = false
    rw [c2p197_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_197) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_197).overflow = false
    rw [c2p197_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_197) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_197).overflow = false
    rw [c2p197_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 198. -/
def start_2_198 : Level := canon clock2 198

checkpoints c2p198 := sched2 from start_2_198

theorem period_2_198 : Period clock2 198 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_198 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p198_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_198) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_198).overflow = false
    rw [c2p198_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_198) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_198).overflow = false
    rw [c2p198_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_198) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_198).overflow = false
    rw [c2p198_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_198) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_198).overflow = false
    rw [c2p198_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_198) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_198).overflow = false
    rw [c2p198_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_198) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_198).overflow = false
    rw [c2p198_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_198) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_198).overflow = false
    rw [c2p198_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_198) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_198).overflow = false
    rw [c2p198_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_198) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_198).overflow = false
    rw [c2p198_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_198) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_198).overflow = false
    rw [c2p198_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_198) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_198).overflow = false
    rw [c2p198_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_198) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_198).overflow = false
    rw [c2p198_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_198) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_198).overflow = false
    rw [c2p198_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_198) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_198).overflow = false
    rw [c2p198_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_198) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_198).overflow = false
    rw [c2p198_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_198) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_198).overflow = false
    rw [c2p198_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_198) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_198).overflow = false
    rw [c2p198_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_198) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_198).overflow = false
    rw [c2p198_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_198) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_198).overflow = false
    rw [c2p198_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 199. -/
def start_2_199 : Level := canon clock2 199

checkpoints c2p199 := sched2 from start_2_199

theorem period_2_199 : Period clock2 199 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_199 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p199_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_199) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_199).overflow = false
    rw [c2p199_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_199) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_199).overflow = false
    rw [c2p199_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_199) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_199).overflow = false
    rw [c2p199_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_199) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_199).overflow = false
    rw [c2p199_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_199) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_199).overflow = false
    rw [c2p199_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_199) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_199).overflow = false
    rw [c2p199_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_199) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_199).overflow = false
    rw [c2p199_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_199) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_199).overflow = false
    rw [c2p199_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_199) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_199).overflow = false
    rw [c2p199_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_199) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_199).overflow = false
    rw [c2p199_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_199) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_199).overflow = false
    rw [c2p199_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_199) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_199).overflow = false
    rw [c2p199_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_199) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_199).overflow = false
    rw [c2p199_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_199) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_199).overflow = false
    rw [c2p199_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_199) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_199).overflow = false
    rw [c2p199_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_199) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_199).overflow = false
    rw [c2p199_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_199) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_199).overflow = false
    rw [c2p199_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_199) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_199).overflow = false
    rw [c2p199_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_199) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_199).overflow = false
    rw [c2p199_run_19]
    circuit_decide

theorem periods_2_180 (j : ℕ) (h1 : 180 ≤ j) (h2 : j < 200) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_180, period_2_181, period_2_182, period_2_183, period_2_184, period_2_185,
    period_2_186, period_2_187, period_2_188, period_2_189, period_2_190, period_2_191,
    period_2_192, period_2_193, period_2_194, period_2_195, period_2_196, period_2_197,
    period_2_198, period_2_199]

assert_standard_axioms periods_2_180

end Redstone.Exhaustive.HopperClock
