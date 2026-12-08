import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `180 ≤ j < 210` (`periods_1_180`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 180. -/
def start_1_180 : Level := canon clock1 180

checkpoints c1p180 := sched1 from start_1_180

theorem period_1_180 : Period clock1 180 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_180 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p180_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_180) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_180).overflow = false
    rw [c1p180_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_180) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_180).overflow = false
    rw [c1p180_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_180) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_180).overflow = false
    rw [c1p180_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_180) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_180).overflow = false
    rw [c1p180_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_180) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_180).overflow = false
    rw [c1p180_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_180) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_180).overflow = false
    rw [c1p180_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_180) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_180).overflow = false
    rw [c1p180_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_180) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_180).overflow = false
    rw [c1p180_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_180) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_180).overflow = false
    rw [c1p180_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_180) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_180).overflow = false
    rw [c1p180_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_180) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_180).overflow = false
    rw [c1p180_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_180) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_180).overflow = false
    rw [c1p180_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_180) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_180).overflow = false
    rw [c1p180_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 181. -/
def start_1_181 : Level := canon clock1 181

checkpoints c1p181 := sched1 from start_1_181

theorem period_1_181 : Period clock1 181 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_181 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p181_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_181) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_181).overflow = false
    rw [c1p181_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_181) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_181).overflow = false
    rw [c1p181_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_181) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_181).overflow = false
    rw [c1p181_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_181) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_181).overflow = false
    rw [c1p181_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_181) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_181).overflow = false
    rw [c1p181_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_181) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_181).overflow = false
    rw [c1p181_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_181) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_181).overflow = false
    rw [c1p181_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_181) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_181).overflow = false
    rw [c1p181_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_181) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_181).overflow = false
    rw [c1p181_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_181) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_181).overflow = false
    rw [c1p181_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_181) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_181).overflow = false
    rw [c1p181_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_181) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_181).overflow = false
    rw [c1p181_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_181) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_181).overflow = false
    rw [c1p181_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 182. -/
def start_1_182 : Level := canon clock1 182

checkpoints c1p182 := sched1 from start_1_182

theorem period_1_182 : Period clock1 182 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_182 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p182_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_182) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_182).overflow = false
    rw [c1p182_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_182) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_182).overflow = false
    rw [c1p182_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_182) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_182).overflow = false
    rw [c1p182_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_182) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_182).overflow = false
    rw [c1p182_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_182) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_182).overflow = false
    rw [c1p182_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_182) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_182).overflow = false
    rw [c1p182_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_182) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_182).overflow = false
    rw [c1p182_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_182) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_182).overflow = false
    rw [c1p182_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_182) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_182).overflow = false
    rw [c1p182_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_182) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_182).overflow = false
    rw [c1p182_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_182) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_182).overflow = false
    rw [c1p182_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_182) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_182).overflow = false
    rw [c1p182_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_182) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_182).overflow = false
    rw [c1p182_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 183. -/
def start_1_183 : Level := canon clock1 183

checkpoints c1p183 := sched1 from start_1_183

theorem period_1_183 : Period clock1 183 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_183 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p183_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_183) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_183).overflow = false
    rw [c1p183_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_183) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_183).overflow = false
    rw [c1p183_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_183) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_183).overflow = false
    rw [c1p183_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_183) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_183).overflow = false
    rw [c1p183_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_183) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_183).overflow = false
    rw [c1p183_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_183) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_183).overflow = false
    rw [c1p183_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_183) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_183).overflow = false
    rw [c1p183_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_183) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_183).overflow = false
    rw [c1p183_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_183) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_183).overflow = false
    rw [c1p183_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_183) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_183).overflow = false
    rw [c1p183_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_183) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_183).overflow = false
    rw [c1p183_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_183) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_183).overflow = false
    rw [c1p183_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_183) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_183).overflow = false
    rw [c1p183_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 184. -/
def start_1_184 : Level := canon clock1 184

checkpoints c1p184 := sched1 from start_1_184

theorem period_1_184 : Period clock1 184 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_184 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p184_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_184) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_184).overflow = false
    rw [c1p184_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_184) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_184).overflow = false
    rw [c1p184_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_184) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_184).overflow = false
    rw [c1p184_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_184) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_184).overflow = false
    rw [c1p184_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_184) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_184).overflow = false
    rw [c1p184_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_184) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_184).overflow = false
    rw [c1p184_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_184) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_184).overflow = false
    rw [c1p184_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_184) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_184).overflow = false
    rw [c1p184_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_184) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_184).overflow = false
    rw [c1p184_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_184) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_184).overflow = false
    rw [c1p184_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_184) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_184).overflow = false
    rw [c1p184_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_184) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_184).overflow = false
    rw [c1p184_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_184) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_184).overflow = false
    rw [c1p184_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 185. -/
def start_1_185 : Level := canon clock1 185

checkpoints c1p185 := sched1 from start_1_185

theorem period_1_185 : Period clock1 185 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_185 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p185_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_185) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_185).overflow = false
    rw [c1p185_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_185) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_185).overflow = false
    rw [c1p185_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_185) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_185).overflow = false
    rw [c1p185_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_185) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_185).overflow = false
    rw [c1p185_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_185) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_185).overflow = false
    rw [c1p185_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_185) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_185).overflow = false
    rw [c1p185_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_185) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_185).overflow = false
    rw [c1p185_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_185) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_185).overflow = false
    rw [c1p185_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_185) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_185).overflow = false
    rw [c1p185_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_185) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_185).overflow = false
    rw [c1p185_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_185) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_185).overflow = false
    rw [c1p185_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_185) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_185).overflow = false
    rw [c1p185_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_185) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_185).overflow = false
    rw [c1p185_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 186. -/
def start_1_186 : Level := canon clock1 186

checkpoints c1p186 := sched1 from start_1_186

theorem period_1_186 : Period clock1 186 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_186 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p186_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_186) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_186).overflow = false
    rw [c1p186_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_186) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_186).overflow = false
    rw [c1p186_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_186) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_186).overflow = false
    rw [c1p186_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_186) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_186).overflow = false
    rw [c1p186_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_186) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_186).overflow = false
    rw [c1p186_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_186) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_186).overflow = false
    rw [c1p186_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_186) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_186).overflow = false
    rw [c1p186_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_186) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_186).overflow = false
    rw [c1p186_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_186) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_186).overflow = false
    rw [c1p186_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_186) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_186).overflow = false
    rw [c1p186_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_186) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_186).overflow = false
    rw [c1p186_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_186) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_186).overflow = false
    rw [c1p186_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_186) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_186).overflow = false
    rw [c1p186_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 187. -/
def start_1_187 : Level := canon clock1 187

checkpoints c1p187 := sched1 from start_1_187

theorem period_1_187 : Period clock1 187 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_187 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p187_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_187) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_187).overflow = false
    rw [c1p187_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_187) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_187).overflow = false
    rw [c1p187_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_187) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_187).overflow = false
    rw [c1p187_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_187) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_187).overflow = false
    rw [c1p187_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_187) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_187).overflow = false
    rw [c1p187_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_187) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_187).overflow = false
    rw [c1p187_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_187) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_187).overflow = false
    rw [c1p187_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_187) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_187).overflow = false
    rw [c1p187_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_187) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_187).overflow = false
    rw [c1p187_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_187) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_187).overflow = false
    rw [c1p187_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_187) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_187).overflow = false
    rw [c1p187_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_187) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_187).overflow = false
    rw [c1p187_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_187) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_187).overflow = false
    rw [c1p187_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 188. -/
def start_1_188 : Level := canon clock1 188

checkpoints c1p188 := sched1 from start_1_188

theorem period_1_188 : Period clock1 188 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_188 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p188_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_188) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_188).overflow = false
    rw [c1p188_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_188) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_188).overflow = false
    rw [c1p188_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_188) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_188).overflow = false
    rw [c1p188_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_188) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_188).overflow = false
    rw [c1p188_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_188) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_188).overflow = false
    rw [c1p188_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_188) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_188).overflow = false
    rw [c1p188_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_188) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_188).overflow = false
    rw [c1p188_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_188) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_188).overflow = false
    rw [c1p188_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_188) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_188).overflow = false
    rw [c1p188_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_188) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_188).overflow = false
    rw [c1p188_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_188) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_188).overflow = false
    rw [c1p188_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_188) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_188).overflow = false
    rw [c1p188_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_188) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_188).overflow = false
    rw [c1p188_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 189. -/
def start_1_189 : Level := canon clock1 189

checkpoints c1p189 := sched1 from start_1_189

theorem period_1_189 : Period clock1 189 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_189 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p189_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_189) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_189).overflow = false
    rw [c1p189_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_189) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_189).overflow = false
    rw [c1p189_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_189) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_189).overflow = false
    rw [c1p189_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_189) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_189).overflow = false
    rw [c1p189_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_189) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_189).overflow = false
    rw [c1p189_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_189) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_189).overflow = false
    rw [c1p189_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_189) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_189).overflow = false
    rw [c1p189_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_189) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_189).overflow = false
    rw [c1p189_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_189) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_189).overflow = false
    rw [c1p189_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_189) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_189).overflow = false
    rw [c1p189_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_189) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_189).overflow = false
    rw [c1p189_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_189) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_189).overflow = false
    rw [c1p189_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_189) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_189).overflow = false
    rw [c1p189_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 190. -/
def start_1_190 : Level := canon clock1 190

checkpoints c1p190 := sched1 from start_1_190

theorem period_1_190 : Period clock1 190 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_190 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p190_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_190) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_190).overflow = false
    rw [c1p190_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_190) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_190).overflow = false
    rw [c1p190_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_190) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_190).overflow = false
    rw [c1p190_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_190) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_190).overflow = false
    rw [c1p190_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_190) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_190).overflow = false
    rw [c1p190_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_190) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_190).overflow = false
    rw [c1p190_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_190) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_190).overflow = false
    rw [c1p190_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_190) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_190).overflow = false
    rw [c1p190_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_190) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_190).overflow = false
    rw [c1p190_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_190) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_190).overflow = false
    rw [c1p190_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_190) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_190).overflow = false
    rw [c1p190_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_190) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_190).overflow = false
    rw [c1p190_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_190) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_190).overflow = false
    rw [c1p190_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 191. -/
def start_1_191 : Level := canon clock1 191

checkpoints c1p191 := sched1 from start_1_191

theorem period_1_191 : Period clock1 191 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_191 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p191_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_191) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_191).overflow = false
    rw [c1p191_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_191) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_191).overflow = false
    rw [c1p191_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_191) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_191).overflow = false
    rw [c1p191_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_191) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_191).overflow = false
    rw [c1p191_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_191) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_191).overflow = false
    rw [c1p191_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_191) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_191).overflow = false
    rw [c1p191_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_191) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_191).overflow = false
    rw [c1p191_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_191) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_191).overflow = false
    rw [c1p191_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_191) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_191).overflow = false
    rw [c1p191_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_191) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_191).overflow = false
    rw [c1p191_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_191) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_191).overflow = false
    rw [c1p191_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_191) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_191).overflow = false
    rw [c1p191_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_191) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_191).overflow = false
    rw [c1p191_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 192. -/
def start_1_192 : Level := canon clock1 192

checkpoints c1p192 := sched1 from start_1_192

theorem period_1_192 : Period clock1 192 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_192 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p192_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_192) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_192).overflow = false
    rw [c1p192_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_192) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_192).overflow = false
    rw [c1p192_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_192) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_192).overflow = false
    rw [c1p192_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_192) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_192).overflow = false
    rw [c1p192_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_192) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_192).overflow = false
    rw [c1p192_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_192) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_192).overflow = false
    rw [c1p192_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_192) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_192).overflow = false
    rw [c1p192_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_192) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_192).overflow = false
    rw [c1p192_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_192) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_192).overflow = false
    rw [c1p192_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_192) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_192).overflow = false
    rw [c1p192_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_192) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_192).overflow = false
    rw [c1p192_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_192) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_192).overflow = false
    rw [c1p192_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_192) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_192).overflow = false
    rw [c1p192_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 193. -/
def start_1_193 : Level := canon clock1 193

checkpoints c1p193 := sched1 from start_1_193

theorem period_1_193 : Period clock1 193 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_193 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p193_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_193) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_193).overflow = false
    rw [c1p193_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_193) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_193).overflow = false
    rw [c1p193_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_193) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_193).overflow = false
    rw [c1p193_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_193) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_193).overflow = false
    rw [c1p193_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_193) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_193).overflow = false
    rw [c1p193_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_193) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_193).overflow = false
    rw [c1p193_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_193) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_193).overflow = false
    rw [c1p193_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_193) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_193).overflow = false
    rw [c1p193_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_193) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_193).overflow = false
    rw [c1p193_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_193) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_193).overflow = false
    rw [c1p193_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_193) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_193).overflow = false
    rw [c1p193_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_193) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_193).overflow = false
    rw [c1p193_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_193) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_193).overflow = false
    rw [c1p193_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 194. -/
def start_1_194 : Level := canon clock1 194

checkpoints c1p194 := sched1 from start_1_194

theorem period_1_194 : Period clock1 194 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_194 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p194_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_194) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_194).overflow = false
    rw [c1p194_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_194) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_194).overflow = false
    rw [c1p194_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_194) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_194).overflow = false
    rw [c1p194_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_194) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_194).overflow = false
    rw [c1p194_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_194) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_194).overflow = false
    rw [c1p194_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_194) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_194).overflow = false
    rw [c1p194_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_194) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_194).overflow = false
    rw [c1p194_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_194) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_194).overflow = false
    rw [c1p194_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_194) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_194).overflow = false
    rw [c1p194_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_194) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_194).overflow = false
    rw [c1p194_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_194) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_194).overflow = false
    rw [c1p194_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_194) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_194).overflow = false
    rw [c1p194_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_194) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_194).overflow = false
    rw [c1p194_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 195. -/
def start_1_195 : Level := canon clock1 195

checkpoints c1p195 := sched1 from start_1_195

theorem period_1_195 : Period clock1 195 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_195 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p195_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_195) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_195).overflow = false
    rw [c1p195_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_195) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_195).overflow = false
    rw [c1p195_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_195) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_195).overflow = false
    rw [c1p195_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_195) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_195).overflow = false
    rw [c1p195_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_195) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_195).overflow = false
    rw [c1p195_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_195) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_195).overflow = false
    rw [c1p195_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_195) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_195).overflow = false
    rw [c1p195_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_195) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_195).overflow = false
    rw [c1p195_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_195) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_195).overflow = false
    rw [c1p195_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_195) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_195).overflow = false
    rw [c1p195_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_195) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_195).overflow = false
    rw [c1p195_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_195) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_195).overflow = false
    rw [c1p195_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_195) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_195).overflow = false
    rw [c1p195_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 196. -/
def start_1_196 : Level := canon clock1 196

checkpoints c1p196 := sched1 from start_1_196

theorem period_1_196 : Period clock1 196 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_196 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p196_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_196) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_196).overflow = false
    rw [c1p196_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_196) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_196).overflow = false
    rw [c1p196_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_196) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_196).overflow = false
    rw [c1p196_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_196) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_196).overflow = false
    rw [c1p196_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_196) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_196).overflow = false
    rw [c1p196_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_196) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_196).overflow = false
    rw [c1p196_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_196) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_196).overflow = false
    rw [c1p196_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_196) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_196).overflow = false
    rw [c1p196_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_196) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_196).overflow = false
    rw [c1p196_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_196) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_196).overflow = false
    rw [c1p196_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_196) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_196).overflow = false
    rw [c1p196_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_196) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_196).overflow = false
    rw [c1p196_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_196) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_196).overflow = false
    rw [c1p196_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 197. -/
def start_1_197 : Level := canon clock1 197

checkpoints c1p197 := sched1 from start_1_197

theorem period_1_197 : Period clock1 197 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_197 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p197_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_197) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_197).overflow = false
    rw [c1p197_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_197) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_197).overflow = false
    rw [c1p197_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_197) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_197).overflow = false
    rw [c1p197_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_197) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_197).overflow = false
    rw [c1p197_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_197) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_197).overflow = false
    rw [c1p197_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_197) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_197).overflow = false
    rw [c1p197_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_197) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_197).overflow = false
    rw [c1p197_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_197) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_197).overflow = false
    rw [c1p197_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_197) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_197).overflow = false
    rw [c1p197_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_197) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_197).overflow = false
    rw [c1p197_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_197) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_197).overflow = false
    rw [c1p197_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_197) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_197).overflow = false
    rw [c1p197_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_197) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_197).overflow = false
    rw [c1p197_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 198. -/
def start_1_198 : Level := canon clock1 198

checkpoints c1p198 := sched1 from start_1_198

theorem period_1_198 : Period clock1 198 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_198 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p198_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_198) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_198).overflow = false
    rw [c1p198_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_198) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_198).overflow = false
    rw [c1p198_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_198) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_198).overflow = false
    rw [c1p198_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_198) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_198).overflow = false
    rw [c1p198_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_198) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_198).overflow = false
    rw [c1p198_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_198) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_198).overflow = false
    rw [c1p198_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_198) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_198).overflow = false
    rw [c1p198_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_198) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_198).overflow = false
    rw [c1p198_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_198) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_198).overflow = false
    rw [c1p198_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_198) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_198).overflow = false
    rw [c1p198_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_198) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_198).overflow = false
    rw [c1p198_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_198) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_198).overflow = false
    rw [c1p198_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_198) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_198).overflow = false
    rw [c1p198_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 199. -/
def start_1_199 : Level := canon clock1 199

checkpoints c1p199 := sched1 from start_1_199

theorem period_1_199 : Period clock1 199 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_199 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p199_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_199) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_199).overflow = false
    rw [c1p199_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_199) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_199).overflow = false
    rw [c1p199_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_199) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_199).overflow = false
    rw [c1p199_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_199) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_199).overflow = false
    rw [c1p199_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_199) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_199).overflow = false
    rw [c1p199_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_199) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_199).overflow = false
    rw [c1p199_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_199) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_199).overflow = false
    rw [c1p199_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_199) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_199).overflow = false
    rw [c1p199_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_199) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_199).overflow = false
    rw [c1p199_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_199) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_199).overflow = false
    rw [c1p199_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_199) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_199).overflow = false
    rw [c1p199_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_199) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_199).overflow = false
    rw [c1p199_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_199) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_199).overflow = false
    rw [c1p199_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 200. -/
def start_1_200 : Level := canon clock1 200

checkpoints c1p200 := sched1 from start_1_200

theorem period_1_200 : Period clock1 200 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_200 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p200_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_200) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_200).overflow = false
    rw [c1p200_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_200) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_200).overflow = false
    rw [c1p200_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_200) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_200).overflow = false
    rw [c1p200_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_200) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_200).overflow = false
    rw [c1p200_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_200) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_200).overflow = false
    rw [c1p200_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_200) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_200).overflow = false
    rw [c1p200_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_200) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_200).overflow = false
    rw [c1p200_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_200) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_200).overflow = false
    rw [c1p200_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_200) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_200).overflow = false
    rw [c1p200_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_200) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_200).overflow = false
    rw [c1p200_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_200) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_200).overflow = false
    rw [c1p200_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_200) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_200).overflow = false
    rw [c1p200_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_200) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_200).overflow = false
    rw [c1p200_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 201. -/
def start_1_201 : Level := canon clock1 201

checkpoints c1p201 := sched1 from start_1_201

theorem period_1_201 : Period clock1 201 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_201 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p201_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_201) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_201).overflow = false
    rw [c1p201_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_201) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_201).overflow = false
    rw [c1p201_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_201) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_201).overflow = false
    rw [c1p201_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_201) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_201).overflow = false
    rw [c1p201_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_201) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_201).overflow = false
    rw [c1p201_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_201) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_201).overflow = false
    rw [c1p201_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_201) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_201).overflow = false
    rw [c1p201_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_201) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_201).overflow = false
    rw [c1p201_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_201) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_201).overflow = false
    rw [c1p201_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_201) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_201).overflow = false
    rw [c1p201_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_201) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_201).overflow = false
    rw [c1p201_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_201) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_201).overflow = false
    rw [c1p201_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_201) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_201).overflow = false
    rw [c1p201_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 202. -/
def start_1_202 : Level := canon clock1 202

checkpoints c1p202 := sched1 from start_1_202

theorem period_1_202 : Period clock1 202 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_202 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p202_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_202) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_202).overflow = false
    rw [c1p202_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_202) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_202).overflow = false
    rw [c1p202_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_202) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_202).overflow = false
    rw [c1p202_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_202) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_202).overflow = false
    rw [c1p202_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_202) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_202).overflow = false
    rw [c1p202_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_202) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_202).overflow = false
    rw [c1p202_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_202) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_202).overflow = false
    rw [c1p202_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_202) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_202).overflow = false
    rw [c1p202_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_202) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_202).overflow = false
    rw [c1p202_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_202) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_202).overflow = false
    rw [c1p202_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_202) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_202).overflow = false
    rw [c1p202_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_202) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_202).overflow = false
    rw [c1p202_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_202) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_202).overflow = false
    rw [c1p202_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 203. -/
def start_1_203 : Level := canon clock1 203

checkpoints c1p203 := sched1 from start_1_203

theorem period_1_203 : Period clock1 203 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_203 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p203_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_203) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_203).overflow = false
    rw [c1p203_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_203) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_203).overflow = false
    rw [c1p203_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_203) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_203).overflow = false
    rw [c1p203_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_203) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_203).overflow = false
    rw [c1p203_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_203) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_203).overflow = false
    rw [c1p203_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_203) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_203).overflow = false
    rw [c1p203_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_203) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_203).overflow = false
    rw [c1p203_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_203) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_203).overflow = false
    rw [c1p203_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_203) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_203).overflow = false
    rw [c1p203_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_203) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_203).overflow = false
    rw [c1p203_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_203) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_203).overflow = false
    rw [c1p203_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_203) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_203).overflow = false
    rw [c1p203_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_203) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_203).overflow = false
    rw [c1p203_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 204. -/
def start_1_204 : Level := canon clock1 204

checkpoints c1p204 := sched1 from start_1_204

theorem period_1_204 : Period clock1 204 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_204 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p204_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_204) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_204).overflow = false
    rw [c1p204_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_204) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_204).overflow = false
    rw [c1p204_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_204) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_204).overflow = false
    rw [c1p204_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_204) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_204).overflow = false
    rw [c1p204_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_204) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_204).overflow = false
    rw [c1p204_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_204) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_204).overflow = false
    rw [c1p204_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_204) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_204).overflow = false
    rw [c1p204_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_204) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_204).overflow = false
    rw [c1p204_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_204) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_204).overflow = false
    rw [c1p204_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_204) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_204).overflow = false
    rw [c1p204_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_204) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_204).overflow = false
    rw [c1p204_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_204) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_204).overflow = false
    rw [c1p204_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_204) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_204).overflow = false
    rw [c1p204_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 205. -/
def start_1_205 : Level := canon clock1 205

checkpoints c1p205 := sched1 from start_1_205

theorem period_1_205 : Period clock1 205 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_205 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p205_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_205) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_205).overflow = false
    rw [c1p205_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_205) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_205).overflow = false
    rw [c1p205_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_205) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_205).overflow = false
    rw [c1p205_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_205) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_205).overflow = false
    rw [c1p205_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_205) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_205).overflow = false
    rw [c1p205_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_205) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_205).overflow = false
    rw [c1p205_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_205) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_205).overflow = false
    rw [c1p205_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_205) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_205).overflow = false
    rw [c1p205_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_205) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_205).overflow = false
    rw [c1p205_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_205) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_205).overflow = false
    rw [c1p205_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_205) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_205).overflow = false
    rw [c1p205_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_205) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_205).overflow = false
    rw [c1p205_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_205) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_205).overflow = false
    rw [c1p205_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 206. -/
def start_1_206 : Level := canon clock1 206

checkpoints c1p206 := sched1 from start_1_206

theorem period_1_206 : Period clock1 206 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_206 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p206_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_206) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_206).overflow = false
    rw [c1p206_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_206) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_206).overflow = false
    rw [c1p206_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_206) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_206).overflow = false
    rw [c1p206_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_206) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_206).overflow = false
    rw [c1p206_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_206) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_206).overflow = false
    rw [c1p206_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_206) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_206).overflow = false
    rw [c1p206_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_206) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_206).overflow = false
    rw [c1p206_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_206) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_206).overflow = false
    rw [c1p206_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_206) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_206).overflow = false
    rw [c1p206_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_206) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_206).overflow = false
    rw [c1p206_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_206) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_206).overflow = false
    rw [c1p206_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_206) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_206).overflow = false
    rw [c1p206_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_206) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_206).overflow = false
    rw [c1p206_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 207. -/
def start_1_207 : Level := canon clock1 207

checkpoints c1p207 := sched1 from start_1_207

theorem period_1_207 : Period clock1 207 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_207 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p207_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_207) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_207).overflow = false
    rw [c1p207_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_207) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_207).overflow = false
    rw [c1p207_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_207) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_207).overflow = false
    rw [c1p207_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_207) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_207).overflow = false
    rw [c1p207_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_207) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_207).overflow = false
    rw [c1p207_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_207) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_207).overflow = false
    rw [c1p207_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_207) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_207).overflow = false
    rw [c1p207_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_207) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_207).overflow = false
    rw [c1p207_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_207) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_207).overflow = false
    rw [c1p207_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_207) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_207).overflow = false
    rw [c1p207_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_207) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_207).overflow = false
    rw [c1p207_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_207) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_207).overflow = false
    rw [c1p207_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_207) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_207).overflow = false
    rw [c1p207_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 208. -/
def start_1_208 : Level := canon clock1 208

checkpoints c1p208 := sched1 from start_1_208

theorem period_1_208 : Period clock1 208 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_208 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p208_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_208) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_208).overflow = false
    rw [c1p208_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_208) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_208).overflow = false
    rw [c1p208_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_208) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_208).overflow = false
    rw [c1p208_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_208) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_208).overflow = false
    rw [c1p208_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_208) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_208).overflow = false
    rw [c1p208_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_208) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_208).overflow = false
    rw [c1p208_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_208) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_208).overflow = false
    rw [c1p208_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_208) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_208).overflow = false
    rw [c1p208_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_208) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_208).overflow = false
    rw [c1p208_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_208) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_208).overflow = false
    rw [c1p208_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_208) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_208).overflow = false
    rw [c1p208_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_208) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_208).overflow = false
    rw [c1p208_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_208) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_208).overflow = false
    rw [c1p208_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 209. -/
def start_1_209 : Level := canon clock1 209

checkpoints c1p209 := sched1 from start_1_209

theorem period_1_209 : Period clock1 209 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_209 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p209_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_209) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_209).overflow = false
    rw [c1p209_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_209) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_209).overflow = false
    rw [c1p209_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_209) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_209).overflow = false
    rw [c1p209_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_209) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_209).overflow = false
    rw [c1p209_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_209) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_209).overflow = false
    rw [c1p209_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_209) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_209).overflow = false
    rw [c1p209_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_209) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_209).overflow = false
    rw [c1p209_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_209) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_209).overflow = false
    rw [c1p209_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_209) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_209).overflow = false
    rw [c1p209_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_209) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_209).overflow = false
    rw [c1p209_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_209) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_209).overflow = false
    rw [c1p209_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_209) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_209).overflow = false
    rw [c1p209_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_209) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_209).overflow = false
    rw [c1p209_run_13]
    circuit_decide

theorem periods_1_180 (j : ℕ) (h1 : 180 ≤ j) (h2 : j < 210) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_180, period_1_181, period_1_182, period_1_183, period_1_184, period_1_185,
    period_1_186, period_1_187, period_1_188, period_1_189, period_1_190, period_1_191,
    period_1_192, period_1_193, period_1_194, period_1_195, period_1_196, period_1_197,
    period_1_198, period_1_199, period_1_200, period_1_201, period_1_202, period_1_203,
    period_1_204, period_1_205, period_1_206, period_1_207, period_1_208, period_1_209]

assert_standard_axioms periods_1_180

end Redstone.Exhaustive.HopperClock
