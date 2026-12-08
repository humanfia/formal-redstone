import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `240 ≤ j < 270` (`periods_1_240`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 240. -/
def start_1_240 : Level := canon clock1 240

checkpoints c1p240 := sched1 from start_1_240

theorem period_1_240 : Period clock1 240 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_240 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p240_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_240) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_240).overflow = false
    rw [c1p240_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_240) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_240).overflow = false
    rw [c1p240_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_240) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_240).overflow = false
    rw [c1p240_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_240) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_240).overflow = false
    rw [c1p240_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_240) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_240).overflow = false
    rw [c1p240_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_240) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_240).overflow = false
    rw [c1p240_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_240) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_240).overflow = false
    rw [c1p240_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_240) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_240).overflow = false
    rw [c1p240_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_240) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_240).overflow = false
    rw [c1p240_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_240) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_240).overflow = false
    rw [c1p240_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_240) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_240).overflow = false
    rw [c1p240_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_240) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_240).overflow = false
    rw [c1p240_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_240) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_240).overflow = false
    rw [c1p240_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 241. -/
def start_1_241 : Level := canon clock1 241

checkpoints c1p241 := sched1 from start_1_241

theorem period_1_241 : Period clock1 241 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_241 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p241_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_241) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_241).overflow = false
    rw [c1p241_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_241) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_241).overflow = false
    rw [c1p241_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_241) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_241).overflow = false
    rw [c1p241_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_241) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_241).overflow = false
    rw [c1p241_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_241) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_241).overflow = false
    rw [c1p241_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_241) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_241).overflow = false
    rw [c1p241_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_241) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_241).overflow = false
    rw [c1p241_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_241) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_241).overflow = false
    rw [c1p241_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_241) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_241).overflow = false
    rw [c1p241_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_241) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_241).overflow = false
    rw [c1p241_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_241) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_241).overflow = false
    rw [c1p241_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_241) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_241).overflow = false
    rw [c1p241_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_241) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_241).overflow = false
    rw [c1p241_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 242. -/
def start_1_242 : Level := canon clock1 242

checkpoints c1p242 := sched1 from start_1_242

theorem period_1_242 : Period clock1 242 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_242 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p242_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_242) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_242).overflow = false
    rw [c1p242_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_242) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_242).overflow = false
    rw [c1p242_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_242) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_242).overflow = false
    rw [c1p242_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_242) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_242).overflow = false
    rw [c1p242_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_242) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_242).overflow = false
    rw [c1p242_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_242) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_242).overflow = false
    rw [c1p242_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_242) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_242).overflow = false
    rw [c1p242_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_242) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_242).overflow = false
    rw [c1p242_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_242) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_242).overflow = false
    rw [c1p242_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_242) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_242).overflow = false
    rw [c1p242_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_242) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_242).overflow = false
    rw [c1p242_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_242) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_242).overflow = false
    rw [c1p242_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_242) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_242).overflow = false
    rw [c1p242_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 243. -/
def start_1_243 : Level := canon clock1 243

checkpoints c1p243 := sched1 from start_1_243

theorem period_1_243 : Period clock1 243 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_243 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p243_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_243) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_243).overflow = false
    rw [c1p243_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_243) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_243).overflow = false
    rw [c1p243_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_243) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_243).overflow = false
    rw [c1p243_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_243) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_243).overflow = false
    rw [c1p243_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_243) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_243).overflow = false
    rw [c1p243_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_243) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_243).overflow = false
    rw [c1p243_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_243) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_243).overflow = false
    rw [c1p243_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_243) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_243).overflow = false
    rw [c1p243_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_243) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_243).overflow = false
    rw [c1p243_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_243) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_243).overflow = false
    rw [c1p243_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_243) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_243).overflow = false
    rw [c1p243_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_243) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_243).overflow = false
    rw [c1p243_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_243) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_243).overflow = false
    rw [c1p243_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 244. -/
def start_1_244 : Level := canon clock1 244

checkpoints c1p244 := sched1 from start_1_244

theorem period_1_244 : Period clock1 244 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_244 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p244_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_244) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_244).overflow = false
    rw [c1p244_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_244) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_244).overflow = false
    rw [c1p244_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_244) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_244).overflow = false
    rw [c1p244_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_244) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_244).overflow = false
    rw [c1p244_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_244) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_244).overflow = false
    rw [c1p244_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_244) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_244).overflow = false
    rw [c1p244_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_244) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_244).overflow = false
    rw [c1p244_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_244) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_244).overflow = false
    rw [c1p244_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_244) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_244).overflow = false
    rw [c1p244_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_244) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_244).overflow = false
    rw [c1p244_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_244) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_244).overflow = false
    rw [c1p244_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_244) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_244).overflow = false
    rw [c1p244_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_244) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_244).overflow = false
    rw [c1p244_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 245. -/
def start_1_245 : Level := canon clock1 245

checkpoints c1p245 := sched1 from start_1_245

theorem period_1_245 : Period clock1 245 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_245 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p245_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_245) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_245).overflow = false
    rw [c1p245_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_245) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_245).overflow = false
    rw [c1p245_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_245) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_245).overflow = false
    rw [c1p245_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_245) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_245).overflow = false
    rw [c1p245_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_245) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_245).overflow = false
    rw [c1p245_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_245) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_245).overflow = false
    rw [c1p245_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_245) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_245).overflow = false
    rw [c1p245_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_245) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_245).overflow = false
    rw [c1p245_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_245) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_245).overflow = false
    rw [c1p245_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_245) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_245).overflow = false
    rw [c1p245_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_245) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_245).overflow = false
    rw [c1p245_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_245) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_245).overflow = false
    rw [c1p245_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_245) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_245).overflow = false
    rw [c1p245_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 246. -/
def start_1_246 : Level := canon clock1 246

checkpoints c1p246 := sched1 from start_1_246

theorem period_1_246 : Period clock1 246 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_246 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p246_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_246) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_246).overflow = false
    rw [c1p246_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_246) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_246).overflow = false
    rw [c1p246_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_246) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_246).overflow = false
    rw [c1p246_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_246) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_246).overflow = false
    rw [c1p246_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_246) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_246).overflow = false
    rw [c1p246_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_246) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_246).overflow = false
    rw [c1p246_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_246) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_246).overflow = false
    rw [c1p246_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_246) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_246).overflow = false
    rw [c1p246_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_246) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_246).overflow = false
    rw [c1p246_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_246) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_246).overflow = false
    rw [c1p246_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_246) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_246).overflow = false
    rw [c1p246_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_246) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_246).overflow = false
    rw [c1p246_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_246) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_246).overflow = false
    rw [c1p246_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 247. -/
def start_1_247 : Level := canon clock1 247

checkpoints c1p247 := sched1 from start_1_247

theorem period_1_247 : Period clock1 247 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_247 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p247_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_247) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_247).overflow = false
    rw [c1p247_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_247) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_247).overflow = false
    rw [c1p247_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_247) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_247).overflow = false
    rw [c1p247_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_247) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_247).overflow = false
    rw [c1p247_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_247) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_247).overflow = false
    rw [c1p247_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_247) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_247).overflow = false
    rw [c1p247_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_247) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_247).overflow = false
    rw [c1p247_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_247) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_247).overflow = false
    rw [c1p247_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_247) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_247).overflow = false
    rw [c1p247_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_247) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_247).overflow = false
    rw [c1p247_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_247) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_247).overflow = false
    rw [c1p247_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_247) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_247).overflow = false
    rw [c1p247_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_247) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_247).overflow = false
    rw [c1p247_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 248. -/
def start_1_248 : Level := canon clock1 248

checkpoints c1p248 := sched1 from start_1_248

theorem period_1_248 : Period clock1 248 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_248 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p248_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_248) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_248).overflow = false
    rw [c1p248_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_248) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_248).overflow = false
    rw [c1p248_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_248) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_248).overflow = false
    rw [c1p248_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_248) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_248).overflow = false
    rw [c1p248_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_248) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_248).overflow = false
    rw [c1p248_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_248) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_248).overflow = false
    rw [c1p248_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_248) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_248).overflow = false
    rw [c1p248_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_248) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_248).overflow = false
    rw [c1p248_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_248) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_248).overflow = false
    rw [c1p248_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_248) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_248).overflow = false
    rw [c1p248_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_248) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_248).overflow = false
    rw [c1p248_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_248) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_248).overflow = false
    rw [c1p248_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_248) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_248).overflow = false
    rw [c1p248_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 249. -/
def start_1_249 : Level := canon clock1 249

checkpoints c1p249 := sched1 from start_1_249

theorem period_1_249 : Period clock1 249 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_249 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p249_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_249) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_249).overflow = false
    rw [c1p249_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_249) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_249).overflow = false
    rw [c1p249_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_249) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_249).overflow = false
    rw [c1p249_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_249) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_249).overflow = false
    rw [c1p249_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_249) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_249).overflow = false
    rw [c1p249_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_249) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_249).overflow = false
    rw [c1p249_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_249) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_249).overflow = false
    rw [c1p249_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_249) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_249).overflow = false
    rw [c1p249_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_249) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_249).overflow = false
    rw [c1p249_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_249) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_249).overflow = false
    rw [c1p249_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_249) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_249).overflow = false
    rw [c1p249_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_249) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_249).overflow = false
    rw [c1p249_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_249) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_249).overflow = false
    rw [c1p249_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 250. -/
def start_1_250 : Level := canon clock1 250

checkpoints c1p250 := sched1 from start_1_250

theorem period_1_250 : Period clock1 250 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_250 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p250_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_250) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_250).overflow = false
    rw [c1p250_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_250) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_250).overflow = false
    rw [c1p250_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_250) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_250).overflow = false
    rw [c1p250_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_250) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_250).overflow = false
    rw [c1p250_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_250) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_250).overflow = false
    rw [c1p250_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_250) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_250).overflow = false
    rw [c1p250_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_250) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_250).overflow = false
    rw [c1p250_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_250) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_250).overflow = false
    rw [c1p250_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_250) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_250).overflow = false
    rw [c1p250_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_250) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_250).overflow = false
    rw [c1p250_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_250) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_250).overflow = false
    rw [c1p250_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_250) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_250).overflow = false
    rw [c1p250_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_250) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_250).overflow = false
    rw [c1p250_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 251. -/
def start_1_251 : Level := canon clock1 251

checkpoints c1p251 := sched1 from start_1_251

theorem period_1_251 : Period clock1 251 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_251 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p251_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_251) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_251).overflow = false
    rw [c1p251_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_251) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_251).overflow = false
    rw [c1p251_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_251) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_251).overflow = false
    rw [c1p251_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_251) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_251).overflow = false
    rw [c1p251_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_251) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_251).overflow = false
    rw [c1p251_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_251) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_251).overflow = false
    rw [c1p251_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_251) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_251).overflow = false
    rw [c1p251_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_251) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_251).overflow = false
    rw [c1p251_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_251) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_251).overflow = false
    rw [c1p251_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_251) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_251).overflow = false
    rw [c1p251_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_251) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_251).overflow = false
    rw [c1p251_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_251) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_251).overflow = false
    rw [c1p251_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_251) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_251).overflow = false
    rw [c1p251_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 252. -/
def start_1_252 : Level := canon clock1 252

checkpoints c1p252 := sched1 from start_1_252

theorem period_1_252 : Period clock1 252 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_252 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p252_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_252) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_252).overflow = false
    rw [c1p252_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_252) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_252).overflow = false
    rw [c1p252_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_252) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_252).overflow = false
    rw [c1p252_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_252) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_252).overflow = false
    rw [c1p252_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_252) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_252).overflow = false
    rw [c1p252_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_252) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_252).overflow = false
    rw [c1p252_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_252) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_252).overflow = false
    rw [c1p252_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_252) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_252).overflow = false
    rw [c1p252_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_252) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_252).overflow = false
    rw [c1p252_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_252) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_252).overflow = false
    rw [c1p252_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_252) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_252).overflow = false
    rw [c1p252_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_252) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_252).overflow = false
    rw [c1p252_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_252) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_252).overflow = false
    rw [c1p252_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 253. -/
def start_1_253 : Level := canon clock1 253

checkpoints c1p253 := sched1 from start_1_253

theorem period_1_253 : Period clock1 253 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_253 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p253_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_253) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_253).overflow = false
    rw [c1p253_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_253) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_253).overflow = false
    rw [c1p253_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_253) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_253).overflow = false
    rw [c1p253_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_253) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_253).overflow = false
    rw [c1p253_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_253) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_253).overflow = false
    rw [c1p253_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_253) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_253).overflow = false
    rw [c1p253_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_253) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_253).overflow = false
    rw [c1p253_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_253) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_253).overflow = false
    rw [c1p253_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_253) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_253).overflow = false
    rw [c1p253_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_253) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_253).overflow = false
    rw [c1p253_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_253) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_253).overflow = false
    rw [c1p253_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_253) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_253).overflow = false
    rw [c1p253_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_253) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_253).overflow = false
    rw [c1p253_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 254. -/
def start_1_254 : Level := canon clock1 254

checkpoints c1p254 := sched1 from start_1_254

theorem period_1_254 : Period clock1 254 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_254 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p254_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_254) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_254).overflow = false
    rw [c1p254_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_254) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_254).overflow = false
    rw [c1p254_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_254) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_254).overflow = false
    rw [c1p254_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_254) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_254).overflow = false
    rw [c1p254_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_254) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_254).overflow = false
    rw [c1p254_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_254) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_254).overflow = false
    rw [c1p254_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_254) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_254).overflow = false
    rw [c1p254_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_254) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_254).overflow = false
    rw [c1p254_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_254) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_254).overflow = false
    rw [c1p254_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_254) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_254).overflow = false
    rw [c1p254_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_254) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_254).overflow = false
    rw [c1p254_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_254) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_254).overflow = false
    rw [c1p254_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_254) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_254).overflow = false
    rw [c1p254_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 255. -/
def start_1_255 : Level := canon clock1 255

checkpoints c1p255 := sched1 from start_1_255

theorem period_1_255 : Period clock1 255 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_255 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p255_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_255) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_255).overflow = false
    rw [c1p255_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_255) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_255).overflow = false
    rw [c1p255_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_255) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_255).overflow = false
    rw [c1p255_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_255) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_255).overflow = false
    rw [c1p255_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_255) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_255).overflow = false
    rw [c1p255_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_255) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_255).overflow = false
    rw [c1p255_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_255) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_255).overflow = false
    rw [c1p255_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_255) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_255).overflow = false
    rw [c1p255_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_255) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_255).overflow = false
    rw [c1p255_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_255) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_255).overflow = false
    rw [c1p255_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_255) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_255).overflow = false
    rw [c1p255_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_255) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_255).overflow = false
    rw [c1p255_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_255) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_255).overflow = false
    rw [c1p255_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 256. -/
def start_1_256 : Level := canon clock1 256

checkpoints c1p256 := sched1 from start_1_256

theorem period_1_256 : Period clock1 256 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_256 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p256_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_256) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_256).overflow = false
    rw [c1p256_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_256) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_256).overflow = false
    rw [c1p256_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_256) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_256).overflow = false
    rw [c1p256_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_256) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_256).overflow = false
    rw [c1p256_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_256) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_256).overflow = false
    rw [c1p256_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_256) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_256).overflow = false
    rw [c1p256_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_256) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_256).overflow = false
    rw [c1p256_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_256) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_256).overflow = false
    rw [c1p256_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_256) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_256).overflow = false
    rw [c1p256_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_256) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_256).overflow = false
    rw [c1p256_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_256) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_256).overflow = false
    rw [c1p256_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_256) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_256).overflow = false
    rw [c1p256_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_256) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_256).overflow = false
    rw [c1p256_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 257. -/
def start_1_257 : Level := canon clock1 257

checkpoints c1p257 := sched1 from start_1_257

theorem period_1_257 : Period clock1 257 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_257 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p257_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_257) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_257).overflow = false
    rw [c1p257_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_257) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_257).overflow = false
    rw [c1p257_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_257) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_257).overflow = false
    rw [c1p257_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_257) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_257).overflow = false
    rw [c1p257_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_257) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_257).overflow = false
    rw [c1p257_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_257) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_257).overflow = false
    rw [c1p257_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_257) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_257).overflow = false
    rw [c1p257_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_257) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_257).overflow = false
    rw [c1p257_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_257) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_257).overflow = false
    rw [c1p257_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_257) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_257).overflow = false
    rw [c1p257_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_257) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_257).overflow = false
    rw [c1p257_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_257) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_257).overflow = false
    rw [c1p257_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_257) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_257).overflow = false
    rw [c1p257_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 258. -/
def start_1_258 : Level := canon clock1 258

checkpoints c1p258 := sched1 from start_1_258

theorem period_1_258 : Period clock1 258 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_258 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p258_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_258) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_258).overflow = false
    rw [c1p258_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_258) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_258).overflow = false
    rw [c1p258_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_258) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_258).overflow = false
    rw [c1p258_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_258) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_258).overflow = false
    rw [c1p258_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_258) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_258).overflow = false
    rw [c1p258_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_258) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_258).overflow = false
    rw [c1p258_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_258) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_258).overflow = false
    rw [c1p258_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_258) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_258).overflow = false
    rw [c1p258_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_258) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_258).overflow = false
    rw [c1p258_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_258) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_258).overflow = false
    rw [c1p258_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_258) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_258).overflow = false
    rw [c1p258_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_258) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_258).overflow = false
    rw [c1p258_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_258) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_258).overflow = false
    rw [c1p258_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 259. -/
def start_1_259 : Level := canon clock1 259

checkpoints c1p259 := sched1 from start_1_259

theorem period_1_259 : Period clock1 259 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_259 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p259_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_259) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_259).overflow = false
    rw [c1p259_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_259) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_259).overflow = false
    rw [c1p259_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_259) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_259).overflow = false
    rw [c1p259_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_259) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_259).overflow = false
    rw [c1p259_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_259) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_259).overflow = false
    rw [c1p259_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_259) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_259).overflow = false
    rw [c1p259_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_259) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_259).overflow = false
    rw [c1p259_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_259) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_259).overflow = false
    rw [c1p259_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_259) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_259).overflow = false
    rw [c1p259_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_259) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_259).overflow = false
    rw [c1p259_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_259) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_259).overflow = false
    rw [c1p259_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_259) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_259).overflow = false
    rw [c1p259_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_259) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_259).overflow = false
    rw [c1p259_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 260. -/
def start_1_260 : Level := canon clock1 260

checkpoints c1p260 := sched1 from start_1_260

theorem period_1_260 : Period clock1 260 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_260 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p260_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_260) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_260).overflow = false
    rw [c1p260_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_260) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_260).overflow = false
    rw [c1p260_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_260) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_260).overflow = false
    rw [c1p260_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_260) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_260).overflow = false
    rw [c1p260_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_260) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_260).overflow = false
    rw [c1p260_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_260) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_260).overflow = false
    rw [c1p260_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_260) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_260).overflow = false
    rw [c1p260_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_260) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_260).overflow = false
    rw [c1p260_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_260) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_260).overflow = false
    rw [c1p260_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_260) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_260).overflow = false
    rw [c1p260_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_260) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_260).overflow = false
    rw [c1p260_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_260) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_260).overflow = false
    rw [c1p260_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_260) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_260).overflow = false
    rw [c1p260_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 261. -/
def start_1_261 : Level := canon clock1 261

checkpoints c1p261 := sched1 from start_1_261

theorem period_1_261 : Period clock1 261 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_261 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p261_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_261) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_261).overflow = false
    rw [c1p261_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_261) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_261).overflow = false
    rw [c1p261_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_261) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_261).overflow = false
    rw [c1p261_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_261) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_261).overflow = false
    rw [c1p261_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_261) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_261).overflow = false
    rw [c1p261_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_261) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_261).overflow = false
    rw [c1p261_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_261) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_261).overflow = false
    rw [c1p261_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_261) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_261).overflow = false
    rw [c1p261_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_261) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_261).overflow = false
    rw [c1p261_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_261) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_261).overflow = false
    rw [c1p261_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_261) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_261).overflow = false
    rw [c1p261_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_261) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_261).overflow = false
    rw [c1p261_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_261) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_261).overflow = false
    rw [c1p261_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 262. -/
def start_1_262 : Level := canon clock1 262

checkpoints c1p262 := sched1 from start_1_262

theorem period_1_262 : Period clock1 262 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_262 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p262_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_262) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_262).overflow = false
    rw [c1p262_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_262) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_262).overflow = false
    rw [c1p262_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_262) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_262).overflow = false
    rw [c1p262_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_262) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_262).overflow = false
    rw [c1p262_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_262) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_262).overflow = false
    rw [c1p262_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_262) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_262).overflow = false
    rw [c1p262_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_262) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_262).overflow = false
    rw [c1p262_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_262) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_262).overflow = false
    rw [c1p262_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_262) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_262).overflow = false
    rw [c1p262_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_262) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_262).overflow = false
    rw [c1p262_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_262) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_262).overflow = false
    rw [c1p262_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_262) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_262).overflow = false
    rw [c1p262_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_262) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_262).overflow = false
    rw [c1p262_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 263. -/
def start_1_263 : Level := canon clock1 263

checkpoints c1p263 := sched1 from start_1_263

theorem period_1_263 : Period clock1 263 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_263 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p263_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_263) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_263).overflow = false
    rw [c1p263_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_263) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_263).overflow = false
    rw [c1p263_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_263) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_263).overflow = false
    rw [c1p263_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_263) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_263).overflow = false
    rw [c1p263_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_263) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_263).overflow = false
    rw [c1p263_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_263) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_263).overflow = false
    rw [c1p263_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_263) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_263).overflow = false
    rw [c1p263_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_263) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_263).overflow = false
    rw [c1p263_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_263) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_263).overflow = false
    rw [c1p263_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_263) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_263).overflow = false
    rw [c1p263_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_263) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_263).overflow = false
    rw [c1p263_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_263) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_263).overflow = false
    rw [c1p263_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_263) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_263).overflow = false
    rw [c1p263_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 264. -/
def start_1_264 : Level := canon clock1 264

checkpoints c1p264 := sched1 from start_1_264

theorem period_1_264 : Period clock1 264 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_264 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p264_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_264) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_264).overflow = false
    rw [c1p264_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_264) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_264).overflow = false
    rw [c1p264_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_264) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_264).overflow = false
    rw [c1p264_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_264) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_264).overflow = false
    rw [c1p264_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_264) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_264).overflow = false
    rw [c1p264_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_264) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_264).overflow = false
    rw [c1p264_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_264) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_264).overflow = false
    rw [c1p264_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_264) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_264).overflow = false
    rw [c1p264_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_264) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_264).overflow = false
    rw [c1p264_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_264) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_264).overflow = false
    rw [c1p264_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_264) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_264).overflow = false
    rw [c1p264_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_264) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_264).overflow = false
    rw [c1p264_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_264) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_264).overflow = false
    rw [c1p264_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 265. -/
def start_1_265 : Level := canon clock1 265

checkpoints c1p265 := sched1 from start_1_265

theorem period_1_265 : Period clock1 265 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_265 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p265_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_265) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_265).overflow = false
    rw [c1p265_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_265) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_265).overflow = false
    rw [c1p265_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_265) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_265).overflow = false
    rw [c1p265_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_265) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_265).overflow = false
    rw [c1p265_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_265) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_265).overflow = false
    rw [c1p265_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_265) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_265).overflow = false
    rw [c1p265_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_265) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_265).overflow = false
    rw [c1p265_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_265) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_265).overflow = false
    rw [c1p265_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_265) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_265).overflow = false
    rw [c1p265_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_265) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_265).overflow = false
    rw [c1p265_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_265) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_265).overflow = false
    rw [c1p265_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_265) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_265).overflow = false
    rw [c1p265_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_265) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_265).overflow = false
    rw [c1p265_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 266. -/
def start_1_266 : Level := canon clock1 266

checkpoints c1p266 := sched1 from start_1_266

theorem period_1_266 : Period clock1 266 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_266 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p266_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_266) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_266).overflow = false
    rw [c1p266_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_266) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_266).overflow = false
    rw [c1p266_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_266) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_266).overflow = false
    rw [c1p266_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_266) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_266).overflow = false
    rw [c1p266_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_266) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_266).overflow = false
    rw [c1p266_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_266) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_266).overflow = false
    rw [c1p266_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_266) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_266).overflow = false
    rw [c1p266_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_266) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_266).overflow = false
    rw [c1p266_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_266) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_266).overflow = false
    rw [c1p266_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_266) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_266).overflow = false
    rw [c1p266_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_266) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_266).overflow = false
    rw [c1p266_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_266) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_266).overflow = false
    rw [c1p266_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_266) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_266).overflow = false
    rw [c1p266_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 267. -/
def start_1_267 : Level := canon clock1 267

checkpoints c1p267 := sched1 from start_1_267

theorem period_1_267 : Period clock1 267 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_267 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p267_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_267) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_267).overflow = false
    rw [c1p267_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_267) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_267).overflow = false
    rw [c1p267_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_267) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_267).overflow = false
    rw [c1p267_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_267) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_267).overflow = false
    rw [c1p267_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_267) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_267).overflow = false
    rw [c1p267_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_267) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_267).overflow = false
    rw [c1p267_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_267) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_267).overflow = false
    rw [c1p267_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_267) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_267).overflow = false
    rw [c1p267_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_267) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_267).overflow = false
    rw [c1p267_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_267) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_267).overflow = false
    rw [c1p267_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_267) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_267).overflow = false
    rw [c1p267_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_267) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_267).overflow = false
    rw [c1p267_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_267) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_267).overflow = false
    rw [c1p267_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 268. -/
def start_1_268 : Level := canon clock1 268

checkpoints c1p268 := sched1 from start_1_268

theorem period_1_268 : Period clock1 268 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_268 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p268_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_268) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_268).overflow = false
    rw [c1p268_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_268) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_268).overflow = false
    rw [c1p268_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_268) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_268).overflow = false
    rw [c1p268_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_268) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_268).overflow = false
    rw [c1p268_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_268) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_268).overflow = false
    rw [c1p268_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_268) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_268).overflow = false
    rw [c1p268_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_268) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_268).overflow = false
    rw [c1p268_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_268) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_268).overflow = false
    rw [c1p268_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_268) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_268).overflow = false
    rw [c1p268_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_268) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_268).overflow = false
    rw [c1p268_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_268) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_268).overflow = false
    rw [c1p268_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_268) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_268).overflow = false
    rw [c1p268_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_268) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_268).overflow = false
    rw [c1p268_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 269. -/
def start_1_269 : Level := canon clock1 269

checkpoints c1p269 := sched1 from start_1_269

theorem period_1_269 : Period clock1 269 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_269 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p269_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_269) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_269).overflow = false
    rw [c1p269_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_269) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_269).overflow = false
    rw [c1p269_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_269) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_269).overflow = false
    rw [c1p269_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_269) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_269).overflow = false
    rw [c1p269_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_269) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_269).overflow = false
    rw [c1p269_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_269) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_269).overflow = false
    rw [c1p269_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_269) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_269).overflow = false
    rw [c1p269_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_269) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_269).overflow = false
    rw [c1p269_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_269) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_269).overflow = false
    rw [c1p269_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_269) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_269).overflow = false
    rw [c1p269_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_269) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_269).overflow = false
    rw [c1p269_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_269) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_269).overflow = false
    rw [c1p269_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_269) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_269).overflow = false
    rw [c1p269_run_13]
    circuit_decide

theorem periods_1_240 (j : ℕ) (h1 : 240 ≤ j) (h2 : j < 270) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_240, period_1_241, period_1_242, period_1_243, period_1_244, period_1_245,
    period_1_246, period_1_247, period_1_248, period_1_249, period_1_250, period_1_251,
    period_1_252, period_1_253, period_1_254, period_1_255, period_1_256, period_1_257,
    period_1_258, period_1_259, period_1_260, period_1_261, period_1_262, period_1_263,
    period_1_264, period_1_265, period_1_266, period_1_267, period_1_268, period_1_269]

assert_standard_axioms periods_1_240

end Redstone.Exhaustive.HopperClock
