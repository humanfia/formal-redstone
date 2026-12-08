import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `240 ≤ j < 260` (`periods_2_240`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 240. -/
def start_2_240 : Level := canon clock2 240

checkpoints c2p240 := sched2 from start_2_240

theorem period_2_240 : Period clock2 240 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_240 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p240_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_240) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_240).overflow = false
    rw [c2p240_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_240) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_240).overflow = false
    rw [c2p240_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_240) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_240).overflow = false
    rw [c2p240_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_240) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_240).overflow = false
    rw [c2p240_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_240) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_240).overflow = false
    rw [c2p240_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_240) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_240).overflow = false
    rw [c2p240_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_240) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_240).overflow = false
    rw [c2p240_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_240) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_240).overflow = false
    rw [c2p240_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_240) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_240).overflow = false
    rw [c2p240_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_240) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_240).overflow = false
    rw [c2p240_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_240) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_240).overflow = false
    rw [c2p240_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_240) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_240).overflow = false
    rw [c2p240_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_240) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_240).overflow = false
    rw [c2p240_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_240) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_240).overflow = false
    rw [c2p240_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_240) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_240).overflow = false
    rw [c2p240_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_240) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_240).overflow = false
    rw [c2p240_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_240) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_240).overflow = false
    rw [c2p240_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_240) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_240).overflow = false
    rw [c2p240_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_240) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_240).overflow = false
    rw [c2p240_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 241. -/
def start_2_241 : Level := canon clock2 241

checkpoints c2p241 := sched2 from start_2_241

theorem period_2_241 : Period clock2 241 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_241 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p241_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_241) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_241).overflow = false
    rw [c2p241_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_241) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_241).overflow = false
    rw [c2p241_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_241) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_241).overflow = false
    rw [c2p241_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_241) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_241).overflow = false
    rw [c2p241_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_241) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_241).overflow = false
    rw [c2p241_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_241) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_241).overflow = false
    rw [c2p241_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_241) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_241).overflow = false
    rw [c2p241_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_241) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_241).overflow = false
    rw [c2p241_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_241) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_241).overflow = false
    rw [c2p241_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_241) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_241).overflow = false
    rw [c2p241_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_241) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_241).overflow = false
    rw [c2p241_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_241) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_241).overflow = false
    rw [c2p241_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_241) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_241).overflow = false
    rw [c2p241_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_241) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_241).overflow = false
    rw [c2p241_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_241) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_241).overflow = false
    rw [c2p241_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_241) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_241).overflow = false
    rw [c2p241_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_241) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_241).overflow = false
    rw [c2p241_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_241) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_241).overflow = false
    rw [c2p241_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_241) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_241).overflow = false
    rw [c2p241_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 242. -/
def start_2_242 : Level := canon clock2 242

checkpoints c2p242 := sched2 from start_2_242

theorem period_2_242 : Period clock2 242 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_242 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p242_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_242) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_242).overflow = false
    rw [c2p242_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_242) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_242).overflow = false
    rw [c2p242_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_242) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_242).overflow = false
    rw [c2p242_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_242) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_242).overflow = false
    rw [c2p242_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_242) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_242).overflow = false
    rw [c2p242_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_242) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_242).overflow = false
    rw [c2p242_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_242) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_242).overflow = false
    rw [c2p242_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_242) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_242).overflow = false
    rw [c2p242_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_242) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_242).overflow = false
    rw [c2p242_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_242) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_242).overflow = false
    rw [c2p242_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_242) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_242).overflow = false
    rw [c2p242_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_242) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_242).overflow = false
    rw [c2p242_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_242) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_242).overflow = false
    rw [c2p242_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_242) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_242).overflow = false
    rw [c2p242_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_242) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_242).overflow = false
    rw [c2p242_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_242) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_242).overflow = false
    rw [c2p242_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_242) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_242).overflow = false
    rw [c2p242_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_242) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_242).overflow = false
    rw [c2p242_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_242) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_242).overflow = false
    rw [c2p242_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 243. -/
def start_2_243 : Level := canon clock2 243

checkpoints c2p243 := sched2 from start_2_243

theorem period_2_243 : Period clock2 243 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_243 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p243_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_243) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_243).overflow = false
    rw [c2p243_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_243) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_243).overflow = false
    rw [c2p243_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_243) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_243).overflow = false
    rw [c2p243_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_243) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_243).overflow = false
    rw [c2p243_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_243) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_243).overflow = false
    rw [c2p243_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_243) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_243).overflow = false
    rw [c2p243_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_243) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_243).overflow = false
    rw [c2p243_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_243) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_243).overflow = false
    rw [c2p243_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_243) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_243).overflow = false
    rw [c2p243_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_243) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_243).overflow = false
    rw [c2p243_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_243) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_243).overflow = false
    rw [c2p243_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_243) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_243).overflow = false
    rw [c2p243_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_243) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_243).overflow = false
    rw [c2p243_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_243) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_243).overflow = false
    rw [c2p243_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_243) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_243).overflow = false
    rw [c2p243_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_243) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_243).overflow = false
    rw [c2p243_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_243) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_243).overflow = false
    rw [c2p243_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_243) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_243).overflow = false
    rw [c2p243_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_243) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_243).overflow = false
    rw [c2p243_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 244. -/
def start_2_244 : Level := canon clock2 244

checkpoints c2p244 := sched2 from start_2_244

theorem period_2_244 : Period clock2 244 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_244 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p244_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_244) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_244).overflow = false
    rw [c2p244_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_244) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_244).overflow = false
    rw [c2p244_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_244) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_244).overflow = false
    rw [c2p244_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_244) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_244).overflow = false
    rw [c2p244_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_244) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_244).overflow = false
    rw [c2p244_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_244) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_244).overflow = false
    rw [c2p244_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_244) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_244).overflow = false
    rw [c2p244_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_244) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_244).overflow = false
    rw [c2p244_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_244) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_244).overflow = false
    rw [c2p244_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_244) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_244).overflow = false
    rw [c2p244_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_244) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_244).overflow = false
    rw [c2p244_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_244) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_244).overflow = false
    rw [c2p244_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_244) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_244).overflow = false
    rw [c2p244_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_244) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_244).overflow = false
    rw [c2p244_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_244) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_244).overflow = false
    rw [c2p244_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_244) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_244).overflow = false
    rw [c2p244_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_244) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_244).overflow = false
    rw [c2p244_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_244) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_244).overflow = false
    rw [c2p244_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_244) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_244).overflow = false
    rw [c2p244_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 245. -/
def start_2_245 : Level := canon clock2 245

checkpoints c2p245 := sched2 from start_2_245

theorem period_2_245 : Period clock2 245 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_245 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p245_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_245) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_245).overflow = false
    rw [c2p245_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_245) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_245).overflow = false
    rw [c2p245_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_245) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_245).overflow = false
    rw [c2p245_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_245) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_245).overflow = false
    rw [c2p245_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_245) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_245).overflow = false
    rw [c2p245_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_245) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_245).overflow = false
    rw [c2p245_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_245) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_245).overflow = false
    rw [c2p245_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_245) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_245).overflow = false
    rw [c2p245_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_245) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_245).overflow = false
    rw [c2p245_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_245) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_245).overflow = false
    rw [c2p245_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_245) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_245).overflow = false
    rw [c2p245_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_245) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_245).overflow = false
    rw [c2p245_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_245) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_245).overflow = false
    rw [c2p245_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_245) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_245).overflow = false
    rw [c2p245_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_245) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_245).overflow = false
    rw [c2p245_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_245) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_245).overflow = false
    rw [c2p245_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_245) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_245).overflow = false
    rw [c2p245_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_245) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_245).overflow = false
    rw [c2p245_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_245) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_245).overflow = false
    rw [c2p245_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 246. -/
def start_2_246 : Level := canon clock2 246

checkpoints c2p246 := sched2 from start_2_246

theorem period_2_246 : Period clock2 246 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_246 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p246_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_246) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_246).overflow = false
    rw [c2p246_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_246) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_246).overflow = false
    rw [c2p246_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_246) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_246).overflow = false
    rw [c2p246_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_246) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_246).overflow = false
    rw [c2p246_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_246) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_246).overflow = false
    rw [c2p246_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_246) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_246).overflow = false
    rw [c2p246_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_246) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_246).overflow = false
    rw [c2p246_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_246) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_246).overflow = false
    rw [c2p246_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_246) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_246).overflow = false
    rw [c2p246_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_246) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_246).overflow = false
    rw [c2p246_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_246) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_246).overflow = false
    rw [c2p246_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_246) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_246).overflow = false
    rw [c2p246_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_246) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_246).overflow = false
    rw [c2p246_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_246) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_246).overflow = false
    rw [c2p246_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_246) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_246).overflow = false
    rw [c2p246_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_246) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_246).overflow = false
    rw [c2p246_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_246) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_246).overflow = false
    rw [c2p246_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_246) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_246).overflow = false
    rw [c2p246_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_246) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_246).overflow = false
    rw [c2p246_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 247. -/
def start_2_247 : Level := canon clock2 247

checkpoints c2p247 := sched2 from start_2_247

theorem period_2_247 : Period clock2 247 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_247 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p247_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_247) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_247).overflow = false
    rw [c2p247_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_247) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_247).overflow = false
    rw [c2p247_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_247) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_247).overflow = false
    rw [c2p247_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_247) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_247).overflow = false
    rw [c2p247_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_247) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_247).overflow = false
    rw [c2p247_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_247) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_247).overflow = false
    rw [c2p247_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_247) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_247).overflow = false
    rw [c2p247_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_247) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_247).overflow = false
    rw [c2p247_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_247) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_247).overflow = false
    rw [c2p247_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_247) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_247).overflow = false
    rw [c2p247_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_247) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_247).overflow = false
    rw [c2p247_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_247) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_247).overflow = false
    rw [c2p247_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_247) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_247).overflow = false
    rw [c2p247_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_247) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_247).overflow = false
    rw [c2p247_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_247) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_247).overflow = false
    rw [c2p247_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_247) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_247).overflow = false
    rw [c2p247_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_247) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_247).overflow = false
    rw [c2p247_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_247) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_247).overflow = false
    rw [c2p247_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_247) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_247).overflow = false
    rw [c2p247_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 248. -/
def start_2_248 : Level := canon clock2 248

checkpoints c2p248 := sched2 from start_2_248

theorem period_2_248 : Period clock2 248 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_248 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p248_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_248) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_248).overflow = false
    rw [c2p248_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_248) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_248).overflow = false
    rw [c2p248_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_248) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_248).overflow = false
    rw [c2p248_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_248) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_248).overflow = false
    rw [c2p248_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_248) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_248).overflow = false
    rw [c2p248_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_248) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_248).overflow = false
    rw [c2p248_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_248) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_248).overflow = false
    rw [c2p248_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_248) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_248).overflow = false
    rw [c2p248_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_248) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_248).overflow = false
    rw [c2p248_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_248) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_248).overflow = false
    rw [c2p248_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_248) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_248).overflow = false
    rw [c2p248_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_248) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_248).overflow = false
    rw [c2p248_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_248) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_248).overflow = false
    rw [c2p248_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_248) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_248).overflow = false
    rw [c2p248_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_248) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_248).overflow = false
    rw [c2p248_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_248) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_248).overflow = false
    rw [c2p248_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_248) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_248).overflow = false
    rw [c2p248_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_248) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_248).overflow = false
    rw [c2p248_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_248) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_248).overflow = false
    rw [c2p248_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 249. -/
def start_2_249 : Level := canon clock2 249

checkpoints c2p249 := sched2 from start_2_249

theorem period_2_249 : Period clock2 249 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_249 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p249_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_249) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_249).overflow = false
    rw [c2p249_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_249) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_249).overflow = false
    rw [c2p249_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_249) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_249).overflow = false
    rw [c2p249_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_249) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_249).overflow = false
    rw [c2p249_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_249) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_249).overflow = false
    rw [c2p249_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_249) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_249).overflow = false
    rw [c2p249_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_249) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_249).overflow = false
    rw [c2p249_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_249) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_249).overflow = false
    rw [c2p249_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_249) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_249).overflow = false
    rw [c2p249_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_249) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_249).overflow = false
    rw [c2p249_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_249) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_249).overflow = false
    rw [c2p249_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_249) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_249).overflow = false
    rw [c2p249_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_249) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_249).overflow = false
    rw [c2p249_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_249) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_249).overflow = false
    rw [c2p249_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_249) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_249).overflow = false
    rw [c2p249_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_249) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_249).overflow = false
    rw [c2p249_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_249) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_249).overflow = false
    rw [c2p249_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_249) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_249).overflow = false
    rw [c2p249_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_249) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_249).overflow = false
    rw [c2p249_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 250. -/
def start_2_250 : Level := canon clock2 250

checkpoints c2p250 := sched2 from start_2_250

theorem period_2_250 : Period clock2 250 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_250 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p250_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_250) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_250).overflow = false
    rw [c2p250_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_250) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_250).overflow = false
    rw [c2p250_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_250) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_250).overflow = false
    rw [c2p250_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_250) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_250).overflow = false
    rw [c2p250_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_250) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_250).overflow = false
    rw [c2p250_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_250) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_250).overflow = false
    rw [c2p250_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_250) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_250).overflow = false
    rw [c2p250_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_250) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_250).overflow = false
    rw [c2p250_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_250) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_250).overflow = false
    rw [c2p250_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_250) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_250).overflow = false
    rw [c2p250_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_250) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_250).overflow = false
    rw [c2p250_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_250) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_250).overflow = false
    rw [c2p250_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_250) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_250).overflow = false
    rw [c2p250_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_250) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_250).overflow = false
    rw [c2p250_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_250) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_250).overflow = false
    rw [c2p250_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_250) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_250).overflow = false
    rw [c2p250_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_250) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_250).overflow = false
    rw [c2p250_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_250) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_250).overflow = false
    rw [c2p250_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_250) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_250).overflow = false
    rw [c2p250_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 251. -/
def start_2_251 : Level := canon clock2 251

checkpoints c2p251 := sched2 from start_2_251

theorem period_2_251 : Period clock2 251 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_251 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p251_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_251) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_251).overflow = false
    rw [c2p251_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_251) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_251).overflow = false
    rw [c2p251_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_251) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_251).overflow = false
    rw [c2p251_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_251) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_251).overflow = false
    rw [c2p251_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_251) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_251).overflow = false
    rw [c2p251_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_251) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_251).overflow = false
    rw [c2p251_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_251) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_251).overflow = false
    rw [c2p251_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_251) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_251).overflow = false
    rw [c2p251_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_251) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_251).overflow = false
    rw [c2p251_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_251) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_251).overflow = false
    rw [c2p251_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_251) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_251).overflow = false
    rw [c2p251_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_251) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_251).overflow = false
    rw [c2p251_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_251) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_251).overflow = false
    rw [c2p251_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_251) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_251).overflow = false
    rw [c2p251_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_251) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_251).overflow = false
    rw [c2p251_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_251) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_251).overflow = false
    rw [c2p251_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_251) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_251).overflow = false
    rw [c2p251_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_251) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_251).overflow = false
    rw [c2p251_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_251) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_251).overflow = false
    rw [c2p251_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 252. -/
def start_2_252 : Level := canon clock2 252

checkpoints c2p252 := sched2 from start_2_252

theorem period_2_252 : Period clock2 252 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_252 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p252_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_252) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_252).overflow = false
    rw [c2p252_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_252) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_252).overflow = false
    rw [c2p252_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_252) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_252).overflow = false
    rw [c2p252_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_252) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_252).overflow = false
    rw [c2p252_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_252) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_252).overflow = false
    rw [c2p252_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_252) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_252).overflow = false
    rw [c2p252_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_252) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_252).overflow = false
    rw [c2p252_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_252) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_252).overflow = false
    rw [c2p252_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_252) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_252).overflow = false
    rw [c2p252_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_252) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_252).overflow = false
    rw [c2p252_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_252) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_252).overflow = false
    rw [c2p252_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_252) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_252).overflow = false
    rw [c2p252_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_252) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_252).overflow = false
    rw [c2p252_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_252) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_252).overflow = false
    rw [c2p252_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_252) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_252).overflow = false
    rw [c2p252_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_252) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_252).overflow = false
    rw [c2p252_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_252) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_252).overflow = false
    rw [c2p252_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_252) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_252).overflow = false
    rw [c2p252_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_252) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_252).overflow = false
    rw [c2p252_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 253. -/
def start_2_253 : Level := canon clock2 253

checkpoints c2p253 := sched2 from start_2_253

theorem period_2_253 : Period clock2 253 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_253 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p253_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_253) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_253).overflow = false
    rw [c2p253_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_253) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_253).overflow = false
    rw [c2p253_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_253) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_253).overflow = false
    rw [c2p253_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_253) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_253).overflow = false
    rw [c2p253_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_253) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_253).overflow = false
    rw [c2p253_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_253) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_253).overflow = false
    rw [c2p253_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_253) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_253).overflow = false
    rw [c2p253_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_253) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_253).overflow = false
    rw [c2p253_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_253) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_253).overflow = false
    rw [c2p253_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_253) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_253).overflow = false
    rw [c2p253_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_253) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_253).overflow = false
    rw [c2p253_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_253) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_253).overflow = false
    rw [c2p253_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_253) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_253).overflow = false
    rw [c2p253_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_253) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_253).overflow = false
    rw [c2p253_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_253) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_253).overflow = false
    rw [c2p253_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_253) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_253).overflow = false
    rw [c2p253_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_253) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_253).overflow = false
    rw [c2p253_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_253) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_253).overflow = false
    rw [c2p253_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_253) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_253).overflow = false
    rw [c2p253_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 254. -/
def start_2_254 : Level := canon clock2 254

checkpoints c2p254 := sched2 from start_2_254

theorem period_2_254 : Period clock2 254 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_254 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p254_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_254) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_254).overflow = false
    rw [c2p254_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_254) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_254).overflow = false
    rw [c2p254_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_254) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_254).overflow = false
    rw [c2p254_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_254) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_254).overflow = false
    rw [c2p254_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_254) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_254).overflow = false
    rw [c2p254_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_254) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_254).overflow = false
    rw [c2p254_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_254) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_254).overflow = false
    rw [c2p254_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_254) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_254).overflow = false
    rw [c2p254_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_254) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_254).overflow = false
    rw [c2p254_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_254) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_254).overflow = false
    rw [c2p254_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_254) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_254).overflow = false
    rw [c2p254_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_254) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_254).overflow = false
    rw [c2p254_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_254) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_254).overflow = false
    rw [c2p254_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_254) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_254).overflow = false
    rw [c2p254_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_254) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_254).overflow = false
    rw [c2p254_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_254) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_254).overflow = false
    rw [c2p254_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_254) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_254).overflow = false
    rw [c2p254_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_254) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_254).overflow = false
    rw [c2p254_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_254) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_254).overflow = false
    rw [c2p254_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 255. -/
def start_2_255 : Level := canon clock2 255

checkpoints c2p255 := sched2 from start_2_255

theorem period_2_255 : Period clock2 255 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_255 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p255_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_255) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_255).overflow = false
    rw [c2p255_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_255) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_255).overflow = false
    rw [c2p255_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_255) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_255).overflow = false
    rw [c2p255_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_255) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_255).overflow = false
    rw [c2p255_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_255) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_255).overflow = false
    rw [c2p255_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_255) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_255).overflow = false
    rw [c2p255_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_255) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_255).overflow = false
    rw [c2p255_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_255) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_255).overflow = false
    rw [c2p255_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_255) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_255).overflow = false
    rw [c2p255_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_255) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_255).overflow = false
    rw [c2p255_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_255) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_255).overflow = false
    rw [c2p255_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_255) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_255).overflow = false
    rw [c2p255_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_255) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_255).overflow = false
    rw [c2p255_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_255) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_255).overflow = false
    rw [c2p255_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_255) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_255).overflow = false
    rw [c2p255_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_255) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_255).overflow = false
    rw [c2p255_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_255) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_255).overflow = false
    rw [c2p255_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_255) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_255).overflow = false
    rw [c2p255_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_255) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_255).overflow = false
    rw [c2p255_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 256. -/
def start_2_256 : Level := canon clock2 256

checkpoints c2p256 := sched2 from start_2_256

theorem period_2_256 : Period clock2 256 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_256 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p256_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_256) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_256).overflow = false
    rw [c2p256_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_256) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_256).overflow = false
    rw [c2p256_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_256) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_256).overflow = false
    rw [c2p256_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_256) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_256).overflow = false
    rw [c2p256_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_256) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_256).overflow = false
    rw [c2p256_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_256) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_256).overflow = false
    rw [c2p256_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_256) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_256).overflow = false
    rw [c2p256_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_256) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_256).overflow = false
    rw [c2p256_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_256) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_256).overflow = false
    rw [c2p256_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_256) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_256).overflow = false
    rw [c2p256_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_256) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_256).overflow = false
    rw [c2p256_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_256) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_256).overflow = false
    rw [c2p256_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_256) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_256).overflow = false
    rw [c2p256_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_256) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_256).overflow = false
    rw [c2p256_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_256) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_256).overflow = false
    rw [c2p256_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_256) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_256).overflow = false
    rw [c2p256_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_256) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_256).overflow = false
    rw [c2p256_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_256) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_256).overflow = false
    rw [c2p256_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_256) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_256).overflow = false
    rw [c2p256_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 257. -/
def start_2_257 : Level := canon clock2 257

checkpoints c2p257 := sched2 from start_2_257

theorem period_2_257 : Period clock2 257 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_257 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p257_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_257) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_257).overflow = false
    rw [c2p257_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_257) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_257).overflow = false
    rw [c2p257_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_257) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_257).overflow = false
    rw [c2p257_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_257) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_257).overflow = false
    rw [c2p257_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_257) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_257).overflow = false
    rw [c2p257_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_257) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_257).overflow = false
    rw [c2p257_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_257) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_257).overflow = false
    rw [c2p257_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_257) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_257).overflow = false
    rw [c2p257_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_257) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_257).overflow = false
    rw [c2p257_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_257) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_257).overflow = false
    rw [c2p257_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_257) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_257).overflow = false
    rw [c2p257_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_257) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_257).overflow = false
    rw [c2p257_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_257) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_257).overflow = false
    rw [c2p257_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_257) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_257).overflow = false
    rw [c2p257_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_257) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_257).overflow = false
    rw [c2p257_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_257) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_257).overflow = false
    rw [c2p257_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_257) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_257).overflow = false
    rw [c2p257_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_257) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_257).overflow = false
    rw [c2p257_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_257) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_257).overflow = false
    rw [c2p257_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 258. -/
def start_2_258 : Level := canon clock2 258

checkpoints c2p258 := sched2 from start_2_258

theorem period_2_258 : Period clock2 258 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_258 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p258_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_258) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_258).overflow = false
    rw [c2p258_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_258) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_258).overflow = false
    rw [c2p258_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_258) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_258).overflow = false
    rw [c2p258_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_258) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_258).overflow = false
    rw [c2p258_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_258) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_258).overflow = false
    rw [c2p258_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_258) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_258).overflow = false
    rw [c2p258_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_258) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_258).overflow = false
    rw [c2p258_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_258) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_258).overflow = false
    rw [c2p258_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_258) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_258).overflow = false
    rw [c2p258_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_258) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_258).overflow = false
    rw [c2p258_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_258) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_258).overflow = false
    rw [c2p258_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_258) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_258).overflow = false
    rw [c2p258_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_258) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_258).overflow = false
    rw [c2p258_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_258) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_258).overflow = false
    rw [c2p258_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_258) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_258).overflow = false
    rw [c2p258_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_258) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_258).overflow = false
    rw [c2p258_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_258) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_258).overflow = false
    rw [c2p258_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_258) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_258).overflow = false
    rw [c2p258_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_258) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_258).overflow = false
    rw [c2p258_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 259. -/
def start_2_259 : Level := canon clock2 259

checkpoints c2p259 := sched2 from start_2_259

theorem period_2_259 : Period clock2 259 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_259 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p259_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_259) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_259).overflow = false
    rw [c2p259_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_259) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_259).overflow = false
    rw [c2p259_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_259) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_259).overflow = false
    rw [c2p259_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_259) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_259).overflow = false
    rw [c2p259_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_259) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_259).overflow = false
    rw [c2p259_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_259) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_259).overflow = false
    rw [c2p259_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_259) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_259).overflow = false
    rw [c2p259_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_259) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_259).overflow = false
    rw [c2p259_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_259) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_259).overflow = false
    rw [c2p259_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_259) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_259).overflow = false
    rw [c2p259_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_259) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_259).overflow = false
    rw [c2p259_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_259) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_259).overflow = false
    rw [c2p259_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_259) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_259).overflow = false
    rw [c2p259_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_259) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_259).overflow = false
    rw [c2p259_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_259) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_259).overflow = false
    rw [c2p259_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_259) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_259).overflow = false
    rw [c2p259_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_259) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_259).overflow = false
    rw [c2p259_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_259) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_259).overflow = false
    rw [c2p259_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_259) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_259).overflow = false
    rw [c2p259_run_19]
    circuit_decide

theorem periods_2_240 (j : ℕ) (h1 : 240 ≤ j) (h2 : j < 260) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_240, period_2_241, period_2_242, period_2_243, period_2_244, period_2_245,
    period_2_246, period_2_247, period_2_248, period_2_249, period_2_250, period_2_251,
    period_2_252, period_2_253, period_2_254, period_2_255, period_2_256, period_2_257,
    period_2_258, period_2_259]

assert_standard_axioms periods_2_240

end Redstone.Exhaustive.HopperClock
