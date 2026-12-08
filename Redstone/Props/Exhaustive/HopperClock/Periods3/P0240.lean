import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `240 ≤ j < 252` (`periods_3_240`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 240. -/
def start_3_240 : Level := canon clock3 240

checkpoints c3p240 := sched3 from start_3_240

theorem period_3_240 : Period clock3 240 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_240 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p240_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_240).overflow = false
    rw [c3p240_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_240).overflow = false
    rw [c3p240_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_240).overflow = false
    rw [c3p240_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_240).overflow = false
    rw [c3p240_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_240).overflow = false
    rw [c3p240_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_240).overflow = false
    rw [c3p240_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_240).overflow = false
    rw [c3p240_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_240).overflow = false
    rw [c3p240_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_240).overflow = false
    rw [c3p240_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_240).overflow = false
    rw [c3p240_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_240).overflow = false
    rw [c3p240_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_240).overflow = false
    rw [c3p240_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_240).overflow = false
    rw [c3p240_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_240).overflow = false
    rw [c3p240_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_240).overflow = false
    rw [c3p240_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_240).overflow = false
    rw [c3p240_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_240).overflow = false
    rw [c3p240_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_240).overflow = false
    rw [c3p240_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_240).overflow = false
    rw [c3p240_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_240).overflow = false
    rw [c3p240_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_240).overflow = false
    rw [c3p240_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_240).overflow = false
    rw [c3p240_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_240).overflow = false
    rw [c3p240_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_240).overflow = false
    rw [c3p240_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_240).overflow = false
    rw [c3p240_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_240).overflow = false
    rw [c3p240_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_240).overflow = false
    rw [c3p240_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_240).overflow = false
    rw [c3p240_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_240).overflow = false
    rw [c3p240_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_240).overflow = false
    rw [c3p240_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_240).overflow = false
    rw [c3p240_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_240).overflow = false
    rw [c3p240_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_240).overflow = false
    rw [c3p240_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_240).overflow = false
    rw [c3p240_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_240) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_240).overflow = false
    rw [c3p240_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 241. -/
def start_3_241 : Level := canon clock3 241

checkpoints c3p241 := sched3 from start_3_241

theorem period_3_241 : Period clock3 241 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_241 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p241_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_241).overflow = false
    rw [c3p241_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_241).overflow = false
    rw [c3p241_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_241).overflow = false
    rw [c3p241_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_241).overflow = false
    rw [c3p241_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_241).overflow = false
    rw [c3p241_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_241).overflow = false
    rw [c3p241_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_241).overflow = false
    rw [c3p241_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_241).overflow = false
    rw [c3p241_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_241).overflow = false
    rw [c3p241_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_241).overflow = false
    rw [c3p241_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_241).overflow = false
    rw [c3p241_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_241).overflow = false
    rw [c3p241_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_241).overflow = false
    rw [c3p241_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_241).overflow = false
    rw [c3p241_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_241).overflow = false
    rw [c3p241_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_241).overflow = false
    rw [c3p241_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_241).overflow = false
    rw [c3p241_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_241).overflow = false
    rw [c3p241_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_241).overflow = false
    rw [c3p241_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_241).overflow = false
    rw [c3p241_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_241).overflow = false
    rw [c3p241_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_241).overflow = false
    rw [c3p241_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_241).overflow = false
    rw [c3p241_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_241).overflow = false
    rw [c3p241_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_241).overflow = false
    rw [c3p241_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_241).overflow = false
    rw [c3p241_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_241).overflow = false
    rw [c3p241_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_241).overflow = false
    rw [c3p241_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_241).overflow = false
    rw [c3p241_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_241).overflow = false
    rw [c3p241_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_241).overflow = false
    rw [c3p241_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_241).overflow = false
    rw [c3p241_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_241).overflow = false
    rw [c3p241_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_241).overflow = false
    rw [c3p241_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_241) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_241).overflow = false
    rw [c3p241_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 242. -/
def start_3_242 : Level := canon clock3 242

checkpoints c3p242 := sched3 from start_3_242

theorem period_3_242 : Period clock3 242 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_242 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p242_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_242).overflow = false
    rw [c3p242_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_242).overflow = false
    rw [c3p242_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_242).overflow = false
    rw [c3p242_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_242).overflow = false
    rw [c3p242_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_242).overflow = false
    rw [c3p242_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_242).overflow = false
    rw [c3p242_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_242).overflow = false
    rw [c3p242_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_242).overflow = false
    rw [c3p242_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_242).overflow = false
    rw [c3p242_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_242).overflow = false
    rw [c3p242_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_242).overflow = false
    rw [c3p242_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_242).overflow = false
    rw [c3p242_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_242).overflow = false
    rw [c3p242_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_242).overflow = false
    rw [c3p242_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_242).overflow = false
    rw [c3p242_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_242).overflow = false
    rw [c3p242_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_242).overflow = false
    rw [c3p242_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_242).overflow = false
    rw [c3p242_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_242).overflow = false
    rw [c3p242_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_242).overflow = false
    rw [c3p242_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_242).overflow = false
    rw [c3p242_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_242).overflow = false
    rw [c3p242_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_242).overflow = false
    rw [c3p242_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_242).overflow = false
    rw [c3p242_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_242).overflow = false
    rw [c3p242_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_242).overflow = false
    rw [c3p242_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_242).overflow = false
    rw [c3p242_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_242).overflow = false
    rw [c3p242_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_242).overflow = false
    rw [c3p242_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_242).overflow = false
    rw [c3p242_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_242).overflow = false
    rw [c3p242_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_242).overflow = false
    rw [c3p242_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_242).overflow = false
    rw [c3p242_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_242).overflow = false
    rw [c3p242_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_242) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_242).overflow = false
    rw [c3p242_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 243. -/
def start_3_243 : Level := canon clock3 243

checkpoints c3p243 := sched3 from start_3_243

theorem period_3_243 : Period clock3 243 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_243 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p243_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_243).overflow = false
    rw [c3p243_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_243).overflow = false
    rw [c3p243_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_243).overflow = false
    rw [c3p243_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_243).overflow = false
    rw [c3p243_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_243).overflow = false
    rw [c3p243_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_243).overflow = false
    rw [c3p243_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_243).overflow = false
    rw [c3p243_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_243).overflow = false
    rw [c3p243_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_243).overflow = false
    rw [c3p243_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_243).overflow = false
    rw [c3p243_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_243).overflow = false
    rw [c3p243_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_243).overflow = false
    rw [c3p243_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_243).overflow = false
    rw [c3p243_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_243).overflow = false
    rw [c3p243_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_243).overflow = false
    rw [c3p243_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_243).overflow = false
    rw [c3p243_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_243).overflow = false
    rw [c3p243_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_243).overflow = false
    rw [c3p243_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_243).overflow = false
    rw [c3p243_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_243).overflow = false
    rw [c3p243_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_243).overflow = false
    rw [c3p243_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_243).overflow = false
    rw [c3p243_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_243).overflow = false
    rw [c3p243_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_243).overflow = false
    rw [c3p243_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_243).overflow = false
    rw [c3p243_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_243).overflow = false
    rw [c3p243_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_243).overflow = false
    rw [c3p243_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_243).overflow = false
    rw [c3p243_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_243).overflow = false
    rw [c3p243_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_243).overflow = false
    rw [c3p243_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_243).overflow = false
    rw [c3p243_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_243).overflow = false
    rw [c3p243_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_243).overflow = false
    rw [c3p243_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_243).overflow = false
    rw [c3p243_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_243) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_243).overflow = false
    rw [c3p243_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 244. -/
def start_3_244 : Level := canon clock3 244

checkpoints c3p244 := sched3 from start_3_244

theorem period_3_244 : Period clock3 244 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_244 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p244_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_244).overflow = false
    rw [c3p244_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_244).overflow = false
    rw [c3p244_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_244).overflow = false
    rw [c3p244_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_244).overflow = false
    rw [c3p244_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_244).overflow = false
    rw [c3p244_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_244).overflow = false
    rw [c3p244_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_244).overflow = false
    rw [c3p244_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_244).overflow = false
    rw [c3p244_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_244).overflow = false
    rw [c3p244_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_244).overflow = false
    rw [c3p244_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_244).overflow = false
    rw [c3p244_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_244).overflow = false
    rw [c3p244_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_244).overflow = false
    rw [c3p244_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_244).overflow = false
    rw [c3p244_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_244).overflow = false
    rw [c3p244_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_244).overflow = false
    rw [c3p244_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_244).overflow = false
    rw [c3p244_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_244).overflow = false
    rw [c3p244_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_244).overflow = false
    rw [c3p244_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_244).overflow = false
    rw [c3p244_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_244).overflow = false
    rw [c3p244_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_244).overflow = false
    rw [c3p244_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_244).overflow = false
    rw [c3p244_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_244).overflow = false
    rw [c3p244_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_244).overflow = false
    rw [c3p244_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_244).overflow = false
    rw [c3p244_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_244).overflow = false
    rw [c3p244_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_244).overflow = false
    rw [c3p244_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_244).overflow = false
    rw [c3p244_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_244).overflow = false
    rw [c3p244_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_244).overflow = false
    rw [c3p244_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_244).overflow = false
    rw [c3p244_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_244).overflow = false
    rw [c3p244_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_244).overflow = false
    rw [c3p244_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_244) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_244).overflow = false
    rw [c3p244_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 245. -/
def start_3_245 : Level := canon clock3 245

checkpoints c3p245 := sched3 from start_3_245

theorem period_3_245 : Period clock3 245 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_245 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p245_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_245).overflow = false
    rw [c3p245_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_245).overflow = false
    rw [c3p245_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_245).overflow = false
    rw [c3p245_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_245).overflow = false
    rw [c3p245_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_245).overflow = false
    rw [c3p245_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_245).overflow = false
    rw [c3p245_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_245).overflow = false
    rw [c3p245_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_245).overflow = false
    rw [c3p245_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_245).overflow = false
    rw [c3p245_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_245).overflow = false
    rw [c3p245_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_245).overflow = false
    rw [c3p245_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_245).overflow = false
    rw [c3p245_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_245).overflow = false
    rw [c3p245_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_245).overflow = false
    rw [c3p245_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_245).overflow = false
    rw [c3p245_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_245).overflow = false
    rw [c3p245_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_245).overflow = false
    rw [c3p245_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_245).overflow = false
    rw [c3p245_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_245).overflow = false
    rw [c3p245_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_245).overflow = false
    rw [c3p245_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_245).overflow = false
    rw [c3p245_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_245).overflow = false
    rw [c3p245_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_245).overflow = false
    rw [c3p245_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_245).overflow = false
    rw [c3p245_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_245).overflow = false
    rw [c3p245_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_245).overflow = false
    rw [c3p245_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_245).overflow = false
    rw [c3p245_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_245).overflow = false
    rw [c3p245_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_245).overflow = false
    rw [c3p245_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_245).overflow = false
    rw [c3p245_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_245).overflow = false
    rw [c3p245_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_245).overflow = false
    rw [c3p245_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_245).overflow = false
    rw [c3p245_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_245).overflow = false
    rw [c3p245_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_245) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_245).overflow = false
    rw [c3p245_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 246. -/
def start_3_246 : Level := canon clock3 246

checkpoints c3p246 := sched3 from start_3_246

theorem period_3_246 : Period clock3 246 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_246 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p246_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_246).overflow = false
    rw [c3p246_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_246).overflow = false
    rw [c3p246_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_246).overflow = false
    rw [c3p246_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_246).overflow = false
    rw [c3p246_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_246).overflow = false
    rw [c3p246_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_246).overflow = false
    rw [c3p246_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_246).overflow = false
    rw [c3p246_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_246).overflow = false
    rw [c3p246_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_246).overflow = false
    rw [c3p246_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_246).overflow = false
    rw [c3p246_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_246).overflow = false
    rw [c3p246_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_246).overflow = false
    rw [c3p246_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_246).overflow = false
    rw [c3p246_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_246).overflow = false
    rw [c3p246_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_246).overflow = false
    rw [c3p246_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_246).overflow = false
    rw [c3p246_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_246).overflow = false
    rw [c3p246_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_246).overflow = false
    rw [c3p246_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_246).overflow = false
    rw [c3p246_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_246).overflow = false
    rw [c3p246_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_246).overflow = false
    rw [c3p246_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_246).overflow = false
    rw [c3p246_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_246).overflow = false
    rw [c3p246_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_246).overflow = false
    rw [c3p246_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_246).overflow = false
    rw [c3p246_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_246).overflow = false
    rw [c3p246_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_246).overflow = false
    rw [c3p246_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_246).overflow = false
    rw [c3p246_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_246).overflow = false
    rw [c3p246_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_246).overflow = false
    rw [c3p246_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_246).overflow = false
    rw [c3p246_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_246).overflow = false
    rw [c3p246_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_246).overflow = false
    rw [c3p246_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_246).overflow = false
    rw [c3p246_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_246) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_246).overflow = false
    rw [c3p246_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 247. -/
def start_3_247 : Level := canon clock3 247

checkpoints c3p247 := sched3 from start_3_247

theorem period_3_247 : Period clock3 247 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_247 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p247_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_247).overflow = false
    rw [c3p247_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_247).overflow = false
    rw [c3p247_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_247).overflow = false
    rw [c3p247_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_247).overflow = false
    rw [c3p247_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_247).overflow = false
    rw [c3p247_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_247).overflow = false
    rw [c3p247_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_247).overflow = false
    rw [c3p247_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_247).overflow = false
    rw [c3p247_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_247).overflow = false
    rw [c3p247_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_247).overflow = false
    rw [c3p247_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_247).overflow = false
    rw [c3p247_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_247).overflow = false
    rw [c3p247_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_247).overflow = false
    rw [c3p247_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_247).overflow = false
    rw [c3p247_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_247).overflow = false
    rw [c3p247_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_247).overflow = false
    rw [c3p247_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_247).overflow = false
    rw [c3p247_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_247).overflow = false
    rw [c3p247_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_247).overflow = false
    rw [c3p247_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_247).overflow = false
    rw [c3p247_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_247).overflow = false
    rw [c3p247_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_247).overflow = false
    rw [c3p247_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_247).overflow = false
    rw [c3p247_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_247).overflow = false
    rw [c3p247_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_247).overflow = false
    rw [c3p247_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_247).overflow = false
    rw [c3p247_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_247).overflow = false
    rw [c3p247_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_247).overflow = false
    rw [c3p247_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_247).overflow = false
    rw [c3p247_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_247).overflow = false
    rw [c3p247_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_247).overflow = false
    rw [c3p247_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_247).overflow = false
    rw [c3p247_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_247).overflow = false
    rw [c3p247_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_247).overflow = false
    rw [c3p247_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_247) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_247).overflow = false
    rw [c3p247_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 248. -/
def start_3_248 : Level := canon clock3 248

checkpoints c3p248 := sched3 from start_3_248

theorem period_3_248 : Period clock3 248 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_248 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p248_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_248).overflow = false
    rw [c3p248_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_248).overflow = false
    rw [c3p248_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_248).overflow = false
    rw [c3p248_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_248).overflow = false
    rw [c3p248_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_248).overflow = false
    rw [c3p248_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_248).overflow = false
    rw [c3p248_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_248).overflow = false
    rw [c3p248_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_248).overflow = false
    rw [c3p248_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_248).overflow = false
    rw [c3p248_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_248).overflow = false
    rw [c3p248_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_248).overflow = false
    rw [c3p248_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_248).overflow = false
    rw [c3p248_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_248).overflow = false
    rw [c3p248_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_248).overflow = false
    rw [c3p248_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_248).overflow = false
    rw [c3p248_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_248).overflow = false
    rw [c3p248_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_248).overflow = false
    rw [c3p248_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_248).overflow = false
    rw [c3p248_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_248).overflow = false
    rw [c3p248_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_248).overflow = false
    rw [c3p248_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_248).overflow = false
    rw [c3p248_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_248).overflow = false
    rw [c3p248_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_248).overflow = false
    rw [c3p248_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_248).overflow = false
    rw [c3p248_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_248).overflow = false
    rw [c3p248_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_248).overflow = false
    rw [c3p248_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_248).overflow = false
    rw [c3p248_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_248).overflow = false
    rw [c3p248_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_248).overflow = false
    rw [c3p248_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_248).overflow = false
    rw [c3p248_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_248).overflow = false
    rw [c3p248_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_248).overflow = false
    rw [c3p248_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_248).overflow = false
    rw [c3p248_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_248).overflow = false
    rw [c3p248_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_248) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_248).overflow = false
    rw [c3p248_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 249. -/
def start_3_249 : Level := canon clock3 249

checkpoints c3p249 := sched3 from start_3_249

theorem period_3_249 : Period clock3 249 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_249 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p249_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_249).overflow = false
    rw [c3p249_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_249).overflow = false
    rw [c3p249_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_249).overflow = false
    rw [c3p249_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_249).overflow = false
    rw [c3p249_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_249).overflow = false
    rw [c3p249_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_249).overflow = false
    rw [c3p249_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_249).overflow = false
    rw [c3p249_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_249).overflow = false
    rw [c3p249_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_249).overflow = false
    rw [c3p249_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_249).overflow = false
    rw [c3p249_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_249).overflow = false
    rw [c3p249_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_249).overflow = false
    rw [c3p249_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_249).overflow = false
    rw [c3p249_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_249).overflow = false
    rw [c3p249_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_249).overflow = false
    rw [c3p249_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_249).overflow = false
    rw [c3p249_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_249).overflow = false
    rw [c3p249_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_249).overflow = false
    rw [c3p249_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_249).overflow = false
    rw [c3p249_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_249).overflow = false
    rw [c3p249_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_249).overflow = false
    rw [c3p249_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_249).overflow = false
    rw [c3p249_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_249).overflow = false
    rw [c3p249_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_249).overflow = false
    rw [c3p249_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_249).overflow = false
    rw [c3p249_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_249).overflow = false
    rw [c3p249_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_249).overflow = false
    rw [c3p249_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_249).overflow = false
    rw [c3p249_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_249).overflow = false
    rw [c3p249_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_249).overflow = false
    rw [c3p249_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_249).overflow = false
    rw [c3p249_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_249).overflow = false
    rw [c3p249_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_249).overflow = false
    rw [c3p249_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_249).overflow = false
    rw [c3p249_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_249) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_249).overflow = false
    rw [c3p249_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 250. -/
def start_3_250 : Level := canon clock3 250

checkpoints c3p250 := sched3 from start_3_250

theorem period_3_250 : Period clock3 250 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_250 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p250_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_250).overflow = false
    rw [c3p250_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_250).overflow = false
    rw [c3p250_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_250).overflow = false
    rw [c3p250_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_250).overflow = false
    rw [c3p250_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_250).overflow = false
    rw [c3p250_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_250).overflow = false
    rw [c3p250_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_250).overflow = false
    rw [c3p250_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_250).overflow = false
    rw [c3p250_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_250).overflow = false
    rw [c3p250_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_250).overflow = false
    rw [c3p250_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_250).overflow = false
    rw [c3p250_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_250).overflow = false
    rw [c3p250_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_250).overflow = false
    rw [c3p250_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_250).overflow = false
    rw [c3p250_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_250).overflow = false
    rw [c3p250_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_250).overflow = false
    rw [c3p250_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_250).overflow = false
    rw [c3p250_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_250).overflow = false
    rw [c3p250_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_250).overflow = false
    rw [c3p250_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_250).overflow = false
    rw [c3p250_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_250).overflow = false
    rw [c3p250_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_250).overflow = false
    rw [c3p250_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_250).overflow = false
    rw [c3p250_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_250).overflow = false
    rw [c3p250_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_250).overflow = false
    rw [c3p250_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_250).overflow = false
    rw [c3p250_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_250).overflow = false
    rw [c3p250_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_250).overflow = false
    rw [c3p250_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_250).overflow = false
    rw [c3p250_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_250).overflow = false
    rw [c3p250_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_250).overflow = false
    rw [c3p250_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_250).overflow = false
    rw [c3p250_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_250).overflow = false
    rw [c3p250_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_250).overflow = false
    rw [c3p250_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_250) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_250).overflow = false
    rw [c3p250_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 251. -/
def start_3_251 : Level := canon clock3 251

checkpoints c3p251 := sched3 from start_3_251

theorem period_3_251 : Period clock3 251 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_251 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p251_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_251).overflow = false
    rw [c3p251_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_251).overflow = false
    rw [c3p251_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_251).overflow = false
    rw [c3p251_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_251).overflow = false
    rw [c3p251_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_251).overflow = false
    rw [c3p251_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_251).overflow = false
    rw [c3p251_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_251).overflow = false
    rw [c3p251_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_251).overflow = false
    rw [c3p251_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_251).overflow = false
    rw [c3p251_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_251).overflow = false
    rw [c3p251_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_251).overflow = false
    rw [c3p251_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_251).overflow = false
    rw [c3p251_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_251).overflow = false
    rw [c3p251_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_251).overflow = false
    rw [c3p251_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_251).overflow = false
    rw [c3p251_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_251).overflow = false
    rw [c3p251_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_251).overflow = false
    rw [c3p251_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_251).overflow = false
    rw [c3p251_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_251).overflow = false
    rw [c3p251_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_251).overflow = false
    rw [c3p251_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_251).overflow = false
    rw [c3p251_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_251).overflow = false
    rw [c3p251_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_251).overflow = false
    rw [c3p251_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_251).overflow = false
    rw [c3p251_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_251).overflow = false
    rw [c3p251_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_251).overflow = false
    rw [c3p251_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_251).overflow = false
    rw [c3p251_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_251).overflow = false
    rw [c3p251_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_251).overflow = false
    rw [c3p251_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_251).overflow = false
    rw [c3p251_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_251).overflow = false
    rw [c3p251_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_251).overflow = false
    rw [c3p251_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_251).overflow = false
    rw [c3p251_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_251).overflow = false
    rw [c3p251_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_251) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_251).overflow = false
    rw [c3p251_run_35]
    circuit_decide

theorem periods_3_240 (j : ℕ) (h1 : 240 ≤ j) (h2 : j < 252) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_240, period_3_241, period_3_242, period_3_243, period_3_244, period_3_245,
    period_3_246, period_3_247, period_3_248, period_3_249, period_3_250, period_3_251]

assert_standard_axioms periods_3_240

end Redstone.Exhaustive.HopperClock
