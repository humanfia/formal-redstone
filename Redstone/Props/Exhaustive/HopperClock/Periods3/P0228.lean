import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `228 ≤ j < 240` (`periods_3_228`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 228. -/
def start_3_228 : Level := canon clock3 228

checkpoints c3p228 := sched3 from start_3_228

theorem period_3_228 : Period clock3 228 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_228 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p228_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_228).overflow = false
    rw [c3p228_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_228).overflow = false
    rw [c3p228_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_228).overflow = false
    rw [c3p228_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_228).overflow = false
    rw [c3p228_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_228).overflow = false
    rw [c3p228_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_228).overflow = false
    rw [c3p228_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_228).overflow = false
    rw [c3p228_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_228).overflow = false
    rw [c3p228_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_228).overflow = false
    rw [c3p228_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_228).overflow = false
    rw [c3p228_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_228).overflow = false
    rw [c3p228_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_228).overflow = false
    rw [c3p228_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_228).overflow = false
    rw [c3p228_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_228).overflow = false
    rw [c3p228_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_228).overflow = false
    rw [c3p228_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_228).overflow = false
    rw [c3p228_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_228).overflow = false
    rw [c3p228_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_228).overflow = false
    rw [c3p228_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_228).overflow = false
    rw [c3p228_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_228).overflow = false
    rw [c3p228_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_228).overflow = false
    rw [c3p228_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_228).overflow = false
    rw [c3p228_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_228).overflow = false
    rw [c3p228_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_228).overflow = false
    rw [c3p228_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_228).overflow = false
    rw [c3p228_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_228).overflow = false
    rw [c3p228_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_228).overflow = false
    rw [c3p228_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_228).overflow = false
    rw [c3p228_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_228).overflow = false
    rw [c3p228_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_228).overflow = false
    rw [c3p228_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_228).overflow = false
    rw [c3p228_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_228).overflow = false
    rw [c3p228_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_228).overflow = false
    rw [c3p228_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_228).overflow = false
    rw [c3p228_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_228) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_228).overflow = false
    rw [c3p228_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 229. -/
def start_3_229 : Level := canon clock3 229

checkpoints c3p229 := sched3 from start_3_229

theorem period_3_229 : Period clock3 229 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_229 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p229_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_229).overflow = false
    rw [c3p229_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_229).overflow = false
    rw [c3p229_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_229).overflow = false
    rw [c3p229_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_229).overflow = false
    rw [c3p229_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_229).overflow = false
    rw [c3p229_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_229).overflow = false
    rw [c3p229_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_229).overflow = false
    rw [c3p229_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_229).overflow = false
    rw [c3p229_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_229).overflow = false
    rw [c3p229_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_229).overflow = false
    rw [c3p229_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_229).overflow = false
    rw [c3p229_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_229).overflow = false
    rw [c3p229_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_229).overflow = false
    rw [c3p229_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_229).overflow = false
    rw [c3p229_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_229).overflow = false
    rw [c3p229_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_229).overflow = false
    rw [c3p229_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_229).overflow = false
    rw [c3p229_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_229).overflow = false
    rw [c3p229_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_229).overflow = false
    rw [c3p229_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_229).overflow = false
    rw [c3p229_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_229).overflow = false
    rw [c3p229_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_229).overflow = false
    rw [c3p229_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_229).overflow = false
    rw [c3p229_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_229).overflow = false
    rw [c3p229_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_229).overflow = false
    rw [c3p229_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_229).overflow = false
    rw [c3p229_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_229).overflow = false
    rw [c3p229_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_229).overflow = false
    rw [c3p229_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_229).overflow = false
    rw [c3p229_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_229).overflow = false
    rw [c3p229_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_229).overflow = false
    rw [c3p229_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_229).overflow = false
    rw [c3p229_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_229).overflow = false
    rw [c3p229_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_229).overflow = false
    rw [c3p229_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_229) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_229).overflow = false
    rw [c3p229_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 230. -/
def start_3_230 : Level := canon clock3 230

checkpoints c3p230 := sched3 from start_3_230

theorem period_3_230 : Period clock3 230 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_230 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p230_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_230).overflow = false
    rw [c3p230_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_230).overflow = false
    rw [c3p230_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_230).overflow = false
    rw [c3p230_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_230).overflow = false
    rw [c3p230_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_230).overflow = false
    rw [c3p230_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_230).overflow = false
    rw [c3p230_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_230).overflow = false
    rw [c3p230_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_230).overflow = false
    rw [c3p230_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_230).overflow = false
    rw [c3p230_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_230).overflow = false
    rw [c3p230_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_230).overflow = false
    rw [c3p230_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_230).overflow = false
    rw [c3p230_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_230).overflow = false
    rw [c3p230_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_230).overflow = false
    rw [c3p230_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_230).overflow = false
    rw [c3p230_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_230).overflow = false
    rw [c3p230_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_230).overflow = false
    rw [c3p230_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_230).overflow = false
    rw [c3p230_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_230).overflow = false
    rw [c3p230_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_230).overflow = false
    rw [c3p230_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_230).overflow = false
    rw [c3p230_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_230).overflow = false
    rw [c3p230_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_230).overflow = false
    rw [c3p230_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_230).overflow = false
    rw [c3p230_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_230).overflow = false
    rw [c3p230_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_230).overflow = false
    rw [c3p230_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_230).overflow = false
    rw [c3p230_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_230).overflow = false
    rw [c3p230_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_230).overflow = false
    rw [c3p230_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_230).overflow = false
    rw [c3p230_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_230).overflow = false
    rw [c3p230_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_230).overflow = false
    rw [c3p230_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_230).overflow = false
    rw [c3p230_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_230).overflow = false
    rw [c3p230_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_230) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_230).overflow = false
    rw [c3p230_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 231. -/
def start_3_231 : Level := canon clock3 231

checkpoints c3p231 := sched3 from start_3_231

theorem period_3_231 : Period clock3 231 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_231 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p231_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_231).overflow = false
    rw [c3p231_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_231).overflow = false
    rw [c3p231_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_231).overflow = false
    rw [c3p231_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_231).overflow = false
    rw [c3p231_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_231).overflow = false
    rw [c3p231_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_231).overflow = false
    rw [c3p231_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_231).overflow = false
    rw [c3p231_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_231).overflow = false
    rw [c3p231_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_231).overflow = false
    rw [c3p231_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_231).overflow = false
    rw [c3p231_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_231).overflow = false
    rw [c3p231_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_231).overflow = false
    rw [c3p231_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_231).overflow = false
    rw [c3p231_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_231).overflow = false
    rw [c3p231_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_231).overflow = false
    rw [c3p231_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_231).overflow = false
    rw [c3p231_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_231).overflow = false
    rw [c3p231_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_231).overflow = false
    rw [c3p231_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_231).overflow = false
    rw [c3p231_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_231).overflow = false
    rw [c3p231_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_231).overflow = false
    rw [c3p231_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_231).overflow = false
    rw [c3p231_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_231).overflow = false
    rw [c3p231_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_231).overflow = false
    rw [c3p231_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_231).overflow = false
    rw [c3p231_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_231).overflow = false
    rw [c3p231_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_231).overflow = false
    rw [c3p231_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_231).overflow = false
    rw [c3p231_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_231).overflow = false
    rw [c3p231_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_231).overflow = false
    rw [c3p231_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_231).overflow = false
    rw [c3p231_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_231).overflow = false
    rw [c3p231_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_231).overflow = false
    rw [c3p231_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_231).overflow = false
    rw [c3p231_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_231) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_231).overflow = false
    rw [c3p231_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 232. -/
def start_3_232 : Level := canon clock3 232

checkpoints c3p232 := sched3 from start_3_232

theorem period_3_232 : Period clock3 232 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_232 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p232_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_232).overflow = false
    rw [c3p232_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_232).overflow = false
    rw [c3p232_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_232).overflow = false
    rw [c3p232_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_232).overflow = false
    rw [c3p232_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_232).overflow = false
    rw [c3p232_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_232).overflow = false
    rw [c3p232_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_232).overflow = false
    rw [c3p232_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_232).overflow = false
    rw [c3p232_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_232).overflow = false
    rw [c3p232_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_232).overflow = false
    rw [c3p232_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_232).overflow = false
    rw [c3p232_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_232).overflow = false
    rw [c3p232_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_232).overflow = false
    rw [c3p232_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_232).overflow = false
    rw [c3p232_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_232).overflow = false
    rw [c3p232_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_232).overflow = false
    rw [c3p232_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_232).overflow = false
    rw [c3p232_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_232).overflow = false
    rw [c3p232_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_232).overflow = false
    rw [c3p232_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_232).overflow = false
    rw [c3p232_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_232).overflow = false
    rw [c3p232_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_232).overflow = false
    rw [c3p232_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_232).overflow = false
    rw [c3p232_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_232).overflow = false
    rw [c3p232_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_232).overflow = false
    rw [c3p232_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_232).overflow = false
    rw [c3p232_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_232).overflow = false
    rw [c3p232_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_232).overflow = false
    rw [c3p232_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_232).overflow = false
    rw [c3p232_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_232).overflow = false
    rw [c3p232_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_232).overflow = false
    rw [c3p232_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_232).overflow = false
    rw [c3p232_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_232).overflow = false
    rw [c3p232_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_232).overflow = false
    rw [c3p232_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_232) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_232).overflow = false
    rw [c3p232_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 233. -/
def start_3_233 : Level := canon clock3 233

checkpoints c3p233 := sched3 from start_3_233

theorem period_3_233 : Period clock3 233 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_233 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p233_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_233).overflow = false
    rw [c3p233_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_233).overflow = false
    rw [c3p233_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_233).overflow = false
    rw [c3p233_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_233).overflow = false
    rw [c3p233_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_233).overflow = false
    rw [c3p233_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_233).overflow = false
    rw [c3p233_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_233).overflow = false
    rw [c3p233_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_233).overflow = false
    rw [c3p233_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_233).overflow = false
    rw [c3p233_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_233).overflow = false
    rw [c3p233_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_233).overflow = false
    rw [c3p233_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_233).overflow = false
    rw [c3p233_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_233).overflow = false
    rw [c3p233_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_233).overflow = false
    rw [c3p233_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_233).overflow = false
    rw [c3p233_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_233).overflow = false
    rw [c3p233_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_233).overflow = false
    rw [c3p233_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_233).overflow = false
    rw [c3p233_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_233).overflow = false
    rw [c3p233_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_233).overflow = false
    rw [c3p233_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_233).overflow = false
    rw [c3p233_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_233).overflow = false
    rw [c3p233_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_233).overflow = false
    rw [c3p233_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_233).overflow = false
    rw [c3p233_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_233).overflow = false
    rw [c3p233_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_233).overflow = false
    rw [c3p233_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_233).overflow = false
    rw [c3p233_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_233).overflow = false
    rw [c3p233_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_233).overflow = false
    rw [c3p233_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_233).overflow = false
    rw [c3p233_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_233).overflow = false
    rw [c3p233_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_233).overflow = false
    rw [c3p233_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_233).overflow = false
    rw [c3p233_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_233).overflow = false
    rw [c3p233_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_233) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_233).overflow = false
    rw [c3p233_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 234. -/
def start_3_234 : Level := canon clock3 234

checkpoints c3p234 := sched3 from start_3_234

theorem period_3_234 : Period clock3 234 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_234 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p234_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_234).overflow = false
    rw [c3p234_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_234).overflow = false
    rw [c3p234_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_234).overflow = false
    rw [c3p234_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_234).overflow = false
    rw [c3p234_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_234).overflow = false
    rw [c3p234_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_234).overflow = false
    rw [c3p234_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_234).overflow = false
    rw [c3p234_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_234).overflow = false
    rw [c3p234_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_234).overflow = false
    rw [c3p234_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_234).overflow = false
    rw [c3p234_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_234).overflow = false
    rw [c3p234_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_234).overflow = false
    rw [c3p234_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_234).overflow = false
    rw [c3p234_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_234).overflow = false
    rw [c3p234_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_234).overflow = false
    rw [c3p234_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_234).overflow = false
    rw [c3p234_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_234).overflow = false
    rw [c3p234_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_234).overflow = false
    rw [c3p234_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_234).overflow = false
    rw [c3p234_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_234).overflow = false
    rw [c3p234_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_234).overflow = false
    rw [c3p234_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_234).overflow = false
    rw [c3p234_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_234).overflow = false
    rw [c3p234_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_234).overflow = false
    rw [c3p234_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_234).overflow = false
    rw [c3p234_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_234).overflow = false
    rw [c3p234_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_234).overflow = false
    rw [c3p234_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_234).overflow = false
    rw [c3p234_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_234).overflow = false
    rw [c3p234_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_234).overflow = false
    rw [c3p234_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_234).overflow = false
    rw [c3p234_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_234).overflow = false
    rw [c3p234_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_234).overflow = false
    rw [c3p234_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_234).overflow = false
    rw [c3p234_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_234) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_234).overflow = false
    rw [c3p234_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 235. -/
def start_3_235 : Level := canon clock3 235

checkpoints c3p235 := sched3 from start_3_235

theorem period_3_235 : Period clock3 235 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_235 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p235_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_235).overflow = false
    rw [c3p235_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_235).overflow = false
    rw [c3p235_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_235).overflow = false
    rw [c3p235_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_235).overflow = false
    rw [c3p235_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_235).overflow = false
    rw [c3p235_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_235).overflow = false
    rw [c3p235_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_235).overflow = false
    rw [c3p235_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_235).overflow = false
    rw [c3p235_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_235).overflow = false
    rw [c3p235_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_235).overflow = false
    rw [c3p235_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_235).overflow = false
    rw [c3p235_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_235).overflow = false
    rw [c3p235_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_235).overflow = false
    rw [c3p235_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_235).overflow = false
    rw [c3p235_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_235).overflow = false
    rw [c3p235_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_235).overflow = false
    rw [c3p235_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_235).overflow = false
    rw [c3p235_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_235).overflow = false
    rw [c3p235_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_235).overflow = false
    rw [c3p235_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_235).overflow = false
    rw [c3p235_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_235).overflow = false
    rw [c3p235_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_235).overflow = false
    rw [c3p235_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_235).overflow = false
    rw [c3p235_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_235).overflow = false
    rw [c3p235_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_235).overflow = false
    rw [c3p235_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_235).overflow = false
    rw [c3p235_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_235).overflow = false
    rw [c3p235_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_235).overflow = false
    rw [c3p235_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_235).overflow = false
    rw [c3p235_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_235).overflow = false
    rw [c3p235_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_235).overflow = false
    rw [c3p235_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_235).overflow = false
    rw [c3p235_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_235).overflow = false
    rw [c3p235_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_235).overflow = false
    rw [c3p235_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_235) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_235).overflow = false
    rw [c3p235_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 236. -/
def start_3_236 : Level := canon clock3 236

checkpoints c3p236 := sched3 from start_3_236

theorem period_3_236 : Period clock3 236 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_236 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p236_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_236).overflow = false
    rw [c3p236_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_236).overflow = false
    rw [c3p236_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_236).overflow = false
    rw [c3p236_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_236).overflow = false
    rw [c3p236_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_236).overflow = false
    rw [c3p236_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_236).overflow = false
    rw [c3p236_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_236).overflow = false
    rw [c3p236_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_236).overflow = false
    rw [c3p236_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_236).overflow = false
    rw [c3p236_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_236).overflow = false
    rw [c3p236_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_236).overflow = false
    rw [c3p236_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_236).overflow = false
    rw [c3p236_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_236).overflow = false
    rw [c3p236_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_236).overflow = false
    rw [c3p236_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_236).overflow = false
    rw [c3p236_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_236).overflow = false
    rw [c3p236_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_236).overflow = false
    rw [c3p236_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_236).overflow = false
    rw [c3p236_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_236).overflow = false
    rw [c3p236_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_236).overflow = false
    rw [c3p236_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_236).overflow = false
    rw [c3p236_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_236).overflow = false
    rw [c3p236_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_236).overflow = false
    rw [c3p236_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_236).overflow = false
    rw [c3p236_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_236).overflow = false
    rw [c3p236_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_236).overflow = false
    rw [c3p236_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_236).overflow = false
    rw [c3p236_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_236).overflow = false
    rw [c3p236_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_236).overflow = false
    rw [c3p236_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_236).overflow = false
    rw [c3p236_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_236).overflow = false
    rw [c3p236_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_236).overflow = false
    rw [c3p236_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_236).overflow = false
    rw [c3p236_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_236).overflow = false
    rw [c3p236_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_236) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_236).overflow = false
    rw [c3p236_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 237. -/
def start_3_237 : Level := canon clock3 237

checkpoints c3p237 := sched3 from start_3_237

theorem period_3_237 : Period clock3 237 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_237 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p237_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_237).overflow = false
    rw [c3p237_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_237).overflow = false
    rw [c3p237_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_237).overflow = false
    rw [c3p237_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_237).overflow = false
    rw [c3p237_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_237).overflow = false
    rw [c3p237_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_237).overflow = false
    rw [c3p237_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_237).overflow = false
    rw [c3p237_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_237).overflow = false
    rw [c3p237_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_237).overflow = false
    rw [c3p237_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_237).overflow = false
    rw [c3p237_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_237).overflow = false
    rw [c3p237_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_237).overflow = false
    rw [c3p237_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_237).overflow = false
    rw [c3p237_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_237).overflow = false
    rw [c3p237_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_237).overflow = false
    rw [c3p237_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_237).overflow = false
    rw [c3p237_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_237).overflow = false
    rw [c3p237_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_237).overflow = false
    rw [c3p237_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_237).overflow = false
    rw [c3p237_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_237).overflow = false
    rw [c3p237_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_237).overflow = false
    rw [c3p237_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_237).overflow = false
    rw [c3p237_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_237).overflow = false
    rw [c3p237_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_237).overflow = false
    rw [c3p237_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_237).overflow = false
    rw [c3p237_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_237).overflow = false
    rw [c3p237_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_237).overflow = false
    rw [c3p237_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_237).overflow = false
    rw [c3p237_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_237).overflow = false
    rw [c3p237_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_237).overflow = false
    rw [c3p237_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_237).overflow = false
    rw [c3p237_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_237).overflow = false
    rw [c3p237_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_237).overflow = false
    rw [c3p237_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_237).overflow = false
    rw [c3p237_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_237) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_237).overflow = false
    rw [c3p237_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 238. -/
def start_3_238 : Level := canon clock3 238

checkpoints c3p238 := sched3 from start_3_238

theorem period_3_238 : Period clock3 238 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_238 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p238_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_238).overflow = false
    rw [c3p238_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_238).overflow = false
    rw [c3p238_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_238).overflow = false
    rw [c3p238_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_238).overflow = false
    rw [c3p238_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_238).overflow = false
    rw [c3p238_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_238).overflow = false
    rw [c3p238_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_238).overflow = false
    rw [c3p238_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_238).overflow = false
    rw [c3p238_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_238).overflow = false
    rw [c3p238_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_238).overflow = false
    rw [c3p238_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_238).overflow = false
    rw [c3p238_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_238).overflow = false
    rw [c3p238_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_238).overflow = false
    rw [c3p238_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_238).overflow = false
    rw [c3p238_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_238).overflow = false
    rw [c3p238_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_238).overflow = false
    rw [c3p238_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_238).overflow = false
    rw [c3p238_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_238).overflow = false
    rw [c3p238_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_238).overflow = false
    rw [c3p238_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_238).overflow = false
    rw [c3p238_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_238).overflow = false
    rw [c3p238_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_238).overflow = false
    rw [c3p238_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_238).overflow = false
    rw [c3p238_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_238).overflow = false
    rw [c3p238_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_238).overflow = false
    rw [c3p238_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_238).overflow = false
    rw [c3p238_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_238).overflow = false
    rw [c3p238_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_238).overflow = false
    rw [c3p238_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_238).overflow = false
    rw [c3p238_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_238).overflow = false
    rw [c3p238_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_238).overflow = false
    rw [c3p238_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_238).overflow = false
    rw [c3p238_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_238).overflow = false
    rw [c3p238_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_238).overflow = false
    rw [c3p238_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_238) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_238).overflow = false
    rw [c3p238_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 239. -/
def start_3_239 : Level := canon clock3 239

checkpoints c3p239 := sched3 from start_3_239

theorem period_3_239 : Period clock3 239 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_239 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p239_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_239).overflow = false
    rw [c3p239_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_239).overflow = false
    rw [c3p239_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_239).overflow = false
    rw [c3p239_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_239).overflow = false
    rw [c3p239_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_239).overflow = false
    rw [c3p239_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_239).overflow = false
    rw [c3p239_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_239).overflow = false
    rw [c3p239_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_239).overflow = false
    rw [c3p239_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_239).overflow = false
    rw [c3p239_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_239).overflow = false
    rw [c3p239_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_239).overflow = false
    rw [c3p239_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_239).overflow = false
    rw [c3p239_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_239).overflow = false
    rw [c3p239_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_239).overflow = false
    rw [c3p239_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_239).overflow = false
    rw [c3p239_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_239).overflow = false
    rw [c3p239_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_239).overflow = false
    rw [c3p239_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_239).overflow = false
    rw [c3p239_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_239).overflow = false
    rw [c3p239_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_239).overflow = false
    rw [c3p239_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_239).overflow = false
    rw [c3p239_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_239).overflow = false
    rw [c3p239_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_239).overflow = false
    rw [c3p239_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_239).overflow = false
    rw [c3p239_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_239).overflow = false
    rw [c3p239_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_239).overflow = false
    rw [c3p239_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_239).overflow = false
    rw [c3p239_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_239).overflow = false
    rw [c3p239_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_239).overflow = false
    rw [c3p239_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_239).overflow = false
    rw [c3p239_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_239).overflow = false
    rw [c3p239_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_239).overflow = false
    rw [c3p239_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_239).overflow = false
    rw [c3p239_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_239).overflow = false
    rw [c3p239_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_239) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_239).overflow = false
    rw [c3p239_run_35]
    circuit_decide

theorem periods_3_228 (j : ℕ) (h1 : 228 ≤ j) (h2 : j < 240) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_228, period_3_229, period_3_230, period_3_231, period_3_232, period_3_233,
    period_3_234, period_3_235, period_3_236, period_3_237, period_3_238, period_3_239]

assert_standard_axioms periods_3_228

end Redstone.Exhaustive.HopperClock
