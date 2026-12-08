import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `252 ≤ j < 264` (`periods_3_252`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 252. -/
def start_3_252 : Level := canon clock3 252

checkpoints c3p252 := sched3 from start_3_252

theorem period_3_252 : Period clock3 252 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_252 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p252_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_252).overflow = false
    rw [c3p252_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_252).overflow = false
    rw [c3p252_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_252).overflow = false
    rw [c3p252_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_252).overflow = false
    rw [c3p252_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_252).overflow = false
    rw [c3p252_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_252).overflow = false
    rw [c3p252_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_252).overflow = false
    rw [c3p252_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_252).overflow = false
    rw [c3p252_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_252).overflow = false
    rw [c3p252_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_252).overflow = false
    rw [c3p252_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_252).overflow = false
    rw [c3p252_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_252).overflow = false
    rw [c3p252_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_252).overflow = false
    rw [c3p252_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_252).overflow = false
    rw [c3p252_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_252).overflow = false
    rw [c3p252_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_252).overflow = false
    rw [c3p252_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_252).overflow = false
    rw [c3p252_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_252).overflow = false
    rw [c3p252_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_252).overflow = false
    rw [c3p252_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_252).overflow = false
    rw [c3p252_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_252).overflow = false
    rw [c3p252_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_252).overflow = false
    rw [c3p252_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_252).overflow = false
    rw [c3p252_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_252).overflow = false
    rw [c3p252_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_252).overflow = false
    rw [c3p252_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_252).overflow = false
    rw [c3p252_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_252).overflow = false
    rw [c3p252_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_252).overflow = false
    rw [c3p252_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_252).overflow = false
    rw [c3p252_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_252).overflow = false
    rw [c3p252_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_252).overflow = false
    rw [c3p252_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_252).overflow = false
    rw [c3p252_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_252).overflow = false
    rw [c3p252_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_252).overflow = false
    rw [c3p252_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_252) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_252).overflow = false
    rw [c3p252_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 253. -/
def start_3_253 : Level := canon clock3 253

checkpoints c3p253 := sched3 from start_3_253

theorem period_3_253 : Period clock3 253 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_253 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p253_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_253).overflow = false
    rw [c3p253_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_253).overflow = false
    rw [c3p253_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_253).overflow = false
    rw [c3p253_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_253).overflow = false
    rw [c3p253_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_253).overflow = false
    rw [c3p253_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_253).overflow = false
    rw [c3p253_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_253).overflow = false
    rw [c3p253_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_253).overflow = false
    rw [c3p253_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_253).overflow = false
    rw [c3p253_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_253).overflow = false
    rw [c3p253_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_253).overflow = false
    rw [c3p253_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_253).overflow = false
    rw [c3p253_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_253).overflow = false
    rw [c3p253_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_253).overflow = false
    rw [c3p253_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_253).overflow = false
    rw [c3p253_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_253).overflow = false
    rw [c3p253_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_253).overflow = false
    rw [c3p253_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_253).overflow = false
    rw [c3p253_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_253).overflow = false
    rw [c3p253_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_253).overflow = false
    rw [c3p253_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_253).overflow = false
    rw [c3p253_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_253).overflow = false
    rw [c3p253_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_253).overflow = false
    rw [c3p253_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_253).overflow = false
    rw [c3p253_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_253).overflow = false
    rw [c3p253_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_253).overflow = false
    rw [c3p253_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_253).overflow = false
    rw [c3p253_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_253).overflow = false
    rw [c3p253_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_253).overflow = false
    rw [c3p253_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_253).overflow = false
    rw [c3p253_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_253).overflow = false
    rw [c3p253_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_253).overflow = false
    rw [c3p253_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_253).overflow = false
    rw [c3p253_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_253).overflow = false
    rw [c3p253_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_253) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_253).overflow = false
    rw [c3p253_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 254. -/
def start_3_254 : Level := canon clock3 254

checkpoints c3p254 := sched3 from start_3_254

theorem period_3_254 : Period clock3 254 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_254 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p254_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_254).overflow = false
    rw [c3p254_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_254).overflow = false
    rw [c3p254_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_254).overflow = false
    rw [c3p254_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_254).overflow = false
    rw [c3p254_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_254).overflow = false
    rw [c3p254_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_254).overflow = false
    rw [c3p254_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_254).overflow = false
    rw [c3p254_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_254).overflow = false
    rw [c3p254_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_254).overflow = false
    rw [c3p254_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_254).overflow = false
    rw [c3p254_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_254).overflow = false
    rw [c3p254_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_254).overflow = false
    rw [c3p254_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_254).overflow = false
    rw [c3p254_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_254).overflow = false
    rw [c3p254_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_254).overflow = false
    rw [c3p254_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_254).overflow = false
    rw [c3p254_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_254).overflow = false
    rw [c3p254_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_254).overflow = false
    rw [c3p254_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_254).overflow = false
    rw [c3p254_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_254).overflow = false
    rw [c3p254_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_254).overflow = false
    rw [c3p254_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_254).overflow = false
    rw [c3p254_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_254).overflow = false
    rw [c3p254_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_254).overflow = false
    rw [c3p254_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_254).overflow = false
    rw [c3p254_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_254).overflow = false
    rw [c3p254_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_254).overflow = false
    rw [c3p254_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_254).overflow = false
    rw [c3p254_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_254).overflow = false
    rw [c3p254_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_254).overflow = false
    rw [c3p254_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_254).overflow = false
    rw [c3p254_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_254).overflow = false
    rw [c3p254_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_254).overflow = false
    rw [c3p254_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_254).overflow = false
    rw [c3p254_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_254) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_254).overflow = false
    rw [c3p254_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 255. -/
def start_3_255 : Level := canon clock3 255

checkpoints c3p255 := sched3 from start_3_255

theorem period_3_255 : Period clock3 255 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_255 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p255_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_255).overflow = false
    rw [c3p255_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_255).overflow = false
    rw [c3p255_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_255).overflow = false
    rw [c3p255_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_255).overflow = false
    rw [c3p255_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_255).overflow = false
    rw [c3p255_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_255).overflow = false
    rw [c3p255_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_255).overflow = false
    rw [c3p255_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_255).overflow = false
    rw [c3p255_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_255).overflow = false
    rw [c3p255_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_255).overflow = false
    rw [c3p255_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_255).overflow = false
    rw [c3p255_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_255).overflow = false
    rw [c3p255_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_255).overflow = false
    rw [c3p255_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_255).overflow = false
    rw [c3p255_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_255).overflow = false
    rw [c3p255_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_255).overflow = false
    rw [c3p255_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_255).overflow = false
    rw [c3p255_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_255).overflow = false
    rw [c3p255_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_255).overflow = false
    rw [c3p255_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_255).overflow = false
    rw [c3p255_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_255).overflow = false
    rw [c3p255_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_255).overflow = false
    rw [c3p255_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_255).overflow = false
    rw [c3p255_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_255).overflow = false
    rw [c3p255_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_255).overflow = false
    rw [c3p255_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_255).overflow = false
    rw [c3p255_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_255).overflow = false
    rw [c3p255_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_255).overflow = false
    rw [c3p255_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_255).overflow = false
    rw [c3p255_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_255).overflow = false
    rw [c3p255_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_255).overflow = false
    rw [c3p255_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_255).overflow = false
    rw [c3p255_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_255).overflow = false
    rw [c3p255_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_255).overflow = false
    rw [c3p255_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_255) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_255).overflow = false
    rw [c3p255_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 256. -/
def start_3_256 : Level := canon clock3 256

checkpoints c3p256 := sched3 from start_3_256

theorem period_3_256 : Period clock3 256 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_256 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p256_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_256).overflow = false
    rw [c3p256_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_256).overflow = false
    rw [c3p256_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_256).overflow = false
    rw [c3p256_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_256).overflow = false
    rw [c3p256_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_256).overflow = false
    rw [c3p256_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_256).overflow = false
    rw [c3p256_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_256).overflow = false
    rw [c3p256_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_256).overflow = false
    rw [c3p256_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_256).overflow = false
    rw [c3p256_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_256).overflow = false
    rw [c3p256_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_256).overflow = false
    rw [c3p256_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_256).overflow = false
    rw [c3p256_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_256).overflow = false
    rw [c3p256_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_256).overflow = false
    rw [c3p256_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_256).overflow = false
    rw [c3p256_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_256).overflow = false
    rw [c3p256_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_256).overflow = false
    rw [c3p256_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_256).overflow = false
    rw [c3p256_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_256).overflow = false
    rw [c3p256_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_256).overflow = false
    rw [c3p256_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_256).overflow = false
    rw [c3p256_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_256).overflow = false
    rw [c3p256_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_256).overflow = false
    rw [c3p256_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_256).overflow = false
    rw [c3p256_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_256).overflow = false
    rw [c3p256_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_256).overflow = false
    rw [c3p256_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_256).overflow = false
    rw [c3p256_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_256).overflow = false
    rw [c3p256_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_256).overflow = false
    rw [c3p256_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_256).overflow = false
    rw [c3p256_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_256).overflow = false
    rw [c3p256_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_256).overflow = false
    rw [c3p256_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_256).overflow = false
    rw [c3p256_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_256).overflow = false
    rw [c3p256_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_256) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_256).overflow = false
    rw [c3p256_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 257. -/
def start_3_257 : Level := canon clock3 257

checkpoints c3p257 := sched3 from start_3_257

theorem period_3_257 : Period clock3 257 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_257 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p257_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_257).overflow = false
    rw [c3p257_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_257).overflow = false
    rw [c3p257_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_257).overflow = false
    rw [c3p257_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_257).overflow = false
    rw [c3p257_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_257).overflow = false
    rw [c3p257_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_257).overflow = false
    rw [c3p257_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_257).overflow = false
    rw [c3p257_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_257).overflow = false
    rw [c3p257_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_257).overflow = false
    rw [c3p257_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_257).overflow = false
    rw [c3p257_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_257).overflow = false
    rw [c3p257_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_257).overflow = false
    rw [c3p257_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_257).overflow = false
    rw [c3p257_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_257).overflow = false
    rw [c3p257_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_257).overflow = false
    rw [c3p257_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_257).overflow = false
    rw [c3p257_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_257).overflow = false
    rw [c3p257_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_257).overflow = false
    rw [c3p257_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_257).overflow = false
    rw [c3p257_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_257).overflow = false
    rw [c3p257_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_257).overflow = false
    rw [c3p257_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_257).overflow = false
    rw [c3p257_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_257).overflow = false
    rw [c3p257_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_257).overflow = false
    rw [c3p257_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_257).overflow = false
    rw [c3p257_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_257).overflow = false
    rw [c3p257_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_257).overflow = false
    rw [c3p257_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_257).overflow = false
    rw [c3p257_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_257).overflow = false
    rw [c3p257_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_257).overflow = false
    rw [c3p257_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_257).overflow = false
    rw [c3p257_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_257).overflow = false
    rw [c3p257_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_257).overflow = false
    rw [c3p257_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_257).overflow = false
    rw [c3p257_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_257) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_257).overflow = false
    rw [c3p257_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 258. -/
def start_3_258 : Level := canon clock3 258

checkpoints c3p258 := sched3 from start_3_258

theorem period_3_258 : Period clock3 258 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_258 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p258_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_258).overflow = false
    rw [c3p258_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_258).overflow = false
    rw [c3p258_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_258).overflow = false
    rw [c3p258_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_258).overflow = false
    rw [c3p258_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_258).overflow = false
    rw [c3p258_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_258).overflow = false
    rw [c3p258_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_258).overflow = false
    rw [c3p258_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_258).overflow = false
    rw [c3p258_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_258).overflow = false
    rw [c3p258_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_258).overflow = false
    rw [c3p258_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_258).overflow = false
    rw [c3p258_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_258).overflow = false
    rw [c3p258_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_258).overflow = false
    rw [c3p258_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_258).overflow = false
    rw [c3p258_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_258).overflow = false
    rw [c3p258_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_258).overflow = false
    rw [c3p258_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_258).overflow = false
    rw [c3p258_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_258).overflow = false
    rw [c3p258_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_258).overflow = false
    rw [c3p258_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_258).overflow = false
    rw [c3p258_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_258).overflow = false
    rw [c3p258_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_258).overflow = false
    rw [c3p258_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_258).overflow = false
    rw [c3p258_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_258).overflow = false
    rw [c3p258_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_258).overflow = false
    rw [c3p258_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_258).overflow = false
    rw [c3p258_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_258).overflow = false
    rw [c3p258_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_258).overflow = false
    rw [c3p258_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_258).overflow = false
    rw [c3p258_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_258).overflow = false
    rw [c3p258_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_258).overflow = false
    rw [c3p258_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_258).overflow = false
    rw [c3p258_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_258).overflow = false
    rw [c3p258_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_258).overflow = false
    rw [c3p258_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_258) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_258).overflow = false
    rw [c3p258_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 259. -/
def start_3_259 : Level := canon clock3 259

checkpoints c3p259 := sched3 from start_3_259

theorem period_3_259 : Period clock3 259 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_259 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p259_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_259).overflow = false
    rw [c3p259_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_259).overflow = false
    rw [c3p259_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_259).overflow = false
    rw [c3p259_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_259).overflow = false
    rw [c3p259_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_259).overflow = false
    rw [c3p259_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_259).overflow = false
    rw [c3p259_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_259).overflow = false
    rw [c3p259_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_259).overflow = false
    rw [c3p259_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_259).overflow = false
    rw [c3p259_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_259).overflow = false
    rw [c3p259_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_259).overflow = false
    rw [c3p259_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_259).overflow = false
    rw [c3p259_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_259).overflow = false
    rw [c3p259_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_259).overflow = false
    rw [c3p259_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_259).overflow = false
    rw [c3p259_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_259).overflow = false
    rw [c3p259_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_259).overflow = false
    rw [c3p259_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_259).overflow = false
    rw [c3p259_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_259).overflow = false
    rw [c3p259_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_259).overflow = false
    rw [c3p259_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_259).overflow = false
    rw [c3p259_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_259).overflow = false
    rw [c3p259_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_259).overflow = false
    rw [c3p259_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_259).overflow = false
    rw [c3p259_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_259).overflow = false
    rw [c3p259_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_259).overflow = false
    rw [c3p259_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_259).overflow = false
    rw [c3p259_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_259).overflow = false
    rw [c3p259_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_259).overflow = false
    rw [c3p259_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_259).overflow = false
    rw [c3p259_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_259).overflow = false
    rw [c3p259_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_259).overflow = false
    rw [c3p259_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_259).overflow = false
    rw [c3p259_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_259).overflow = false
    rw [c3p259_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_259) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_259).overflow = false
    rw [c3p259_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 260. -/
def start_3_260 : Level := canon clock3 260

checkpoints c3p260 := sched3 from start_3_260

theorem period_3_260 : Period clock3 260 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_260 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p260_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_260).overflow = false
    rw [c3p260_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_260).overflow = false
    rw [c3p260_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_260).overflow = false
    rw [c3p260_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_260).overflow = false
    rw [c3p260_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_260).overflow = false
    rw [c3p260_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_260).overflow = false
    rw [c3p260_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_260).overflow = false
    rw [c3p260_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_260).overflow = false
    rw [c3p260_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_260).overflow = false
    rw [c3p260_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_260).overflow = false
    rw [c3p260_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_260).overflow = false
    rw [c3p260_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_260).overflow = false
    rw [c3p260_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_260).overflow = false
    rw [c3p260_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_260).overflow = false
    rw [c3p260_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_260).overflow = false
    rw [c3p260_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_260).overflow = false
    rw [c3p260_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_260).overflow = false
    rw [c3p260_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_260).overflow = false
    rw [c3p260_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_260).overflow = false
    rw [c3p260_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_260).overflow = false
    rw [c3p260_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_260).overflow = false
    rw [c3p260_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_260).overflow = false
    rw [c3p260_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_260).overflow = false
    rw [c3p260_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_260).overflow = false
    rw [c3p260_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_260).overflow = false
    rw [c3p260_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_260).overflow = false
    rw [c3p260_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_260).overflow = false
    rw [c3p260_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_260).overflow = false
    rw [c3p260_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_260).overflow = false
    rw [c3p260_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_260).overflow = false
    rw [c3p260_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_260).overflow = false
    rw [c3p260_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_260).overflow = false
    rw [c3p260_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_260).overflow = false
    rw [c3p260_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_260).overflow = false
    rw [c3p260_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_260) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_260).overflow = false
    rw [c3p260_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 261. -/
def start_3_261 : Level := canon clock3 261

checkpoints c3p261 := sched3 from start_3_261

theorem period_3_261 : Period clock3 261 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_261 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p261_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_261).overflow = false
    rw [c3p261_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_261).overflow = false
    rw [c3p261_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_261).overflow = false
    rw [c3p261_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_261).overflow = false
    rw [c3p261_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_261).overflow = false
    rw [c3p261_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_261).overflow = false
    rw [c3p261_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_261).overflow = false
    rw [c3p261_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_261).overflow = false
    rw [c3p261_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_261).overflow = false
    rw [c3p261_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_261).overflow = false
    rw [c3p261_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_261).overflow = false
    rw [c3p261_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_261).overflow = false
    rw [c3p261_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_261).overflow = false
    rw [c3p261_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_261).overflow = false
    rw [c3p261_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_261).overflow = false
    rw [c3p261_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_261).overflow = false
    rw [c3p261_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_261).overflow = false
    rw [c3p261_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_261).overflow = false
    rw [c3p261_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_261).overflow = false
    rw [c3p261_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_261).overflow = false
    rw [c3p261_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_261).overflow = false
    rw [c3p261_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_261).overflow = false
    rw [c3p261_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_261).overflow = false
    rw [c3p261_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_261).overflow = false
    rw [c3p261_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_261).overflow = false
    rw [c3p261_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_261).overflow = false
    rw [c3p261_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_261).overflow = false
    rw [c3p261_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_261).overflow = false
    rw [c3p261_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_261).overflow = false
    rw [c3p261_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_261).overflow = false
    rw [c3p261_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_261).overflow = false
    rw [c3p261_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_261).overflow = false
    rw [c3p261_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_261).overflow = false
    rw [c3p261_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_261).overflow = false
    rw [c3p261_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_261) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_261).overflow = false
    rw [c3p261_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 262. -/
def start_3_262 : Level := canon clock3 262

checkpoints c3p262 := sched3 from start_3_262

theorem period_3_262 : Period clock3 262 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_262 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p262_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_262).overflow = false
    rw [c3p262_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_262).overflow = false
    rw [c3p262_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_262).overflow = false
    rw [c3p262_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_262).overflow = false
    rw [c3p262_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_262).overflow = false
    rw [c3p262_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_262).overflow = false
    rw [c3p262_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_262).overflow = false
    rw [c3p262_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_262).overflow = false
    rw [c3p262_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_262).overflow = false
    rw [c3p262_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_262).overflow = false
    rw [c3p262_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_262).overflow = false
    rw [c3p262_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_262).overflow = false
    rw [c3p262_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_262).overflow = false
    rw [c3p262_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_262).overflow = false
    rw [c3p262_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_262).overflow = false
    rw [c3p262_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_262).overflow = false
    rw [c3p262_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_262).overflow = false
    rw [c3p262_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_262).overflow = false
    rw [c3p262_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_262).overflow = false
    rw [c3p262_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_262).overflow = false
    rw [c3p262_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_262).overflow = false
    rw [c3p262_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_262).overflow = false
    rw [c3p262_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_262).overflow = false
    rw [c3p262_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_262).overflow = false
    rw [c3p262_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_262).overflow = false
    rw [c3p262_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_262).overflow = false
    rw [c3p262_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_262).overflow = false
    rw [c3p262_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_262).overflow = false
    rw [c3p262_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_262).overflow = false
    rw [c3p262_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_262).overflow = false
    rw [c3p262_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_262).overflow = false
    rw [c3p262_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_262).overflow = false
    rw [c3p262_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_262).overflow = false
    rw [c3p262_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_262).overflow = false
    rw [c3p262_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_262) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_262).overflow = false
    rw [c3p262_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 263. -/
def start_3_263 : Level := canon clock3 263

checkpoints c3p263 := sched3 from start_3_263

theorem period_3_263 : Period clock3 263 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_263 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p263_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_263).overflow = false
    rw [c3p263_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_263).overflow = false
    rw [c3p263_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_263).overflow = false
    rw [c3p263_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_263).overflow = false
    rw [c3p263_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_263).overflow = false
    rw [c3p263_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_263).overflow = false
    rw [c3p263_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_263).overflow = false
    rw [c3p263_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_263).overflow = false
    rw [c3p263_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_263).overflow = false
    rw [c3p263_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_263).overflow = false
    rw [c3p263_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_263).overflow = false
    rw [c3p263_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_263).overflow = false
    rw [c3p263_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_263).overflow = false
    rw [c3p263_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_263).overflow = false
    rw [c3p263_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_263).overflow = false
    rw [c3p263_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_263).overflow = false
    rw [c3p263_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_263).overflow = false
    rw [c3p263_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_263).overflow = false
    rw [c3p263_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_263).overflow = false
    rw [c3p263_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_263).overflow = false
    rw [c3p263_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_263).overflow = false
    rw [c3p263_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_263).overflow = false
    rw [c3p263_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_263).overflow = false
    rw [c3p263_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_263).overflow = false
    rw [c3p263_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_263).overflow = false
    rw [c3p263_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_263).overflow = false
    rw [c3p263_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_263).overflow = false
    rw [c3p263_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_263).overflow = false
    rw [c3p263_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_263).overflow = false
    rw [c3p263_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_263).overflow = false
    rw [c3p263_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_263).overflow = false
    rw [c3p263_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_263).overflow = false
    rw [c3p263_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_263).overflow = false
    rw [c3p263_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_263).overflow = false
    rw [c3p263_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_263) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_263).overflow = false
    rw [c3p263_run_35]
    circuit_decide

theorem periods_3_252 (j : ℕ) (h1 : 252 ≤ j) (h2 : j < 264) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_252, period_3_253, period_3_254, period_3_255, period_3_256, period_3_257,
    period_3_258, period_3_259, period_3_260, period_3_261, period_3_262, period_3_263]

assert_standard_axioms periods_3_252

end Redstone.Exhaustive.HopperClock
