import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `24 ≤ j < 36` (`periods_3_24`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 24. -/
def start_3_24 : Level := canon clock3 24

checkpoints c3p24 := sched3 from start_3_24

theorem period_3_24 : Period clock3 24 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_24 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p24_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_24).overflow = false
    rw [c3p24_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_24).overflow = false
    rw [c3p24_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_24).overflow = false
    rw [c3p24_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_24).overflow = false
    rw [c3p24_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_24).overflow = false
    rw [c3p24_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_24).overflow = false
    rw [c3p24_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_24).overflow = false
    rw [c3p24_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_24).overflow = false
    rw [c3p24_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_24).overflow = false
    rw [c3p24_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_24).overflow = false
    rw [c3p24_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_24).overflow = false
    rw [c3p24_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_24).overflow = false
    rw [c3p24_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_24).overflow = false
    rw [c3p24_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_24).overflow = false
    rw [c3p24_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_24).overflow = false
    rw [c3p24_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_24).overflow = false
    rw [c3p24_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_24).overflow = false
    rw [c3p24_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_24).overflow = false
    rw [c3p24_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_24).overflow = false
    rw [c3p24_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_24).overflow = false
    rw [c3p24_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_24).overflow = false
    rw [c3p24_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_24).overflow = false
    rw [c3p24_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_24).overflow = false
    rw [c3p24_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_24).overflow = false
    rw [c3p24_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_24).overflow = false
    rw [c3p24_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_24).overflow = false
    rw [c3p24_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_24).overflow = false
    rw [c3p24_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_24).overflow = false
    rw [c3p24_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_24).overflow = false
    rw [c3p24_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_24).overflow = false
    rw [c3p24_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_24).overflow = false
    rw [c3p24_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_24).overflow = false
    rw [c3p24_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_24).overflow = false
    rw [c3p24_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_24).overflow = false
    rw [c3p24_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_24) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_24).overflow = false
    rw [c3p24_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 25. -/
def start_3_25 : Level := canon clock3 25

checkpoints c3p25 := sched3 from start_3_25

theorem period_3_25 : Period clock3 25 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_25 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p25_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_25).overflow = false
    rw [c3p25_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_25).overflow = false
    rw [c3p25_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_25).overflow = false
    rw [c3p25_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_25).overflow = false
    rw [c3p25_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_25).overflow = false
    rw [c3p25_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_25).overflow = false
    rw [c3p25_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_25).overflow = false
    rw [c3p25_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_25).overflow = false
    rw [c3p25_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_25).overflow = false
    rw [c3p25_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_25).overflow = false
    rw [c3p25_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_25).overflow = false
    rw [c3p25_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_25).overflow = false
    rw [c3p25_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_25).overflow = false
    rw [c3p25_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_25).overflow = false
    rw [c3p25_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_25).overflow = false
    rw [c3p25_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_25).overflow = false
    rw [c3p25_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_25).overflow = false
    rw [c3p25_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_25).overflow = false
    rw [c3p25_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_25).overflow = false
    rw [c3p25_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_25).overflow = false
    rw [c3p25_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_25).overflow = false
    rw [c3p25_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_25).overflow = false
    rw [c3p25_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_25).overflow = false
    rw [c3p25_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_25).overflow = false
    rw [c3p25_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_25).overflow = false
    rw [c3p25_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_25).overflow = false
    rw [c3p25_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_25).overflow = false
    rw [c3p25_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_25).overflow = false
    rw [c3p25_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_25).overflow = false
    rw [c3p25_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_25).overflow = false
    rw [c3p25_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_25).overflow = false
    rw [c3p25_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_25).overflow = false
    rw [c3p25_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_25).overflow = false
    rw [c3p25_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_25).overflow = false
    rw [c3p25_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_25) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_25).overflow = false
    rw [c3p25_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 26. -/
def start_3_26 : Level := canon clock3 26

checkpoints c3p26 := sched3 from start_3_26

theorem period_3_26 : Period clock3 26 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_26 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p26_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_26).overflow = false
    rw [c3p26_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_26).overflow = false
    rw [c3p26_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_26).overflow = false
    rw [c3p26_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_26).overflow = false
    rw [c3p26_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_26).overflow = false
    rw [c3p26_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_26).overflow = false
    rw [c3p26_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_26).overflow = false
    rw [c3p26_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_26).overflow = false
    rw [c3p26_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_26).overflow = false
    rw [c3p26_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_26).overflow = false
    rw [c3p26_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_26).overflow = false
    rw [c3p26_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_26).overflow = false
    rw [c3p26_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_26).overflow = false
    rw [c3p26_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_26).overflow = false
    rw [c3p26_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_26).overflow = false
    rw [c3p26_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_26).overflow = false
    rw [c3p26_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_26).overflow = false
    rw [c3p26_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_26).overflow = false
    rw [c3p26_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_26).overflow = false
    rw [c3p26_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_26).overflow = false
    rw [c3p26_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_26).overflow = false
    rw [c3p26_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_26).overflow = false
    rw [c3p26_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_26).overflow = false
    rw [c3p26_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_26).overflow = false
    rw [c3p26_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_26).overflow = false
    rw [c3p26_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_26).overflow = false
    rw [c3p26_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_26).overflow = false
    rw [c3p26_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_26).overflow = false
    rw [c3p26_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_26).overflow = false
    rw [c3p26_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_26).overflow = false
    rw [c3p26_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_26).overflow = false
    rw [c3p26_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_26).overflow = false
    rw [c3p26_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_26).overflow = false
    rw [c3p26_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_26).overflow = false
    rw [c3p26_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_26) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_26).overflow = false
    rw [c3p26_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 27. -/
def start_3_27 : Level := canon clock3 27

checkpoints c3p27 := sched3 from start_3_27

theorem period_3_27 : Period clock3 27 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_27 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p27_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_27).overflow = false
    rw [c3p27_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_27).overflow = false
    rw [c3p27_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_27).overflow = false
    rw [c3p27_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_27).overflow = false
    rw [c3p27_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_27).overflow = false
    rw [c3p27_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_27).overflow = false
    rw [c3p27_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_27).overflow = false
    rw [c3p27_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_27).overflow = false
    rw [c3p27_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_27).overflow = false
    rw [c3p27_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_27).overflow = false
    rw [c3p27_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_27).overflow = false
    rw [c3p27_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_27).overflow = false
    rw [c3p27_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_27).overflow = false
    rw [c3p27_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_27).overflow = false
    rw [c3p27_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_27).overflow = false
    rw [c3p27_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_27).overflow = false
    rw [c3p27_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_27).overflow = false
    rw [c3p27_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_27).overflow = false
    rw [c3p27_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_27).overflow = false
    rw [c3p27_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_27).overflow = false
    rw [c3p27_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_27).overflow = false
    rw [c3p27_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_27).overflow = false
    rw [c3p27_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_27).overflow = false
    rw [c3p27_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_27).overflow = false
    rw [c3p27_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_27).overflow = false
    rw [c3p27_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_27).overflow = false
    rw [c3p27_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_27).overflow = false
    rw [c3p27_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_27).overflow = false
    rw [c3p27_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_27).overflow = false
    rw [c3p27_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_27).overflow = false
    rw [c3p27_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_27).overflow = false
    rw [c3p27_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_27).overflow = false
    rw [c3p27_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_27).overflow = false
    rw [c3p27_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_27).overflow = false
    rw [c3p27_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_27) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_27).overflow = false
    rw [c3p27_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 28. -/
def start_3_28 : Level := canon clock3 28

checkpoints c3p28 := sched3 from start_3_28

theorem period_3_28 : Period clock3 28 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_28 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p28_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_28).overflow = false
    rw [c3p28_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_28).overflow = false
    rw [c3p28_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_28).overflow = false
    rw [c3p28_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_28).overflow = false
    rw [c3p28_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_28).overflow = false
    rw [c3p28_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_28).overflow = false
    rw [c3p28_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_28).overflow = false
    rw [c3p28_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_28).overflow = false
    rw [c3p28_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_28).overflow = false
    rw [c3p28_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_28).overflow = false
    rw [c3p28_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_28).overflow = false
    rw [c3p28_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_28).overflow = false
    rw [c3p28_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_28).overflow = false
    rw [c3p28_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_28).overflow = false
    rw [c3p28_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_28).overflow = false
    rw [c3p28_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_28).overflow = false
    rw [c3p28_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_28).overflow = false
    rw [c3p28_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_28).overflow = false
    rw [c3p28_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_28).overflow = false
    rw [c3p28_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_28).overflow = false
    rw [c3p28_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_28).overflow = false
    rw [c3p28_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_28).overflow = false
    rw [c3p28_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_28).overflow = false
    rw [c3p28_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_28).overflow = false
    rw [c3p28_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_28).overflow = false
    rw [c3p28_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_28).overflow = false
    rw [c3p28_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_28).overflow = false
    rw [c3p28_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_28).overflow = false
    rw [c3p28_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_28).overflow = false
    rw [c3p28_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_28).overflow = false
    rw [c3p28_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_28).overflow = false
    rw [c3p28_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_28).overflow = false
    rw [c3p28_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_28).overflow = false
    rw [c3p28_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_28).overflow = false
    rw [c3p28_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_28) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_28).overflow = false
    rw [c3p28_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 29. -/
def start_3_29 : Level := canon clock3 29

checkpoints c3p29 := sched3 from start_3_29

theorem period_3_29 : Period clock3 29 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_29 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p29_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_29).overflow = false
    rw [c3p29_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_29).overflow = false
    rw [c3p29_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_29).overflow = false
    rw [c3p29_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_29).overflow = false
    rw [c3p29_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_29).overflow = false
    rw [c3p29_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_29).overflow = false
    rw [c3p29_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_29).overflow = false
    rw [c3p29_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_29).overflow = false
    rw [c3p29_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_29).overflow = false
    rw [c3p29_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_29).overflow = false
    rw [c3p29_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_29).overflow = false
    rw [c3p29_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_29).overflow = false
    rw [c3p29_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_29).overflow = false
    rw [c3p29_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_29).overflow = false
    rw [c3p29_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_29).overflow = false
    rw [c3p29_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_29).overflow = false
    rw [c3p29_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_29).overflow = false
    rw [c3p29_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_29).overflow = false
    rw [c3p29_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_29).overflow = false
    rw [c3p29_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_29).overflow = false
    rw [c3p29_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_29).overflow = false
    rw [c3p29_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_29).overflow = false
    rw [c3p29_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_29).overflow = false
    rw [c3p29_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_29).overflow = false
    rw [c3p29_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_29).overflow = false
    rw [c3p29_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_29).overflow = false
    rw [c3p29_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_29).overflow = false
    rw [c3p29_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_29).overflow = false
    rw [c3p29_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_29).overflow = false
    rw [c3p29_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_29).overflow = false
    rw [c3p29_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_29).overflow = false
    rw [c3p29_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_29).overflow = false
    rw [c3p29_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_29).overflow = false
    rw [c3p29_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_29).overflow = false
    rw [c3p29_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_29) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_29).overflow = false
    rw [c3p29_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 30. -/
def start_3_30 : Level := canon clock3 30

checkpoints c3p30 := sched3 from start_3_30

theorem period_3_30 : Period clock3 30 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_30 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p30_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_30).overflow = false
    rw [c3p30_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_30).overflow = false
    rw [c3p30_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_30).overflow = false
    rw [c3p30_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_30).overflow = false
    rw [c3p30_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_30).overflow = false
    rw [c3p30_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_30).overflow = false
    rw [c3p30_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_30).overflow = false
    rw [c3p30_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_30).overflow = false
    rw [c3p30_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_30).overflow = false
    rw [c3p30_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_30).overflow = false
    rw [c3p30_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_30).overflow = false
    rw [c3p30_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_30).overflow = false
    rw [c3p30_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_30).overflow = false
    rw [c3p30_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_30).overflow = false
    rw [c3p30_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_30).overflow = false
    rw [c3p30_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_30).overflow = false
    rw [c3p30_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_30).overflow = false
    rw [c3p30_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_30).overflow = false
    rw [c3p30_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_30).overflow = false
    rw [c3p30_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_30).overflow = false
    rw [c3p30_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_30).overflow = false
    rw [c3p30_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_30).overflow = false
    rw [c3p30_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_30).overflow = false
    rw [c3p30_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_30).overflow = false
    rw [c3p30_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_30).overflow = false
    rw [c3p30_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_30).overflow = false
    rw [c3p30_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_30).overflow = false
    rw [c3p30_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_30).overflow = false
    rw [c3p30_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_30).overflow = false
    rw [c3p30_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_30).overflow = false
    rw [c3p30_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_30).overflow = false
    rw [c3p30_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_30).overflow = false
    rw [c3p30_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_30).overflow = false
    rw [c3p30_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_30).overflow = false
    rw [c3p30_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_30) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_30).overflow = false
    rw [c3p30_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 31. -/
def start_3_31 : Level := canon clock3 31

checkpoints c3p31 := sched3 from start_3_31

theorem period_3_31 : Period clock3 31 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_31 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p31_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_31).overflow = false
    rw [c3p31_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_31).overflow = false
    rw [c3p31_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_31).overflow = false
    rw [c3p31_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_31).overflow = false
    rw [c3p31_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_31).overflow = false
    rw [c3p31_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_31).overflow = false
    rw [c3p31_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_31).overflow = false
    rw [c3p31_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_31).overflow = false
    rw [c3p31_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_31).overflow = false
    rw [c3p31_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_31).overflow = false
    rw [c3p31_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_31).overflow = false
    rw [c3p31_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_31).overflow = false
    rw [c3p31_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_31).overflow = false
    rw [c3p31_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_31).overflow = false
    rw [c3p31_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_31).overflow = false
    rw [c3p31_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_31).overflow = false
    rw [c3p31_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_31).overflow = false
    rw [c3p31_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_31).overflow = false
    rw [c3p31_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_31).overflow = false
    rw [c3p31_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_31).overflow = false
    rw [c3p31_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_31).overflow = false
    rw [c3p31_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_31).overflow = false
    rw [c3p31_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_31).overflow = false
    rw [c3p31_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_31).overflow = false
    rw [c3p31_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_31).overflow = false
    rw [c3p31_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_31).overflow = false
    rw [c3p31_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_31).overflow = false
    rw [c3p31_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_31).overflow = false
    rw [c3p31_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_31).overflow = false
    rw [c3p31_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_31).overflow = false
    rw [c3p31_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_31).overflow = false
    rw [c3p31_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_31).overflow = false
    rw [c3p31_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_31).overflow = false
    rw [c3p31_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_31).overflow = false
    rw [c3p31_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_31) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_31).overflow = false
    rw [c3p31_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 32. -/
def start_3_32 : Level := canon clock3 32

checkpoints c3p32 := sched3 from start_3_32

theorem period_3_32 : Period clock3 32 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_32 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p32_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_32).overflow = false
    rw [c3p32_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_32).overflow = false
    rw [c3p32_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_32).overflow = false
    rw [c3p32_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_32).overflow = false
    rw [c3p32_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_32).overflow = false
    rw [c3p32_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_32).overflow = false
    rw [c3p32_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_32).overflow = false
    rw [c3p32_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_32).overflow = false
    rw [c3p32_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_32).overflow = false
    rw [c3p32_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_32).overflow = false
    rw [c3p32_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_32).overflow = false
    rw [c3p32_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_32).overflow = false
    rw [c3p32_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_32).overflow = false
    rw [c3p32_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_32).overflow = false
    rw [c3p32_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_32).overflow = false
    rw [c3p32_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_32).overflow = false
    rw [c3p32_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_32).overflow = false
    rw [c3p32_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_32).overflow = false
    rw [c3p32_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_32).overflow = false
    rw [c3p32_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_32).overflow = false
    rw [c3p32_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_32).overflow = false
    rw [c3p32_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_32).overflow = false
    rw [c3p32_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_32).overflow = false
    rw [c3p32_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_32).overflow = false
    rw [c3p32_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_32).overflow = false
    rw [c3p32_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_32).overflow = false
    rw [c3p32_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_32).overflow = false
    rw [c3p32_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_32).overflow = false
    rw [c3p32_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_32).overflow = false
    rw [c3p32_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_32).overflow = false
    rw [c3p32_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_32).overflow = false
    rw [c3p32_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_32).overflow = false
    rw [c3p32_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_32).overflow = false
    rw [c3p32_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_32).overflow = false
    rw [c3p32_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_32) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_32).overflow = false
    rw [c3p32_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 33. -/
def start_3_33 : Level := canon clock3 33

checkpoints c3p33 := sched3 from start_3_33

theorem period_3_33 : Period clock3 33 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_33 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p33_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_33).overflow = false
    rw [c3p33_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_33).overflow = false
    rw [c3p33_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_33).overflow = false
    rw [c3p33_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_33).overflow = false
    rw [c3p33_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_33).overflow = false
    rw [c3p33_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_33).overflow = false
    rw [c3p33_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_33).overflow = false
    rw [c3p33_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_33).overflow = false
    rw [c3p33_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_33).overflow = false
    rw [c3p33_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_33).overflow = false
    rw [c3p33_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_33).overflow = false
    rw [c3p33_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_33).overflow = false
    rw [c3p33_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_33).overflow = false
    rw [c3p33_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_33).overflow = false
    rw [c3p33_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_33).overflow = false
    rw [c3p33_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_33).overflow = false
    rw [c3p33_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_33).overflow = false
    rw [c3p33_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_33).overflow = false
    rw [c3p33_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_33).overflow = false
    rw [c3p33_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_33).overflow = false
    rw [c3p33_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_33).overflow = false
    rw [c3p33_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_33).overflow = false
    rw [c3p33_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_33).overflow = false
    rw [c3p33_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_33).overflow = false
    rw [c3p33_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_33).overflow = false
    rw [c3p33_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_33).overflow = false
    rw [c3p33_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_33).overflow = false
    rw [c3p33_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_33).overflow = false
    rw [c3p33_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_33).overflow = false
    rw [c3p33_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_33).overflow = false
    rw [c3p33_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_33).overflow = false
    rw [c3p33_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_33).overflow = false
    rw [c3p33_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_33).overflow = false
    rw [c3p33_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_33).overflow = false
    rw [c3p33_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_33) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_33).overflow = false
    rw [c3p33_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 34. -/
def start_3_34 : Level := canon clock3 34

checkpoints c3p34 := sched3 from start_3_34

theorem period_3_34 : Period clock3 34 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_34 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p34_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_34).overflow = false
    rw [c3p34_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_34).overflow = false
    rw [c3p34_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_34).overflow = false
    rw [c3p34_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_34).overflow = false
    rw [c3p34_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_34).overflow = false
    rw [c3p34_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_34).overflow = false
    rw [c3p34_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_34).overflow = false
    rw [c3p34_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_34).overflow = false
    rw [c3p34_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_34).overflow = false
    rw [c3p34_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_34).overflow = false
    rw [c3p34_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_34).overflow = false
    rw [c3p34_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_34).overflow = false
    rw [c3p34_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_34).overflow = false
    rw [c3p34_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_34).overflow = false
    rw [c3p34_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_34).overflow = false
    rw [c3p34_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_34).overflow = false
    rw [c3p34_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_34).overflow = false
    rw [c3p34_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_34).overflow = false
    rw [c3p34_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_34).overflow = false
    rw [c3p34_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_34).overflow = false
    rw [c3p34_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_34).overflow = false
    rw [c3p34_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_34).overflow = false
    rw [c3p34_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_34).overflow = false
    rw [c3p34_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_34).overflow = false
    rw [c3p34_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_34).overflow = false
    rw [c3p34_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_34).overflow = false
    rw [c3p34_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_34).overflow = false
    rw [c3p34_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_34).overflow = false
    rw [c3p34_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_34).overflow = false
    rw [c3p34_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_34).overflow = false
    rw [c3p34_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_34).overflow = false
    rw [c3p34_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_34).overflow = false
    rw [c3p34_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_34).overflow = false
    rw [c3p34_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_34).overflow = false
    rw [c3p34_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_34) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_34).overflow = false
    rw [c3p34_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 35. -/
def start_3_35 : Level := canon clock3 35

checkpoints c3p35 := sched3 from start_3_35

theorem period_3_35 : Period clock3 35 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_35 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p35_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_35).overflow = false
    rw [c3p35_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_35).overflow = false
    rw [c3p35_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_35).overflow = false
    rw [c3p35_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_35).overflow = false
    rw [c3p35_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_35).overflow = false
    rw [c3p35_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_35).overflow = false
    rw [c3p35_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_35).overflow = false
    rw [c3p35_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_35).overflow = false
    rw [c3p35_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_35).overflow = false
    rw [c3p35_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_35).overflow = false
    rw [c3p35_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_35).overflow = false
    rw [c3p35_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_35).overflow = false
    rw [c3p35_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_35).overflow = false
    rw [c3p35_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_35).overflow = false
    rw [c3p35_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_35).overflow = false
    rw [c3p35_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_35).overflow = false
    rw [c3p35_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_35).overflow = false
    rw [c3p35_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_35).overflow = false
    rw [c3p35_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_35).overflow = false
    rw [c3p35_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_35).overflow = false
    rw [c3p35_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_35).overflow = false
    rw [c3p35_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_35).overflow = false
    rw [c3p35_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_35).overflow = false
    rw [c3p35_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_35).overflow = false
    rw [c3p35_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_35).overflow = false
    rw [c3p35_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_35).overflow = false
    rw [c3p35_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_35).overflow = false
    rw [c3p35_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_35).overflow = false
    rw [c3p35_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_35).overflow = false
    rw [c3p35_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_35).overflow = false
    rw [c3p35_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_35).overflow = false
    rw [c3p35_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_35).overflow = false
    rw [c3p35_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_35).overflow = false
    rw [c3p35_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_35).overflow = false
    rw [c3p35_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_35) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_35).overflow = false
    rw [c3p35_run_35]
    circuit_decide

theorem periods_3_24 (j : ℕ) (h1 : 24 ≤ j) (h2 : j < 36) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_24, period_3_25, period_3_26, period_3_27, period_3_28, period_3_29, period_3_30,
    period_3_31, period_3_32, period_3_33, period_3_34, period_3_35]

assert_standard_axioms periods_3_24

end Redstone.Exhaustive.HopperClock
