import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `264 ≤ j < 276` (`periods_3_264`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 264. -/
def start_3_264 : Level := canon clock3 264

checkpoints c3p264 := sched3 from start_3_264

theorem period_3_264 : Period clock3 264 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_264 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p264_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_264).overflow = false
    rw [c3p264_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_264).overflow = false
    rw [c3p264_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_264).overflow = false
    rw [c3p264_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_264).overflow = false
    rw [c3p264_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_264).overflow = false
    rw [c3p264_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_264).overflow = false
    rw [c3p264_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_264).overflow = false
    rw [c3p264_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_264).overflow = false
    rw [c3p264_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_264).overflow = false
    rw [c3p264_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_264).overflow = false
    rw [c3p264_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_264).overflow = false
    rw [c3p264_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_264).overflow = false
    rw [c3p264_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_264).overflow = false
    rw [c3p264_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_264).overflow = false
    rw [c3p264_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_264).overflow = false
    rw [c3p264_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_264).overflow = false
    rw [c3p264_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_264).overflow = false
    rw [c3p264_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_264).overflow = false
    rw [c3p264_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_264).overflow = false
    rw [c3p264_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_264).overflow = false
    rw [c3p264_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_264).overflow = false
    rw [c3p264_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_264).overflow = false
    rw [c3p264_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_264).overflow = false
    rw [c3p264_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_264).overflow = false
    rw [c3p264_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_264).overflow = false
    rw [c3p264_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_264).overflow = false
    rw [c3p264_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_264).overflow = false
    rw [c3p264_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_264).overflow = false
    rw [c3p264_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_264).overflow = false
    rw [c3p264_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_264).overflow = false
    rw [c3p264_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_264).overflow = false
    rw [c3p264_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_264).overflow = false
    rw [c3p264_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_264).overflow = false
    rw [c3p264_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_264).overflow = false
    rw [c3p264_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_264) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_264).overflow = false
    rw [c3p264_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 265. -/
def start_3_265 : Level := canon clock3 265

checkpoints c3p265 := sched3 from start_3_265

theorem period_3_265 : Period clock3 265 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_265 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p265_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_265).overflow = false
    rw [c3p265_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_265).overflow = false
    rw [c3p265_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_265).overflow = false
    rw [c3p265_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_265).overflow = false
    rw [c3p265_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_265).overflow = false
    rw [c3p265_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_265).overflow = false
    rw [c3p265_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_265).overflow = false
    rw [c3p265_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_265).overflow = false
    rw [c3p265_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_265).overflow = false
    rw [c3p265_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_265).overflow = false
    rw [c3p265_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_265).overflow = false
    rw [c3p265_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_265).overflow = false
    rw [c3p265_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_265).overflow = false
    rw [c3p265_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_265).overflow = false
    rw [c3p265_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_265).overflow = false
    rw [c3p265_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_265).overflow = false
    rw [c3p265_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_265).overflow = false
    rw [c3p265_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_265).overflow = false
    rw [c3p265_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_265).overflow = false
    rw [c3p265_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_265).overflow = false
    rw [c3p265_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_265).overflow = false
    rw [c3p265_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_265).overflow = false
    rw [c3p265_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_265).overflow = false
    rw [c3p265_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_265).overflow = false
    rw [c3p265_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_265).overflow = false
    rw [c3p265_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_265).overflow = false
    rw [c3p265_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_265).overflow = false
    rw [c3p265_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_265).overflow = false
    rw [c3p265_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_265).overflow = false
    rw [c3p265_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_265).overflow = false
    rw [c3p265_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_265).overflow = false
    rw [c3p265_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_265).overflow = false
    rw [c3p265_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_265).overflow = false
    rw [c3p265_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_265).overflow = false
    rw [c3p265_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_265) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_265).overflow = false
    rw [c3p265_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 266. -/
def start_3_266 : Level := canon clock3 266

checkpoints c3p266 := sched3 from start_3_266

theorem period_3_266 : Period clock3 266 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_266 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p266_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_266).overflow = false
    rw [c3p266_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_266).overflow = false
    rw [c3p266_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_266).overflow = false
    rw [c3p266_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_266).overflow = false
    rw [c3p266_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_266).overflow = false
    rw [c3p266_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_266).overflow = false
    rw [c3p266_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_266).overflow = false
    rw [c3p266_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_266).overflow = false
    rw [c3p266_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_266).overflow = false
    rw [c3p266_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_266).overflow = false
    rw [c3p266_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_266).overflow = false
    rw [c3p266_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_266).overflow = false
    rw [c3p266_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_266).overflow = false
    rw [c3p266_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_266).overflow = false
    rw [c3p266_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_266).overflow = false
    rw [c3p266_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_266).overflow = false
    rw [c3p266_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_266).overflow = false
    rw [c3p266_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_266).overflow = false
    rw [c3p266_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_266).overflow = false
    rw [c3p266_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_266).overflow = false
    rw [c3p266_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_266).overflow = false
    rw [c3p266_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_266).overflow = false
    rw [c3p266_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_266).overflow = false
    rw [c3p266_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_266).overflow = false
    rw [c3p266_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_266).overflow = false
    rw [c3p266_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_266).overflow = false
    rw [c3p266_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_266).overflow = false
    rw [c3p266_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_266).overflow = false
    rw [c3p266_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_266).overflow = false
    rw [c3p266_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_266).overflow = false
    rw [c3p266_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_266).overflow = false
    rw [c3p266_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_266).overflow = false
    rw [c3p266_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_266).overflow = false
    rw [c3p266_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_266).overflow = false
    rw [c3p266_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_266) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_266).overflow = false
    rw [c3p266_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 267. -/
def start_3_267 : Level := canon clock3 267

checkpoints c3p267 := sched3 from start_3_267

theorem period_3_267 : Period clock3 267 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_267 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p267_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_267).overflow = false
    rw [c3p267_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_267).overflow = false
    rw [c3p267_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_267).overflow = false
    rw [c3p267_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_267).overflow = false
    rw [c3p267_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_267).overflow = false
    rw [c3p267_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_267).overflow = false
    rw [c3p267_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_267).overflow = false
    rw [c3p267_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_267).overflow = false
    rw [c3p267_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_267).overflow = false
    rw [c3p267_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_267).overflow = false
    rw [c3p267_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_267).overflow = false
    rw [c3p267_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_267).overflow = false
    rw [c3p267_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_267).overflow = false
    rw [c3p267_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_267).overflow = false
    rw [c3p267_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_267).overflow = false
    rw [c3p267_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_267).overflow = false
    rw [c3p267_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_267).overflow = false
    rw [c3p267_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_267).overflow = false
    rw [c3p267_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_267).overflow = false
    rw [c3p267_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_267).overflow = false
    rw [c3p267_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_267).overflow = false
    rw [c3p267_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_267).overflow = false
    rw [c3p267_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_267).overflow = false
    rw [c3p267_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_267).overflow = false
    rw [c3p267_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_267).overflow = false
    rw [c3p267_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_267).overflow = false
    rw [c3p267_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_267).overflow = false
    rw [c3p267_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_267).overflow = false
    rw [c3p267_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_267).overflow = false
    rw [c3p267_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_267).overflow = false
    rw [c3p267_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_267).overflow = false
    rw [c3p267_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_267).overflow = false
    rw [c3p267_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_267).overflow = false
    rw [c3p267_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_267).overflow = false
    rw [c3p267_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_267) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_267).overflow = false
    rw [c3p267_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 268. -/
def start_3_268 : Level := canon clock3 268

checkpoints c3p268 := sched3 from start_3_268

theorem period_3_268 : Period clock3 268 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_268 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p268_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_268).overflow = false
    rw [c3p268_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_268).overflow = false
    rw [c3p268_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_268).overflow = false
    rw [c3p268_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_268).overflow = false
    rw [c3p268_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_268).overflow = false
    rw [c3p268_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_268).overflow = false
    rw [c3p268_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_268).overflow = false
    rw [c3p268_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_268).overflow = false
    rw [c3p268_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_268).overflow = false
    rw [c3p268_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_268).overflow = false
    rw [c3p268_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_268).overflow = false
    rw [c3p268_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_268).overflow = false
    rw [c3p268_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_268).overflow = false
    rw [c3p268_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_268).overflow = false
    rw [c3p268_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_268).overflow = false
    rw [c3p268_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_268).overflow = false
    rw [c3p268_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_268).overflow = false
    rw [c3p268_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_268).overflow = false
    rw [c3p268_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_268).overflow = false
    rw [c3p268_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_268).overflow = false
    rw [c3p268_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_268).overflow = false
    rw [c3p268_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_268).overflow = false
    rw [c3p268_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_268).overflow = false
    rw [c3p268_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_268).overflow = false
    rw [c3p268_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_268).overflow = false
    rw [c3p268_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_268).overflow = false
    rw [c3p268_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_268).overflow = false
    rw [c3p268_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_268).overflow = false
    rw [c3p268_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_268).overflow = false
    rw [c3p268_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_268).overflow = false
    rw [c3p268_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_268).overflow = false
    rw [c3p268_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_268).overflow = false
    rw [c3p268_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_268).overflow = false
    rw [c3p268_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_268).overflow = false
    rw [c3p268_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_268) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_268).overflow = false
    rw [c3p268_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 269. -/
def start_3_269 : Level := canon clock3 269

checkpoints c3p269 := sched3 from start_3_269

theorem period_3_269 : Period clock3 269 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_269 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p269_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_269).overflow = false
    rw [c3p269_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_269).overflow = false
    rw [c3p269_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_269).overflow = false
    rw [c3p269_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_269).overflow = false
    rw [c3p269_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_269).overflow = false
    rw [c3p269_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_269).overflow = false
    rw [c3p269_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_269).overflow = false
    rw [c3p269_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_269).overflow = false
    rw [c3p269_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_269).overflow = false
    rw [c3p269_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_269).overflow = false
    rw [c3p269_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_269).overflow = false
    rw [c3p269_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_269).overflow = false
    rw [c3p269_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_269).overflow = false
    rw [c3p269_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_269).overflow = false
    rw [c3p269_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_269).overflow = false
    rw [c3p269_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_269).overflow = false
    rw [c3p269_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_269).overflow = false
    rw [c3p269_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_269).overflow = false
    rw [c3p269_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_269).overflow = false
    rw [c3p269_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_269).overflow = false
    rw [c3p269_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_269).overflow = false
    rw [c3p269_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_269).overflow = false
    rw [c3p269_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_269).overflow = false
    rw [c3p269_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_269).overflow = false
    rw [c3p269_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_269).overflow = false
    rw [c3p269_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_269).overflow = false
    rw [c3p269_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_269).overflow = false
    rw [c3p269_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_269).overflow = false
    rw [c3p269_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_269).overflow = false
    rw [c3p269_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_269).overflow = false
    rw [c3p269_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_269).overflow = false
    rw [c3p269_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_269).overflow = false
    rw [c3p269_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_269).overflow = false
    rw [c3p269_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_269).overflow = false
    rw [c3p269_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_269) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_269).overflow = false
    rw [c3p269_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 270. -/
def start_3_270 : Level := canon clock3 270

checkpoints c3p270 := sched3 from start_3_270

theorem period_3_270 : Period clock3 270 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_270 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p270_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_270).overflow = false
    rw [c3p270_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_270).overflow = false
    rw [c3p270_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_270).overflow = false
    rw [c3p270_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_270).overflow = false
    rw [c3p270_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_270).overflow = false
    rw [c3p270_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_270).overflow = false
    rw [c3p270_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_270).overflow = false
    rw [c3p270_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_270).overflow = false
    rw [c3p270_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_270).overflow = false
    rw [c3p270_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_270).overflow = false
    rw [c3p270_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_270).overflow = false
    rw [c3p270_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_270).overflow = false
    rw [c3p270_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_270).overflow = false
    rw [c3p270_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_270).overflow = false
    rw [c3p270_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_270).overflow = false
    rw [c3p270_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_270).overflow = false
    rw [c3p270_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_270).overflow = false
    rw [c3p270_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_270).overflow = false
    rw [c3p270_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_270).overflow = false
    rw [c3p270_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_270).overflow = false
    rw [c3p270_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_270).overflow = false
    rw [c3p270_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_270).overflow = false
    rw [c3p270_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_270).overflow = false
    rw [c3p270_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_270).overflow = false
    rw [c3p270_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_270).overflow = false
    rw [c3p270_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_270).overflow = false
    rw [c3p270_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_270).overflow = false
    rw [c3p270_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_270).overflow = false
    rw [c3p270_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_270).overflow = false
    rw [c3p270_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_270).overflow = false
    rw [c3p270_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_270).overflow = false
    rw [c3p270_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_270).overflow = false
    rw [c3p270_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_270).overflow = false
    rw [c3p270_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_270).overflow = false
    rw [c3p270_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_270) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_270).overflow = false
    rw [c3p270_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 271. -/
def start_3_271 : Level := canon clock3 271

checkpoints c3p271 := sched3 from start_3_271

theorem period_3_271 : Period clock3 271 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_271 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p271_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_271).overflow = false
    rw [c3p271_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_271).overflow = false
    rw [c3p271_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_271).overflow = false
    rw [c3p271_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_271).overflow = false
    rw [c3p271_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_271).overflow = false
    rw [c3p271_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_271).overflow = false
    rw [c3p271_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_271).overflow = false
    rw [c3p271_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_271).overflow = false
    rw [c3p271_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_271).overflow = false
    rw [c3p271_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_271).overflow = false
    rw [c3p271_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_271).overflow = false
    rw [c3p271_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_271).overflow = false
    rw [c3p271_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_271).overflow = false
    rw [c3p271_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_271).overflow = false
    rw [c3p271_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_271).overflow = false
    rw [c3p271_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_271).overflow = false
    rw [c3p271_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_271).overflow = false
    rw [c3p271_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_271).overflow = false
    rw [c3p271_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_271).overflow = false
    rw [c3p271_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_271).overflow = false
    rw [c3p271_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_271).overflow = false
    rw [c3p271_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_271).overflow = false
    rw [c3p271_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_271).overflow = false
    rw [c3p271_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_271).overflow = false
    rw [c3p271_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_271).overflow = false
    rw [c3p271_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_271).overflow = false
    rw [c3p271_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_271).overflow = false
    rw [c3p271_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_271).overflow = false
    rw [c3p271_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_271).overflow = false
    rw [c3p271_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_271).overflow = false
    rw [c3p271_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_271).overflow = false
    rw [c3p271_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_271).overflow = false
    rw [c3p271_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_271).overflow = false
    rw [c3p271_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_271).overflow = false
    rw [c3p271_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_271) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_271).overflow = false
    rw [c3p271_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 272. -/
def start_3_272 : Level := canon clock3 272

checkpoints c3p272 := sched3 from start_3_272

theorem period_3_272 : Period clock3 272 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_272 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p272_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_272).overflow = false
    rw [c3p272_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_272).overflow = false
    rw [c3p272_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_272).overflow = false
    rw [c3p272_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_272).overflow = false
    rw [c3p272_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_272).overflow = false
    rw [c3p272_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_272).overflow = false
    rw [c3p272_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_272).overflow = false
    rw [c3p272_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_272).overflow = false
    rw [c3p272_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_272).overflow = false
    rw [c3p272_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_272).overflow = false
    rw [c3p272_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_272).overflow = false
    rw [c3p272_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_272).overflow = false
    rw [c3p272_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_272).overflow = false
    rw [c3p272_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_272).overflow = false
    rw [c3p272_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_272).overflow = false
    rw [c3p272_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_272).overflow = false
    rw [c3p272_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_272).overflow = false
    rw [c3p272_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_272).overflow = false
    rw [c3p272_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_272).overflow = false
    rw [c3p272_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_272).overflow = false
    rw [c3p272_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_272).overflow = false
    rw [c3p272_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_272).overflow = false
    rw [c3p272_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_272).overflow = false
    rw [c3p272_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_272).overflow = false
    rw [c3p272_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_272).overflow = false
    rw [c3p272_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_272).overflow = false
    rw [c3p272_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_272).overflow = false
    rw [c3p272_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_272).overflow = false
    rw [c3p272_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_272).overflow = false
    rw [c3p272_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_272).overflow = false
    rw [c3p272_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_272).overflow = false
    rw [c3p272_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_272).overflow = false
    rw [c3p272_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_272).overflow = false
    rw [c3p272_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_272).overflow = false
    rw [c3p272_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_272) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_272).overflow = false
    rw [c3p272_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 273. -/
def start_3_273 : Level := canon clock3 273

checkpoints c3p273 := sched3 from start_3_273

theorem period_3_273 : Period clock3 273 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_273 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p273_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_273).overflow = false
    rw [c3p273_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_273).overflow = false
    rw [c3p273_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_273).overflow = false
    rw [c3p273_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_273).overflow = false
    rw [c3p273_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_273).overflow = false
    rw [c3p273_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_273).overflow = false
    rw [c3p273_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_273).overflow = false
    rw [c3p273_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_273).overflow = false
    rw [c3p273_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_273).overflow = false
    rw [c3p273_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_273).overflow = false
    rw [c3p273_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_273).overflow = false
    rw [c3p273_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_273).overflow = false
    rw [c3p273_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_273).overflow = false
    rw [c3p273_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_273).overflow = false
    rw [c3p273_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_273).overflow = false
    rw [c3p273_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_273).overflow = false
    rw [c3p273_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_273).overflow = false
    rw [c3p273_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_273).overflow = false
    rw [c3p273_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_273).overflow = false
    rw [c3p273_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_273).overflow = false
    rw [c3p273_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_273).overflow = false
    rw [c3p273_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_273).overflow = false
    rw [c3p273_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_273).overflow = false
    rw [c3p273_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_273).overflow = false
    rw [c3p273_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_273).overflow = false
    rw [c3p273_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_273).overflow = false
    rw [c3p273_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_273).overflow = false
    rw [c3p273_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_273).overflow = false
    rw [c3p273_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_273).overflow = false
    rw [c3p273_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_273).overflow = false
    rw [c3p273_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_273).overflow = false
    rw [c3p273_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_273).overflow = false
    rw [c3p273_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_273).overflow = false
    rw [c3p273_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_273).overflow = false
    rw [c3p273_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_273) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_273).overflow = false
    rw [c3p273_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 274. -/
def start_3_274 : Level := canon clock3 274

checkpoints c3p274 := sched3 from start_3_274

theorem period_3_274 : Period clock3 274 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_274 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p274_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_274).overflow = false
    rw [c3p274_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_274).overflow = false
    rw [c3p274_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_274).overflow = false
    rw [c3p274_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_274).overflow = false
    rw [c3p274_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_274).overflow = false
    rw [c3p274_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_274).overflow = false
    rw [c3p274_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_274).overflow = false
    rw [c3p274_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_274).overflow = false
    rw [c3p274_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_274).overflow = false
    rw [c3p274_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_274).overflow = false
    rw [c3p274_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_274).overflow = false
    rw [c3p274_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_274).overflow = false
    rw [c3p274_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_274).overflow = false
    rw [c3p274_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_274).overflow = false
    rw [c3p274_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_274).overflow = false
    rw [c3p274_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_274).overflow = false
    rw [c3p274_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_274).overflow = false
    rw [c3p274_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_274).overflow = false
    rw [c3p274_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_274).overflow = false
    rw [c3p274_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_274).overflow = false
    rw [c3p274_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_274).overflow = false
    rw [c3p274_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_274).overflow = false
    rw [c3p274_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_274).overflow = false
    rw [c3p274_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_274).overflow = false
    rw [c3p274_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_274).overflow = false
    rw [c3p274_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_274).overflow = false
    rw [c3p274_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_274).overflow = false
    rw [c3p274_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_274).overflow = false
    rw [c3p274_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_274).overflow = false
    rw [c3p274_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_274).overflow = false
    rw [c3p274_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_274).overflow = false
    rw [c3p274_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_274).overflow = false
    rw [c3p274_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_274).overflow = false
    rw [c3p274_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_274).overflow = false
    rw [c3p274_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_274) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_274).overflow = false
    rw [c3p274_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 275. -/
def start_3_275 : Level := canon clock3 275

checkpoints c3p275 := sched3 from start_3_275

theorem period_3_275 : Period clock3 275 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_275 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p275_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_275).overflow = false
    rw [c3p275_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_275).overflow = false
    rw [c3p275_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_275).overflow = false
    rw [c3p275_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_275).overflow = false
    rw [c3p275_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_275).overflow = false
    rw [c3p275_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_275).overflow = false
    rw [c3p275_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_275).overflow = false
    rw [c3p275_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_275).overflow = false
    rw [c3p275_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_275).overflow = false
    rw [c3p275_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_275).overflow = false
    rw [c3p275_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_275).overflow = false
    rw [c3p275_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_275).overflow = false
    rw [c3p275_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_275).overflow = false
    rw [c3p275_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_275).overflow = false
    rw [c3p275_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_275).overflow = false
    rw [c3p275_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_275).overflow = false
    rw [c3p275_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_275).overflow = false
    rw [c3p275_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_275).overflow = false
    rw [c3p275_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_275).overflow = false
    rw [c3p275_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_275).overflow = false
    rw [c3p275_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_275).overflow = false
    rw [c3p275_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_275).overflow = false
    rw [c3p275_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_275).overflow = false
    rw [c3p275_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_275).overflow = false
    rw [c3p275_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_275).overflow = false
    rw [c3p275_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_275).overflow = false
    rw [c3p275_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_275).overflow = false
    rw [c3p275_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_275).overflow = false
    rw [c3p275_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_275).overflow = false
    rw [c3p275_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_275).overflow = false
    rw [c3p275_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_275).overflow = false
    rw [c3p275_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_275).overflow = false
    rw [c3p275_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_275).overflow = false
    rw [c3p275_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_275).overflow = false
    rw [c3p275_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_275) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_275).overflow = false
    rw [c3p275_run_35]
    circuit_decide

theorem periods_3_264 (j : ℕ) (h1 : 264 ≤ j) (h2 : j < 276) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_264, period_3_265, period_3_266, period_3_267, period_3_268, period_3_269,
    period_3_270, period_3_271, period_3_272, period_3_273, period_3_274, period_3_275]

assert_standard_axioms periods_3_264

end Redstone.Exhaustive.HopperClock
