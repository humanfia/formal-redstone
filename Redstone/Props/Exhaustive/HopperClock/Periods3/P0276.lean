import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `276 ≤ j < 280` (`periods_3_276`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 276. -/
def start_3_276 : Level := canon clock3 276

checkpoints c3p276 := sched3 from start_3_276

theorem period_3_276 : Period clock3 276 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_276 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p276_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_276).overflow = false
    rw [c3p276_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_276).overflow = false
    rw [c3p276_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_276).overflow = false
    rw [c3p276_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_276).overflow = false
    rw [c3p276_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_276).overflow = false
    rw [c3p276_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_276).overflow = false
    rw [c3p276_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_276).overflow = false
    rw [c3p276_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_276).overflow = false
    rw [c3p276_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_276).overflow = false
    rw [c3p276_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_276).overflow = false
    rw [c3p276_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_276).overflow = false
    rw [c3p276_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_276).overflow = false
    rw [c3p276_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_276).overflow = false
    rw [c3p276_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_276).overflow = false
    rw [c3p276_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_276).overflow = false
    rw [c3p276_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_276).overflow = false
    rw [c3p276_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_276).overflow = false
    rw [c3p276_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_276).overflow = false
    rw [c3p276_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_276).overflow = false
    rw [c3p276_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_276).overflow = false
    rw [c3p276_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_276).overflow = false
    rw [c3p276_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_276).overflow = false
    rw [c3p276_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_276).overflow = false
    rw [c3p276_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_276).overflow = false
    rw [c3p276_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_276).overflow = false
    rw [c3p276_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_276).overflow = false
    rw [c3p276_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_276).overflow = false
    rw [c3p276_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_276).overflow = false
    rw [c3p276_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_276).overflow = false
    rw [c3p276_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_276).overflow = false
    rw [c3p276_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_276).overflow = false
    rw [c3p276_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_276).overflow = false
    rw [c3p276_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_276).overflow = false
    rw [c3p276_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_276).overflow = false
    rw [c3p276_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_276) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_276).overflow = false
    rw [c3p276_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 277. -/
def start_3_277 : Level := canon clock3 277

checkpoints c3p277 := sched3 from start_3_277

theorem period_3_277 : Period clock3 277 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_277 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p277_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_277).overflow = false
    rw [c3p277_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_277).overflow = false
    rw [c3p277_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_277).overflow = false
    rw [c3p277_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_277).overflow = false
    rw [c3p277_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_277).overflow = false
    rw [c3p277_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_277).overflow = false
    rw [c3p277_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_277).overflow = false
    rw [c3p277_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_277).overflow = false
    rw [c3p277_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_277).overflow = false
    rw [c3p277_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_277).overflow = false
    rw [c3p277_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_277).overflow = false
    rw [c3p277_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_277).overflow = false
    rw [c3p277_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_277).overflow = false
    rw [c3p277_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_277).overflow = false
    rw [c3p277_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_277).overflow = false
    rw [c3p277_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_277).overflow = false
    rw [c3p277_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_277).overflow = false
    rw [c3p277_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_277).overflow = false
    rw [c3p277_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_277).overflow = false
    rw [c3p277_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_277).overflow = false
    rw [c3p277_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_277).overflow = false
    rw [c3p277_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_277).overflow = false
    rw [c3p277_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_277).overflow = false
    rw [c3p277_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_277).overflow = false
    rw [c3p277_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_277).overflow = false
    rw [c3p277_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_277).overflow = false
    rw [c3p277_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_277).overflow = false
    rw [c3p277_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_277).overflow = false
    rw [c3p277_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_277).overflow = false
    rw [c3p277_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_277).overflow = false
    rw [c3p277_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_277).overflow = false
    rw [c3p277_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_277).overflow = false
    rw [c3p277_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_277).overflow = false
    rw [c3p277_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_277).overflow = false
    rw [c3p277_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_277) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_277).overflow = false
    rw [c3p277_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 278. -/
def start_3_278 : Level := canon clock3 278

checkpoints c3p278 := sched3 from start_3_278

theorem period_3_278 : Period clock3 278 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_278 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p278_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_278).overflow = false
    rw [c3p278_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_278).overflow = false
    rw [c3p278_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_278).overflow = false
    rw [c3p278_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_278).overflow = false
    rw [c3p278_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_278).overflow = false
    rw [c3p278_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_278).overflow = false
    rw [c3p278_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_278).overflow = false
    rw [c3p278_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_278).overflow = false
    rw [c3p278_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_278).overflow = false
    rw [c3p278_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_278).overflow = false
    rw [c3p278_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_278).overflow = false
    rw [c3p278_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_278).overflow = false
    rw [c3p278_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_278).overflow = false
    rw [c3p278_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_278).overflow = false
    rw [c3p278_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_278).overflow = false
    rw [c3p278_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_278).overflow = false
    rw [c3p278_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_278).overflow = false
    rw [c3p278_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_278).overflow = false
    rw [c3p278_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_278).overflow = false
    rw [c3p278_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_278).overflow = false
    rw [c3p278_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_278).overflow = false
    rw [c3p278_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_278).overflow = false
    rw [c3p278_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_278).overflow = false
    rw [c3p278_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_278).overflow = false
    rw [c3p278_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_278).overflow = false
    rw [c3p278_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_278).overflow = false
    rw [c3p278_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_278).overflow = false
    rw [c3p278_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_278).overflow = false
    rw [c3p278_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_278).overflow = false
    rw [c3p278_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_278).overflow = false
    rw [c3p278_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_278).overflow = false
    rw [c3p278_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_278).overflow = false
    rw [c3p278_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_278).overflow = false
    rw [c3p278_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_278).overflow = false
    rw [c3p278_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_278) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_278).overflow = false
    rw [c3p278_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 279. -/
def start_3_279 : Level := canon clock3 279

checkpoints c3p279 := sched3 from start_3_279

theorem period_3_279 : Period clock3 279 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_279 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p279_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_279).overflow = false
    rw [c3p279_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_279).overflow = false
    rw [c3p279_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_279).overflow = false
    rw [c3p279_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_279).overflow = false
    rw [c3p279_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_279).overflow = false
    rw [c3p279_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_279).overflow = false
    rw [c3p279_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_279).overflow = false
    rw [c3p279_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_279).overflow = false
    rw [c3p279_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_279).overflow = false
    rw [c3p279_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_279).overflow = false
    rw [c3p279_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_279).overflow = false
    rw [c3p279_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_279).overflow = false
    rw [c3p279_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_279).overflow = false
    rw [c3p279_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_279).overflow = false
    rw [c3p279_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_279).overflow = false
    rw [c3p279_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_279).overflow = false
    rw [c3p279_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_279).overflow = false
    rw [c3p279_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_279).overflow = false
    rw [c3p279_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_279).overflow = false
    rw [c3p279_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_279).overflow = false
    rw [c3p279_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_279).overflow = false
    rw [c3p279_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_279).overflow = false
    rw [c3p279_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_279).overflow = false
    rw [c3p279_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_279).overflow = false
    rw [c3p279_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_279).overflow = false
    rw [c3p279_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_279).overflow = false
    rw [c3p279_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_279).overflow = false
    rw [c3p279_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_279).overflow = false
    rw [c3p279_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_279).overflow = false
    rw [c3p279_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_279).overflow = false
    rw [c3p279_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_279).overflow = false
    rw [c3p279_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_279).overflow = false
    rw [c3p279_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_279).overflow = false
    rw [c3p279_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_279).overflow = false
    rw [c3p279_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_279) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_279).overflow = false
    rw [c3p279_run_35]
    circuit_decide

theorem periods_3_276 (j : ℕ) (h1 : 276 ≤ j) (h2 : j < 280) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_276, period_3_277, period_3_278, period_3_279]

assert_standard_axioms periods_3_276

end Redstone.Exhaustive.HopperClock
