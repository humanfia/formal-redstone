import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `168 ≤ j < 180` (`periods_3_168`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 168. -/
def start_3_168 : Level := canon clock3 168

checkpoints c3p168 := sched3 from start_3_168

theorem period_3_168 : Period clock3 168 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_168 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p168_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_168).overflow = false
    rw [c3p168_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_168).overflow = false
    rw [c3p168_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_168).overflow = false
    rw [c3p168_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_168).overflow = false
    rw [c3p168_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_168).overflow = false
    rw [c3p168_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_168).overflow = false
    rw [c3p168_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_168).overflow = false
    rw [c3p168_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_168).overflow = false
    rw [c3p168_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_168).overflow = false
    rw [c3p168_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_168).overflow = false
    rw [c3p168_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_168).overflow = false
    rw [c3p168_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_168).overflow = false
    rw [c3p168_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_168).overflow = false
    rw [c3p168_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_168).overflow = false
    rw [c3p168_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_168).overflow = false
    rw [c3p168_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_168).overflow = false
    rw [c3p168_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_168).overflow = false
    rw [c3p168_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_168).overflow = false
    rw [c3p168_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_168).overflow = false
    rw [c3p168_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_168).overflow = false
    rw [c3p168_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_168).overflow = false
    rw [c3p168_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_168).overflow = false
    rw [c3p168_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_168).overflow = false
    rw [c3p168_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_168).overflow = false
    rw [c3p168_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_168).overflow = false
    rw [c3p168_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_168).overflow = false
    rw [c3p168_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_168).overflow = false
    rw [c3p168_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_168).overflow = false
    rw [c3p168_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_168).overflow = false
    rw [c3p168_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_168).overflow = false
    rw [c3p168_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_168).overflow = false
    rw [c3p168_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_168).overflow = false
    rw [c3p168_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_168).overflow = false
    rw [c3p168_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_168).overflow = false
    rw [c3p168_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_168) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_168).overflow = false
    rw [c3p168_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 169. -/
def start_3_169 : Level := canon clock3 169

checkpoints c3p169 := sched3 from start_3_169

theorem period_3_169 : Period clock3 169 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_169 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p169_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_169).overflow = false
    rw [c3p169_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_169).overflow = false
    rw [c3p169_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_169).overflow = false
    rw [c3p169_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_169).overflow = false
    rw [c3p169_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_169).overflow = false
    rw [c3p169_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_169).overflow = false
    rw [c3p169_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_169).overflow = false
    rw [c3p169_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_169).overflow = false
    rw [c3p169_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_169).overflow = false
    rw [c3p169_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_169).overflow = false
    rw [c3p169_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_169).overflow = false
    rw [c3p169_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_169).overflow = false
    rw [c3p169_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_169).overflow = false
    rw [c3p169_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_169).overflow = false
    rw [c3p169_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_169).overflow = false
    rw [c3p169_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_169).overflow = false
    rw [c3p169_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_169).overflow = false
    rw [c3p169_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_169).overflow = false
    rw [c3p169_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_169).overflow = false
    rw [c3p169_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_169).overflow = false
    rw [c3p169_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_169).overflow = false
    rw [c3p169_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_169).overflow = false
    rw [c3p169_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_169).overflow = false
    rw [c3p169_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_169).overflow = false
    rw [c3p169_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_169).overflow = false
    rw [c3p169_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_169).overflow = false
    rw [c3p169_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_169).overflow = false
    rw [c3p169_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_169).overflow = false
    rw [c3p169_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_169).overflow = false
    rw [c3p169_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_169).overflow = false
    rw [c3p169_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_169).overflow = false
    rw [c3p169_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_169).overflow = false
    rw [c3p169_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_169).overflow = false
    rw [c3p169_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_169).overflow = false
    rw [c3p169_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_169) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_169).overflow = false
    rw [c3p169_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 170. -/
def start_3_170 : Level := canon clock3 170

checkpoints c3p170 := sched3 from start_3_170

theorem period_3_170 : Period clock3 170 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_170 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p170_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_170).overflow = false
    rw [c3p170_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_170).overflow = false
    rw [c3p170_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_170).overflow = false
    rw [c3p170_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_170).overflow = false
    rw [c3p170_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_170).overflow = false
    rw [c3p170_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_170).overflow = false
    rw [c3p170_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_170).overflow = false
    rw [c3p170_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_170).overflow = false
    rw [c3p170_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_170).overflow = false
    rw [c3p170_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_170).overflow = false
    rw [c3p170_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_170).overflow = false
    rw [c3p170_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_170).overflow = false
    rw [c3p170_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_170).overflow = false
    rw [c3p170_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_170).overflow = false
    rw [c3p170_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_170).overflow = false
    rw [c3p170_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_170).overflow = false
    rw [c3p170_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_170).overflow = false
    rw [c3p170_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_170).overflow = false
    rw [c3p170_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_170).overflow = false
    rw [c3p170_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_170).overflow = false
    rw [c3p170_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_170).overflow = false
    rw [c3p170_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_170).overflow = false
    rw [c3p170_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_170).overflow = false
    rw [c3p170_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_170).overflow = false
    rw [c3p170_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_170).overflow = false
    rw [c3p170_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_170).overflow = false
    rw [c3p170_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_170).overflow = false
    rw [c3p170_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_170).overflow = false
    rw [c3p170_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_170).overflow = false
    rw [c3p170_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_170).overflow = false
    rw [c3p170_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_170).overflow = false
    rw [c3p170_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_170).overflow = false
    rw [c3p170_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_170).overflow = false
    rw [c3p170_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_170).overflow = false
    rw [c3p170_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_170) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_170).overflow = false
    rw [c3p170_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 171. -/
def start_3_171 : Level := canon clock3 171

checkpoints c3p171 := sched3 from start_3_171

theorem period_3_171 : Period clock3 171 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_171 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p171_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_171).overflow = false
    rw [c3p171_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_171).overflow = false
    rw [c3p171_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_171).overflow = false
    rw [c3p171_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_171).overflow = false
    rw [c3p171_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_171).overflow = false
    rw [c3p171_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_171).overflow = false
    rw [c3p171_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_171).overflow = false
    rw [c3p171_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_171).overflow = false
    rw [c3p171_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_171).overflow = false
    rw [c3p171_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_171).overflow = false
    rw [c3p171_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_171).overflow = false
    rw [c3p171_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_171).overflow = false
    rw [c3p171_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_171).overflow = false
    rw [c3p171_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_171).overflow = false
    rw [c3p171_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_171).overflow = false
    rw [c3p171_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_171).overflow = false
    rw [c3p171_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_171).overflow = false
    rw [c3p171_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_171).overflow = false
    rw [c3p171_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_171).overflow = false
    rw [c3p171_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_171).overflow = false
    rw [c3p171_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_171).overflow = false
    rw [c3p171_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_171).overflow = false
    rw [c3p171_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_171).overflow = false
    rw [c3p171_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_171).overflow = false
    rw [c3p171_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_171).overflow = false
    rw [c3p171_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_171).overflow = false
    rw [c3p171_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_171).overflow = false
    rw [c3p171_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_171).overflow = false
    rw [c3p171_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_171).overflow = false
    rw [c3p171_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_171).overflow = false
    rw [c3p171_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_171).overflow = false
    rw [c3p171_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_171).overflow = false
    rw [c3p171_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_171).overflow = false
    rw [c3p171_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_171).overflow = false
    rw [c3p171_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_171) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_171).overflow = false
    rw [c3p171_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 172. -/
def start_3_172 : Level := canon clock3 172

checkpoints c3p172 := sched3 from start_3_172

theorem period_3_172 : Period clock3 172 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_172 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p172_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_172).overflow = false
    rw [c3p172_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_172).overflow = false
    rw [c3p172_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_172).overflow = false
    rw [c3p172_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_172).overflow = false
    rw [c3p172_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_172).overflow = false
    rw [c3p172_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_172).overflow = false
    rw [c3p172_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_172).overflow = false
    rw [c3p172_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_172).overflow = false
    rw [c3p172_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_172).overflow = false
    rw [c3p172_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_172).overflow = false
    rw [c3p172_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_172).overflow = false
    rw [c3p172_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_172).overflow = false
    rw [c3p172_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_172).overflow = false
    rw [c3p172_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_172).overflow = false
    rw [c3p172_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_172).overflow = false
    rw [c3p172_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_172).overflow = false
    rw [c3p172_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_172).overflow = false
    rw [c3p172_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_172).overflow = false
    rw [c3p172_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_172).overflow = false
    rw [c3p172_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_172).overflow = false
    rw [c3p172_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_172).overflow = false
    rw [c3p172_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_172).overflow = false
    rw [c3p172_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_172).overflow = false
    rw [c3p172_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_172).overflow = false
    rw [c3p172_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_172).overflow = false
    rw [c3p172_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_172).overflow = false
    rw [c3p172_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_172).overflow = false
    rw [c3p172_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_172).overflow = false
    rw [c3p172_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_172).overflow = false
    rw [c3p172_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_172).overflow = false
    rw [c3p172_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_172).overflow = false
    rw [c3p172_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_172).overflow = false
    rw [c3p172_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_172).overflow = false
    rw [c3p172_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_172).overflow = false
    rw [c3p172_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_172) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_172).overflow = false
    rw [c3p172_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 173. -/
def start_3_173 : Level := canon clock3 173

checkpoints c3p173 := sched3 from start_3_173

theorem period_3_173 : Period clock3 173 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_173 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p173_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_173).overflow = false
    rw [c3p173_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_173).overflow = false
    rw [c3p173_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_173).overflow = false
    rw [c3p173_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_173).overflow = false
    rw [c3p173_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_173).overflow = false
    rw [c3p173_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_173).overflow = false
    rw [c3p173_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_173).overflow = false
    rw [c3p173_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_173).overflow = false
    rw [c3p173_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_173).overflow = false
    rw [c3p173_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_173).overflow = false
    rw [c3p173_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_173).overflow = false
    rw [c3p173_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_173).overflow = false
    rw [c3p173_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_173).overflow = false
    rw [c3p173_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_173).overflow = false
    rw [c3p173_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_173).overflow = false
    rw [c3p173_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_173).overflow = false
    rw [c3p173_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_173).overflow = false
    rw [c3p173_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_173).overflow = false
    rw [c3p173_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_173).overflow = false
    rw [c3p173_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_173).overflow = false
    rw [c3p173_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_173).overflow = false
    rw [c3p173_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_173).overflow = false
    rw [c3p173_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_173).overflow = false
    rw [c3p173_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_173).overflow = false
    rw [c3p173_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_173).overflow = false
    rw [c3p173_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_173).overflow = false
    rw [c3p173_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_173).overflow = false
    rw [c3p173_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_173).overflow = false
    rw [c3p173_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_173).overflow = false
    rw [c3p173_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_173).overflow = false
    rw [c3p173_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_173).overflow = false
    rw [c3p173_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_173).overflow = false
    rw [c3p173_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_173).overflow = false
    rw [c3p173_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_173).overflow = false
    rw [c3p173_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_173) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_173).overflow = false
    rw [c3p173_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 174. -/
def start_3_174 : Level := canon clock3 174

checkpoints c3p174 := sched3 from start_3_174

theorem period_3_174 : Period clock3 174 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_174 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p174_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_174).overflow = false
    rw [c3p174_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_174).overflow = false
    rw [c3p174_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_174).overflow = false
    rw [c3p174_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_174).overflow = false
    rw [c3p174_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_174).overflow = false
    rw [c3p174_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_174).overflow = false
    rw [c3p174_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_174).overflow = false
    rw [c3p174_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_174).overflow = false
    rw [c3p174_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_174).overflow = false
    rw [c3p174_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_174).overflow = false
    rw [c3p174_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_174).overflow = false
    rw [c3p174_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_174).overflow = false
    rw [c3p174_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_174).overflow = false
    rw [c3p174_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_174).overflow = false
    rw [c3p174_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_174).overflow = false
    rw [c3p174_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_174).overflow = false
    rw [c3p174_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_174).overflow = false
    rw [c3p174_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_174).overflow = false
    rw [c3p174_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_174).overflow = false
    rw [c3p174_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_174).overflow = false
    rw [c3p174_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_174).overflow = false
    rw [c3p174_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_174).overflow = false
    rw [c3p174_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_174).overflow = false
    rw [c3p174_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_174).overflow = false
    rw [c3p174_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_174).overflow = false
    rw [c3p174_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_174).overflow = false
    rw [c3p174_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_174).overflow = false
    rw [c3p174_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_174).overflow = false
    rw [c3p174_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_174).overflow = false
    rw [c3p174_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_174).overflow = false
    rw [c3p174_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_174).overflow = false
    rw [c3p174_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_174).overflow = false
    rw [c3p174_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_174).overflow = false
    rw [c3p174_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_174).overflow = false
    rw [c3p174_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_174) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_174).overflow = false
    rw [c3p174_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 175. -/
def start_3_175 : Level := canon clock3 175

checkpoints c3p175 := sched3 from start_3_175

theorem period_3_175 : Period clock3 175 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_175 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p175_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_175).overflow = false
    rw [c3p175_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_175).overflow = false
    rw [c3p175_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_175).overflow = false
    rw [c3p175_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_175).overflow = false
    rw [c3p175_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_175).overflow = false
    rw [c3p175_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_175).overflow = false
    rw [c3p175_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_175).overflow = false
    rw [c3p175_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_175).overflow = false
    rw [c3p175_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_175).overflow = false
    rw [c3p175_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_175).overflow = false
    rw [c3p175_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_175).overflow = false
    rw [c3p175_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_175).overflow = false
    rw [c3p175_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_175).overflow = false
    rw [c3p175_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_175).overflow = false
    rw [c3p175_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_175).overflow = false
    rw [c3p175_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_175).overflow = false
    rw [c3p175_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_175).overflow = false
    rw [c3p175_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_175).overflow = false
    rw [c3p175_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_175).overflow = false
    rw [c3p175_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_175).overflow = false
    rw [c3p175_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_175).overflow = false
    rw [c3p175_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_175).overflow = false
    rw [c3p175_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_175).overflow = false
    rw [c3p175_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_175).overflow = false
    rw [c3p175_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_175).overflow = false
    rw [c3p175_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_175).overflow = false
    rw [c3p175_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_175).overflow = false
    rw [c3p175_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_175).overflow = false
    rw [c3p175_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_175).overflow = false
    rw [c3p175_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_175).overflow = false
    rw [c3p175_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_175).overflow = false
    rw [c3p175_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_175).overflow = false
    rw [c3p175_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_175).overflow = false
    rw [c3p175_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_175).overflow = false
    rw [c3p175_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_175) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_175).overflow = false
    rw [c3p175_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 176. -/
def start_3_176 : Level := canon clock3 176

checkpoints c3p176 := sched3 from start_3_176

theorem period_3_176 : Period clock3 176 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_176 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p176_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_176).overflow = false
    rw [c3p176_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_176).overflow = false
    rw [c3p176_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_176).overflow = false
    rw [c3p176_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_176).overflow = false
    rw [c3p176_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_176).overflow = false
    rw [c3p176_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_176).overflow = false
    rw [c3p176_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_176).overflow = false
    rw [c3p176_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_176).overflow = false
    rw [c3p176_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_176).overflow = false
    rw [c3p176_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_176).overflow = false
    rw [c3p176_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_176).overflow = false
    rw [c3p176_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_176).overflow = false
    rw [c3p176_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_176).overflow = false
    rw [c3p176_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_176).overflow = false
    rw [c3p176_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_176).overflow = false
    rw [c3p176_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_176).overflow = false
    rw [c3p176_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_176).overflow = false
    rw [c3p176_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_176).overflow = false
    rw [c3p176_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_176).overflow = false
    rw [c3p176_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_176).overflow = false
    rw [c3p176_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_176).overflow = false
    rw [c3p176_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_176).overflow = false
    rw [c3p176_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_176).overflow = false
    rw [c3p176_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_176).overflow = false
    rw [c3p176_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_176).overflow = false
    rw [c3p176_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_176).overflow = false
    rw [c3p176_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_176).overflow = false
    rw [c3p176_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_176).overflow = false
    rw [c3p176_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_176).overflow = false
    rw [c3p176_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_176).overflow = false
    rw [c3p176_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_176).overflow = false
    rw [c3p176_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_176).overflow = false
    rw [c3p176_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_176).overflow = false
    rw [c3p176_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_176).overflow = false
    rw [c3p176_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_176) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_176).overflow = false
    rw [c3p176_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 177. -/
def start_3_177 : Level := canon clock3 177

checkpoints c3p177 := sched3 from start_3_177

theorem period_3_177 : Period clock3 177 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_177 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p177_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_177).overflow = false
    rw [c3p177_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_177).overflow = false
    rw [c3p177_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_177).overflow = false
    rw [c3p177_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_177).overflow = false
    rw [c3p177_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_177).overflow = false
    rw [c3p177_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_177).overflow = false
    rw [c3p177_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_177).overflow = false
    rw [c3p177_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_177).overflow = false
    rw [c3p177_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_177).overflow = false
    rw [c3p177_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_177).overflow = false
    rw [c3p177_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_177).overflow = false
    rw [c3p177_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_177).overflow = false
    rw [c3p177_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_177).overflow = false
    rw [c3p177_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_177).overflow = false
    rw [c3p177_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_177).overflow = false
    rw [c3p177_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_177).overflow = false
    rw [c3p177_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_177).overflow = false
    rw [c3p177_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_177).overflow = false
    rw [c3p177_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_177).overflow = false
    rw [c3p177_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_177).overflow = false
    rw [c3p177_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_177).overflow = false
    rw [c3p177_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_177).overflow = false
    rw [c3p177_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_177).overflow = false
    rw [c3p177_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_177).overflow = false
    rw [c3p177_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_177).overflow = false
    rw [c3p177_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_177).overflow = false
    rw [c3p177_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_177).overflow = false
    rw [c3p177_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_177).overflow = false
    rw [c3p177_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_177).overflow = false
    rw [c3p177_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_177).overflow = false
    rw [c3p177_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_177).overflow = false
    rw [c3p177_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_177).overflow = false
    rw [c3p177_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_177).overflow = false
    rw [c3p177_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_177).overflow = false
    rw [c3p177_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_177) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_177).overflow = false
    rw [c3p177_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 178. -/
def start_3_178 : Level := canon clock3 178

checkpoints c3p178 := sched3 from start_3_178

theorem period_3_178 : Period clock3 178 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_178 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p178_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_178).overflow = false
    rw [c3p178_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_178).overflow = false
    rw [c3p178_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_178).overflow = false
    rw [c3p178_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_178).overflow = false
    rw [c3p178_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_178).overflow = false
    rw [c3p178_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_178).overflow = false
    rw [c3p178_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_178).overflow = false
    rw [c3p178_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_178).overflow = false
    rw [c3p178_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_178).overflow = false
    rw [c3p178_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_178).overflow = false
    rw [c3p178_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_178).overflow = false
    rw [c3p178_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_178).overflow = false
    rw [c3p178_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_178).overflow = false
    rw [c3p178_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_178).overflow = false
    rw [c3p178_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_178).overflow = false
    rw [c3p178_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_178).overflow = false
    rw [c3p178_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_178).overflow = false
    rw [c3p178_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_178).overflow = false
    rw [c3p178_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_178).overflow = false
    rw [c3p178_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_178).overflow = false
    rw [c3p178_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_178).overflow = false
    rw [c3p178_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_178).overflow = false
    rw [c3p178_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_178).overflow = false
    rw [c3p178_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_178).overflow = false
    rw [c3p178_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_178).overflow = false
    rw [c3p178_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_178).overflow = false
    rw [c3p178_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_178).overflow = false
    rw [c3p178_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_178).overflow = false
    rw [c3p178_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_178).overflow = false
    rw [c3p178_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_178).overflow = false
    rw [c3p178_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_178).overflow = false
    rw [c3p178_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_178).overflow = false
    rw [c3p178_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_178).overflow = false
    rw [c3p178_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_178).overflow = false
    rw [c3p178_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_178) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_178).overflow = false
    rw [c3p178_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 179. -/
def start_3_179 : Level := canon clock3 179

checkpoints c3p179 := sched3 from start_3_179

theorem period_3_179 : Period clock3 179 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_179 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p179_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_179).overflow = false
    rw [c3p179_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_179).overflow = false
    rw [c3p179_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_179).overflow = false
    rw [c3p179_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_179).overflow = false
    rw [c3p179_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_179).overflow = false
    rw [c3p179_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_179).overflow = false
    rw [c3p179_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_179).overflow = false
    rw [c3p179_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_179).overflow = false
    rw [c3p179_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_179).overflow = false
    rw [c3p179_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_179).overflow = false
    rw [c3p179_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_179).overflow = false
    rw [c3p179_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_179).overflow = false
    rw [c3p179_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_179).overflow = false
    rw [c3p179_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_179).overflow = false
    rw [c3p179_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_179).overflow = false
    rw [c3p179_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_179).overflow = false
    rw [c3p179_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_179).overflow = false
    rw [c3p179_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_179).overflow = false
    rw [c3p179_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_179).overflow = false
    rw [c3p179_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_179).overflow = false
    rw [c3p179_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_179).overflow = false
    rw [c3p179_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_179).overflow = false
    rw [c3p179_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_179).overflow = false
    rw [c3p179_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_179).overflow = false
    rw [c3p179_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_179).overflow = false
    rw [c3p179_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_179).overflow = false
    rw [c3p179_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_179).overflow = false
    rw [c3p179_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_179).overflow = false
    rw [c3p179_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_179).overflow = false
    rw [c3p179_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_179).overflow = false
    rw [c3p179_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_179).overflow = false
    rw [c3p179_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_179).overflow = false
    rw [c3p179_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_179).overflow = false
    rw [c3p179_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_179).overflow = false
    rw [c3p179_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_179) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_179).overflow = false
    rw [c3p179_run_35]
    circuit_decide

theorem periods_3_168 (j : ℕ) (h1 : 168 ≤ j) (h2 : j < 180) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_168, period_3_169, period_3_170, period_3_171, period_3_172, period_3_173,
    period_3_174, period_3_175, period_3_176, period_3_177, period_3_178, period_3_179]

assert_standard_axioms periods_3_168

end Redstone.Exhaustive.HopperClock
