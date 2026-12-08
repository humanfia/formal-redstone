import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `144 ≤ j < 156` (`periods_3_144`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 144. -/
def start_3_144 : Level := canon clock3 144

checkpoints c3p144 := sched3 from start_3_144

theorem period_3_144 : Period clock3 144 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_144 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p144_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_144).overflow = false
    rw [c3p144_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_144).overflow = false
    rw [c3p144_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_144).overflow = false
    rw [c3p144_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_144).overflow = false
    rw [c3p144_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_144).overflow = false
    rw [c3p144_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_144).overflow = false
    rw [c3p144_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_144).overflow = false
    rw [c3p144_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_144).overflow = false
    rw [c3p144_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_144).overflow = false
    rw [c3p144_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_144).overflow = false
    rw [c3p144_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_144).overflow = false
    rw [c3p144_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_144).overflow = false
    rw [c3p144_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_144).overflow = false
    rw [c3p144_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_144).overflow = false
    rw [c3p144_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_144).overflow = false
    rw [c3p144_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_144).overflow = false
    rw [c3p144_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_144).overflow = false
    rw [c3p144_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_144).overflow = false
    rw [c3p144_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_144).overflow = false
    rw [c3p144_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_144).overflow = false
    rw [c3p144_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_144).overflow = false
    rw [c3p144_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_144).overflow = false
    rw [c3p144_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_144).overflow = false
    rw [c3p144_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_144).overflow = false
    rw [c3p144_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_144).overflow = false
    rw [c3p144_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_144).overflow = false
    rw [c3p144_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_144).overflow = false
    rw [c3p144_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_144).overflow = false
    rw [c3p144_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_144).overflow = false
    rw [c3p144_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_144).overflow = false
    rw [c3p144_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_144).overflow = false
    rw [c3p144_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_144).overflow = false
    rw [c3p144_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_144).overflow = false
    rw [c3p144_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_144).overflow = false
    rw [c3p144_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_144) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_144).overflow = false
    rw [c3p144_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 145. -/
def start_3_145 : Level := canon clock3 145

checkpoints c3p145 := sched3 from start_3_145

theorem period_3_145 : Period clock3 145 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_145 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p145_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_145).overflow = false
    rw [c3p145_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_145).overflow = false
    rw [c3p145_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_145).overflow = false
    rw [c3p145_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_145).overflow = false
    rw [c3p145_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_145).overflow = false
    rw [c3p145_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_145).overflow = false
    rw [c3p145_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_145).overflow = false
    rw [c3p145_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_145).overflow = false
    rw [c3p145_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_145).overflow = false
    rw [c3p145_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_145).overflow = false
    rw [c3p145_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_145).overflow = false
    rw [c3p145_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_145).overflow = false
    rw [c3p145_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_145).overflow = false
    rw [c3p145_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_145).overflow = false
    rw [c3p145_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_145).overflow = false
    rw [c3p145_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_145).overflow = false
    rw [c3p145_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_145).overflow = false
    rw [c3p145_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_145).overflow = false
    rw [c3p145_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_145).overflow = false
    rw [c3p145_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_145).overflow = false
    rw [c3p145_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_145).overflow = false
    rw [c3p145_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_145).overflow = false
    rw [c3p145_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_145).overflow = false
    rw [c3p145_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_145).overflow = false
    rw [c3p145_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_145).overflow = false
    rw [c3p145_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_145).overflow = false
    rw [c3p145_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_145).overflow = false
    rw [c3p145_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_145).overflow = false
    rw [c3p145_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_145).overflow = false
    rw [c3p145_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_145).overflow = false
    rw [c3p145_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_145).overflow = false
    rw [c3p145_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_145).overflow = false
    rw [c3p145_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_145).overflow = false
    rw [c3p145_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_145).overflow = false
    rw [c3p145_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_145) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_145).overflow = false
    rw [c3p145_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 146. -/
def start_3_146 : Level := canon clock3 146

checkpoints c3p146 := sched3 from start_3_146

theorem period_3_146 : Period clock3 146 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_146 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p146_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_146).overflow = false
    rw [c3p146_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_146).overflow = false
    rw [c3p146_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_146).overflow = false
    rw [c3p146_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_146).overflow = false
    rw [c3p146_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_146).overflow = false
    rw [c3p146_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_146).overflow = false
    rw [c3p146_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_146).overflow = false
    rw [c3p146_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_146).overflow = false
    rw [c3p146_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_146).overflow = false
    rw [c3p146_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_146).overflow = false
    rw [c3p146_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_146).overflow = false
    rw [c3p146_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_146).overflow = false
    rw [c3p146_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_146).overflow = false
    rw [c3p146_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_146).overflow = false
    rw [c3p146_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_146).overflow = false
    rw [c3p146_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_146).overflow = false
    rw [c3p146_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_146).overflow = false
    rw [c3p146_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_146).overflow = false
    rw [c3p146_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_146).overflow = false
    rw [c3p146_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_146).overflow = false
    rw [c3p146_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_146).overflow = false
    rw [c3p146_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_146).overflow = false
    rw [c3p146_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_146).overflow = false
    rw [c3p146_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_146).overflow = false
    rw [c3p146_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_146).overflow = false
    rw [c3p146_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_146).overflow = false
    rw [c3p146_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_146).overflow = false
    rw [c3p146_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_146).overflow = false
    rw [c3p146_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_146).overflow = false
    rw [c3p146_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_146).overflow = false
    rw [c3p146_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_146).overflow = false
    rw [c3p146_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_146).overflow = false
    rw [c3p146_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_146).overflow = false
    rw [c3p146_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_146).overflow = false
    rw [c3p146_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_146) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_146).overflow = false
    rw [c3p146_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 147. -/
def start_3_147 : Level := canon clock3 147

checkpoints c3p147 := sched3 from start_3_147

theorem period_3_147 : Period clock3 147 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_147 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p147_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_147).overflow = false
    rw [c3p147_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_147).overflow = false
    rw [c3p147_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_147).overflow = false
    rw [c3p147_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_147).overflow = false
    rw [c3p147_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_147).overflow = false
    rw [c3p147_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_147).overflow = false
    rw [c3p147_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_147).overflow = false
    rw [c3p147_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_147).overflow = false
    rw [c3p147_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_147).overflow = false
    rw [c3p147_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_147).overflow = false
    rw [c3p147_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_147).overflow = false
    rw [c3p147_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_147).overflow = false
    rw [c3p147_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_147).overflow = false
    rw [c3p147_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_147).overflow = false
    rw [c3p147_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_147).overflow = false
    rw [c3p147_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_147).overflow = false
    rw [c3p147_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_147).overflow = false
    rw [c3p147_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_147).overflow = false
    rw [c3p147_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_147).overflow = false
    rw [c3p147_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_147).overflow = false
    rw [c3p147_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_147).overflow = false
    rw [c3p147_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_147).overflow = false
    rw [c3p147_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_147).overflow = false
    rw [c3p147_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_147).overflow = false
    rw [c3p147_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_147).overflow = false
    rw [c3p147_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_147).overflow = false
    rw [c3p147_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_147).overflow = false
    rw [c3p147_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_147).overflow = false
    rw [c3p147_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_147).overflow = false
    rw [c3p147_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_147).overflow = false
    rw [c3p147_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_147).overflow = false
    rw [c3p147_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_147).overflow = false
    rw [c3p147_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_147).overflow = false
    rw [c3p147_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_147).overflow = false
    rw [c3p147_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_147) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_147).overflow = false
    rw [c3p147_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 148. -/
def start_3_148 : Level := canon clock3 148

checkpoints c3p148 := sched3 from start_3_148

theorem period_3_148 : Period clock3 148 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_148 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p148_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_148).overflow = false
    rw [c3p148_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_148).overflow = false
    rw [c3p148_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_148).overflow = false
    rw [c3p148_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_148).overflow = false
    rw [c3p148_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_148).overflow = false
    rw [c3p148_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_148).overflow = false
    rw [c3p148_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_148).overflow = false
    rw [c3p148_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_148).overflow = false
    rw [c3p148_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_148).overflow = false
    rw [c3p148_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_148).overflow = false
    rw [c3p148_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_148).overflow = false
    rw [c3p148_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_148).overflow = false
    rw [c3p148_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_148).overflow = false
    rw [c3p148_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_148).overflow = false
    rw [c3p148_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_148).overflow = false
    rw [c3p148_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_148).overflow = false
    rw [c3p148_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_148).overflow = false
    rw [c3p148_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_148).overflow = false
    rw [c3p148_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_148).overflow = false
    rw [c3p148_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_148).overflow = false
    rw [c3p148_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_148).overflow = false
    rw [c3p148_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_148).overflow = false
    rw [c3p148_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_148).overflow = false
    rw [c3p148_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_148).overflow = false
    rw [c3p148_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_148).overflow = false
    rw [c3p148_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_148).overflow = false
    rw [c3p148_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_148).overflow = false
    rw [c3p148_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_148).overflow = false
    rw [c3p148_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_148).overflow = false
    rw [c3p148_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_148).overflow = false
    rw [c3p148_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_148).overflow = false
    rw [c3p148_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_148).overflow = false
    rw [c3p148_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_148).overflow = false
    rw [c3p148_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_148).overflow = false
    rw [c3p148_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_148) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_148).overflow = false
    rw [c3p148_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 149. -/
def start_3_149 : Level := canon clock3 149

checkpoints c3p149 := sched3 from start_3_149

theorem period_3_149 : Period clock3 149 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_149 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p149_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_149).overflow = false
    rw [c3p149_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_149).overflow = false
    rw [c3p149_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_149).overflow = false
    rw [c3p149_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_149).overflow = false
    rw [c3p149_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_149).overflow = false
    rw [c3p149_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_149).overflow = false
    rw [c3p149_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_149).overflow = false
    rw [c3p149_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_149).overflow = false
    rw [c3p149_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_149).overflow = false
    rw [c3p149_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_149).overflow = false
    rw [c3p149_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_149).overflow = false
    rw [c3p149_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_149).overflow = false
    rw [c3p149_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_149).overflow = false
    rw [c3p149_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_149).overflow = false
    rw [c3p149_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_149).overflow = false
    rw [c3p149_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_149).overflow = false
    rw [c3p149_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_149).overflow = false
    rw [c3p149_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_149).overflow = false
    rw [c3p149_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_149).overflow = false
    rw [c3p149_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_149).overflow = false
    rw [c3p149_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_149).overflow = false
    rw [c3p149_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_149).overflow = false
    rw [c3p149_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_149).overflow = false
    rw [c3p149_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_149).overflow = false
    rw [c3p149_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_149).overflow = false
    rw [c3p149_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_149).overflow = false
    rw [c3p149_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_149).overflow = false
    rw [c3p149_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_149).overflow = false
    rw [c3p149_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_149).overflow = false
    rw [c3p149_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_149).overflow = false
    rw [c3p149_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_149).overflow = false
    rw [c3p149_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_149).overflow = false
    rw [c3p149_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_149).overflow = false
    rw [c3p149_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_149).overflow = false
    rw [c3p149_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_149) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_149).overflow = false
    rw [c3p149_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 150. -/
def start_3_150 : Level := canon clock3 150

checkpoints c3p150 := sched3 from start_3_150

theorem period_3_150 : Period clock3 150 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_150 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p150_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_150).overflow = false
    rw [c3p150_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_150).overflow = false
    rw [c3p150_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_150).overflow = false
    rw [c3p150_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_150).overflow = false
    rw [c3p150_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_150).overflow = false
    rw [c3p150_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_150).overflow = false
    rw [c3p150_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_150).overflow = false
    rw [c3p150_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_150).overflow = false
    rw [c3p150_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_150).overflow = false
    rw [c3p150_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_150).overflow = false
    rw [c3p150_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_150).overflow = false
    rw [c3p150_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_150).overflow = false
    rw [c3p150_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_150).overflow = false
    rw [c3p150_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_150).overflow = false
    rw [c3p150_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_150).overflow = false
    rw [c3p150_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_150).overflow = false
    rw [c3p150_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_150).overflow = false
    rw [c3p150_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_150).overflow = false
    rw [c3p150_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_150).overflow = false
    rw [c3p150_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_150).overflow = false
    rw [c3p150_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_150).overflow = false
    rw [c3p150_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_150).overflow = false
    rw [c3p150_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_150).overflow = false
    rw [c3p150_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_150).overflow = false
    rw [c3p150_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_150).overflow = false
    rw [c3p150_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_150).overflow = false
    rw [c3p150_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_150).overflow = false
    rw [c3p150_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_150).overflow = false
    rw [c3p150_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_150).overflow = false
    rw [c3p150_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_150).overflow = false
    rw [c3p150_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_150).overflow = false
    rw [c3p150_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_150).overflow = false
    rw [c3p150_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_150).overflow = false
    rw [c3p150_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_150).overflow = false
    rw [c3p150_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_150) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_150).overflow = false
    rw [c3p150_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 151. -/
def start_3_151 : Level := canon clock3 151

checkpoints c3p151 := sched3 from start_3_151

theorem period_3_151 : Period clock3 151 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_151 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p151_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_151).overflow = false
    rw [c3p151_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_151).overflow = false
    rw [c3p151_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_151).overflow = false
    rw [c3p151_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_151).overflow = false
    rw [c3p151_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_151).overflow = false
    rw [c3p151_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_151).overflow = false
    rw [c3p151_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_151).overflow = false
    rw [c3p151_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_151).overflow = false
    rw [c3p151_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_151).overflow = false
    rw [c3p151_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_151).overflow = false
    rw [c3p151_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_151).overflow = false
    rw [c3p151_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_151).overflow = false
    rw [c3p151_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_151).overflow = false
    rw [c3p151_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_151).overflow = false
    rw [c3p151_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_151).overflow = false
    rw [c3p151_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_151).overflow = false
    rw [c3p151_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_151).overflow = false
    rw [c3p151_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_151).overflow = false
    rw [c3p151_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_151).overflow = false
    rw [c3p151_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_151).overflow = false
    rw [c3p151_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_151).overflow = false
    rw [c3p151_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_151).overflow = false
    rw [c3p151_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_151).overflow = false
    rw [c3p151_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_151).overflow = false
    rw [c3p151_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_151).overflow = false
    rw [c3p151_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_151).overflow = false
    rw [c3p151_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_151).overflow = false
    rw [c3p151_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_151).overflow = false
    rw [c3p151_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_151).overflow = false
    rw [c3p151_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_151).overflow = false
    rw [c3p151_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_151).overflow = false
    rw [c3p151_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_151).overflow = false
    rw [c3p151_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_151).overflow = false
    rw [c3p151_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_151).overflow = false
    rw [c3p151_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_151) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_151).overflow = false
    rw [c3p151_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 152. -/
def start_3_152 : Level := canon clock3 152

checkpoints c3p152 := sched3 from start_3_152

theorem period_3_152 : Period clock3 152 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_152 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p152_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_152).overflow = false
    rw [c3p152_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_152).overflow = false
    rw [c3p152_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_152).overflow = false
    rw [c3p152_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_152).overflow = false
    rw [c3p152_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_152).overflow = false
    rw [c3p152_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_152).overflow = false
    rw [c3p152_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_152).overflow = false
    rw [c3p152_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_152).overflow = false
    rw [c3p152_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_152).overflow = false
    rw [c3p152_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_152).overflow = false
    rw [c3p152_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_152).overflow = false
    rw [c3p152_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_152).overflow = false
    rw [c3p152_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_152).overflow = false
    rw [c3p152_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_152).overflow = false
    rw [c3p152_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_152).overflow = false
    rw [c3p152_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_152).overflow = false
    rw [c3p152_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_152).overflow = false
    rw [c3p152_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_152).overflow = false
    rw [c3p152_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_152).overflow = false
    rw [c3p152_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_152).overflow = false
    rw [c3p152_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_152).overflow = false
    rw [c3p152_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_152).overflow = false
    rw [c3p152_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_152).overflow = false
    rw [c3p152_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_152).overflow = false
    rw [c3p152_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_152).overflow = false
    rw [c3p152_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_152).overflow = false
    rw [c3p152_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_152).overflow = false
    rw [c3p152_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_152).overflow = false
    rw [c3p152_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_152).overflow = false
    rw [c3p152_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_152).overflow = false
    rw [c3p152_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_152).overflow = false
    rw [c3p152_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_152).overflow = false
    rw [c3p152_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_152).overflow = false
    rw [c3p152_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_152).overflow = false
    rw [c3p152_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_152) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_152).overflow = false
    rw [c3p152_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 153. -/
def start_3_153 : Level := canon clock3 153

checkpoints c3p153 := sched3 from start_3_153

theorem period_3_153 : Period clock3 153 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_153 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p153_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_153).overflow = false
    rw [c3p153_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_153).overflow = false
    rw [c3p153_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_153).overflow = false
    rw [c3p153_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_153).overflow = false
    rw [c3p153_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_153).overflow = false
    rw [c3p153_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_153).overflow = false
    rw [c3p153_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_153).overflow = false
    rw [c3p153_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_153).overflow = false
    rw [c3p153_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_153).overflow = false
    rw [c3p153_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_153).overflow = false
    rw [c3p153_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_153).overflow = false
    rw [c3p153_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_153).overflow = false
    rw [c3p153_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_153).overflow = false
    rw [c3p153_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_153).overflow = false
    rw [c3p153_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_153).overflow = false
    rw [c3p153_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_153).overflow = false
    rw [c3p153_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_153).overflow = false
    rw [c3p153_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_153).overflow = false
    rw [c3p153_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_153).overflow = false
    rw [c3p153_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_153).overflow = false
    rw [c3p153_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_153).overflow = false
    rw [c3p153_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_153).overflow = false
    rw [c3p153_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_153).overflow = false
    rw [c3p153_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_153).overflow = false
    rw [c3p153_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_153).overflow = false
    rw [c3p153_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_153).overflow = false
    rw [c3p153_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_153).overflow = false
    rw [c3p153_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_153).overflow = false
    rw [c3p153_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_153).overflow = false
    rw [c3p153_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_153).overflow = false
    rw [c3p153_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_153).overflow = false
    rw [c3p153_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_153).overflow = false
    rw [c3p153_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_153).overflow = false
    rw [c3p153_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_153).overflow = false
    rw [c3p153_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_153) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_153).overflow = false
    rw [c3p153_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 154. -/
def start_3_154 : Level := canon clock3 154

checkpoints c3p154 := sched3 from start_3_154

theorem period_3_154 : Period clock3 154 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_154 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p154_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_154).overflow = false
    rw [c3p154_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_154).overflow = false
    rw [c3p154_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_154).overflow = false
    rw [c3p154_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_154).overflow = false
    rw [c3p154_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_154).overflow = false
    rw [c3p154_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_154).overflow = false
    rw [c3p154_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_154).overflow = false
    rw [c3p154_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_154).overflow = false
    rw [c3p154_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_154).overflow = false
    rw [c3p154_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_154).overflow = false
    rw [c3p154_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_154).overflow = false
    rw [c3p154_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_154).overflow = false
    rw [c3p154_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_154).overflow = false
    rw [c3p154_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_154).overflow = false
    rw [c3p154_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_154).overflow = false
    rw [c3p154_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_154).overflow = false
    rw [c3p154_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_154).overflow = false
    rw [c3p154_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_154).overflow = false
    rw [c3p154_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_154).overflow = false
    rw [c3p154_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_154).overflow = false
    rw [c3p154_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_154).overflow = false
    rw [c3p154_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_154).overflow = false
    rw [c3p154_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_154).overflow = false
    rw [c3p154_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_154).overflow = false
    rw [c3p154_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_154).overflow = false
    rw [c3p154_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_154).overflow = false
    rw [c3p154_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_154).overflow = false
    rw [c3p154_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_154).overflow = false
    rw [c3p154_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_154).overflow = false
    rw [c3p154_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_154).overflow = false
    rw [c3p154_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_154).overflow = false
    rw [c3p154_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_154).overflow = false
    rw [c3p154_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_154).overflow = false
    rw [c3p154_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_154).overflow = false
    rw [c3p154_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_154) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_154).overflow = false
    rw [c3p154_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 155. -/
def start_3_155 : Level := canon clock3 155

checkpoints c3p155 := sched3 from start_3_155

theorem period_3_155 : Period clock3 155 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_155 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p155_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_155).overflow = false
    rw [c3p155_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_155).overflow = false
    rw [c3p155_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_155).overflow = false
    rw [c3p155_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_155).overflow = false
    rw [c3p155_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_155).overflow = false
    rw [c3p155_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_155).overflow = false
    rw [c3p155_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_155).overflow = false
    rw [c3p155_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_155).overflow = false
    rw [c3p155_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_155).overflow = false
    rw [c3p155_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_155).overflow = false
    rw [c3p155_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_155).overflow = false
    rw [c3p155_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_155).overflow = false
    rw [c3p155_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_155).overflow = false
    rw [c3p155_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_155).overflow = false
    rw [c3p155_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_155).overflow = false
    rw [c3p155_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_155).overflow = false
    rw [c3p155_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_155).overflow = false
    rw [c3p155_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_155).overflow = false
    rw [c3p155_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_155).overflow = false
    rw [c3p155_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_155).overflow = false
    rw [c3p155_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_155).overflow = false
    rw [c3p155_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_155).overflow = false
    rw [c3p155_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_155).overflow = false
    rw [c3p155_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_155).overflow = false
    rw [c3p155_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_155).overflow = false
    rw [c3p155_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_155).overflow = false
    rw [c3p155_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_155).overflow = false
    rw [c3p155_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_155).overflow = false
    rw [c3p155_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_155).overflow = false
    rw [c3p155_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_155).overflow = false
    rw [c3p155_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_155).overflow = false
    rw [c3p155_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_155).overflow = false
    rw [c3p155_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_155).overflow = false
    rw [c3p155_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_155).overflow = false
    rw [c3p155_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_155) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_155).overflow = false
    rw [c3p155_run_35]
    circuit_decide

theorem periods_3_144 (j : ℕ) (h1 : 144 ≤ j) (h2 : j < 156) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_144, period_3_145, period_3_146, period_3_147, period_3_148, period_3_149,
    period_3_150, period_3_151, period_3_152, period_3_153, period_3_154, period_3_155]

assert_standard_axioms periods_3_144

end Redstone.Exhaustive.HopperClock
