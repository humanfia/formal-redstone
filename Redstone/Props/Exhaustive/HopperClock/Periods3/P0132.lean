import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `132 ≤ j < 144` (`periods_3_132`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 132. -/
def start_3_132 : Level := canon clock3 132

checkpoints c3p132 := sched3 from start_3_132

theorem period_3_132 : Period clock3 132 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_132 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p132_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_132).overflow = false
    rw [c3p132_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_132).overflow = false
    rw [c3p132_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_132).overflow = false
    rw [c3p132_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_132).overflow = false
    rw [c3p132_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_132).overflow = false
    rw [c3p132_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_132).overflow = false
    rw [c3p132_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_132).overflow = false
    rw [c3p132_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_132).overflow = false
    rw [c3p132_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_132).overflow = false
    rw [c3p132_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_132).overflow = false
    rw [c3p132_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_132).overflow = false
    rw [c3p132_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_132).overflow = false
    rw [c3p132_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_132).overflow = false
    rw [c3p132_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_132).overflow = false
    rw [c3p132_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_132).overflow = false
    rw [c3p132_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_132).overflow = false
    rw [c3p132_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_132).overflow = false
    rw [c3p132_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_132).overflow = false
    rw [c3p132_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_132).overflow = false
    rw [c3p132_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_132).overflow = false
    rw [c3p132_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_132).overflow = false
    rw [c3p132_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_132).overflow = false
    rw [c3p132_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_132).overflow = false
    rw [c3p132_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_132).overflow = false
    rw [c3p132_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_132).overflow = false
    rw [c3p132_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_132).overflow = false
    rw [c3p132_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_132).overflow = false
    rw [c3p132_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_132).overflow = false
    rw [c3p132_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_132).overflow = false
    rw [c3p132_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_132).overflow = false
    rw [c3p132_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_132).overflow = false
    rw [c3p132_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_132).overflow = false
    rw [c3p132_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_132).overflow = false
    rw [c3p132_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_132).overflow = false
    rw [c3p132_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_132) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_132).overflow = false
    rw [c3p132_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 133. -/
def start_3_133 : Level := canon clock3 133

checkpoints c3p133 := sched3 from start_3_133

theorem period_3_133 : Period clock3 133 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_133 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p133_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_133).overflow = false
    rw [c3p133_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_133).overflow = false
    rw [c3p133_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_133).overflow = false
    rw [c3p133_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_133).overflow = false
    rw [c3p133_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_133).overflow = false
    rw [c3p133_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_133).overflow = false
    rw [c3p133_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_133).overflow = false
    rw [c3p133_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_133).overflow = false
    rw [c3p133_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_133).overflow = false
    rw [c3p133_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_133).overflow = false
    rw [c3p133_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_133).overflow = false
    rw [c3p133_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_133).overflow = false
    rw [c3p133_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_133).overflow = false
    rw [c3p133_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_133).overflow = false
    rw [c3p133_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_133).overflow = false
    rw [c3p133_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_133).overflow = false
    rw [c3p133_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_133).overflow = false
    rw [c3p133_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_133).overflow = false
    rw [c3p133_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_133).overflow = false
    rw [c3p133_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_133).overflow = false
    rw [c3p133_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_133).overflow = false
    rw [c3p133_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_133).overflow = false
    rw [c3p133_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_133).overflow = false
    rw [c3p133_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_133).overflow = false
    rw [c3p133_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_133).overflow = false
    rw [c3p133_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_133).overflow = false
    rw [c3p133_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_133).overflow = false
    rw [c3p133_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_133).overflow = false
    rw [c3p133_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_133).overflow = false
    rw [c3p133_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_133).overflow = false
    rw [c3p133_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_133).overflow = false
    rw [c3p133_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_133).overflow = false
    rw [c3p133_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_133).overflow = false
    rw [c3p133_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_133).overflow = false
    rw [c3p133_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_133) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_133).overflow = false
    rw [c3p133_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 134. -/
def start_3_134 : Level := canon clock3 134

checkpoints c3p134 := sched3 from start_3_134

theorem period_3_134 : Period clock3 134 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_134 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p134_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_134).overflow = false
    rw [c3p134_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_134).overflow = false
    rw [c3p134_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_134).overflow = false
    rw [c3p134_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_134).overflow = false
    rw [c3p134_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_134).overflow = false
    rw [c3p134_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_134).overflow = false
    rw [c3p134_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_134).overflow = false
    rw [c3p134_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_134).overflow = false
    rw [c3p134_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_134).overflow = false
    rw [c3p134_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_134).overflow = false
    rw [c3p134_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_134).overflow = false
    rw [c3p134_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_134).overflow = false
    rw [c3p134_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_134).overflow = false
    rw [c3p134_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_134).overflow = false
    rw [c3p134_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_134).overflow = false
    rw [c3p134_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_134).overflow = false
    rw [c3p134_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_134).overflow = false
    rw [c3p134_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_134).overflow = false
    rw [c3p134_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_134).overflow = false
    rw [c3p134_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_134).overflow = false
    rw [c3p134_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_134).overflow = false
    rw [c3p134_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_134).overflow = false
    rw [c3p134_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_134).overflow = false
    rw [c3p134_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_134).overflow = false
    rw [c3p134_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_134).overflow = false
    rw [c3p134_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_134).overflow = false
    rw [c3p134_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_134).overflow = false
    rw [c3p134_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_134).overflow = false
    rw [c3p134_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_134).overflow = false
    rw [c3p134_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_134).overflow = false
    rw [c3p134_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_134).overflow = false
    rw [c3p134_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_134).overflow = false
    rw [c3p134_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_134).overflow = false
    rw [c3p134_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_134).overflow = false
    rw [c3p134_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_134) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_134).overflow = false
    rw [c3p134_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 135. -/
def start_3_135 : Level := canon clock3 135

checkpoints c3p135 := sched3 from start_3_135

theorem period_3_135 : Period clock3 135 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_135 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p135_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_135).overflow = false
    rw [c3p135_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_135).overflow = false
    rw [c3p135_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_135).overflow = false
    rw [c3p135_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_135).overflow = false
    rw [c3p135_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_135).overflow = false
    rw [c3p135_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_135).overflow = false
    rw [c3p135_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_135).overflow = false
    rw [c3p135_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_135).overflow = false
    rw [c3p135_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_135).overflow = false
    rw [c3p135_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_135).overflow = false
    rw [c3p135_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_135).overflow = false
    rw [c3p135_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_135).overflow = false
    rw [c3p135_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_135).overflow = false
    rw [c3p135_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_135).overflow = false
    rw [c3p135_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_135).overflow = false
    rw [c3p135_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_135).overflow = false
    rw [c3p135_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_135).overflow = false
    rw [c3p135_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_135).overflow = false
    rw [c3p135_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_135).overflow = false
    rw [c3p135_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_135).overflow = false
    rw [c3p135_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_135).overflow = false
    rw [c3p135_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_135).overflow = false
    rw [c3p135_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_135).overflow = false
    rw [c3p135_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_135).overflow = false
    rw [c3p135_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_135).overflow = false
    rw [c3p135_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_135).overflow = false
    rw [c3p135_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_135).overflow = false
    rw [c3p135_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_135).overflow = false
    rw [c3p135_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_135).overflow = false
    rw [c3p135_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_135).overflow = false
    rw [c3p135_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_135).overflow = false
    rw [c3p135_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_135).overflow = false
    rw [c3p135_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_135).overflow = false
    rw [c3p135_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_135).overflow = false
    rw [c3p135_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_135) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_135).overflow = false
    rw [c3p135_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 136. -/
def start_3_136 : Level := canon clock3 136

checkpoints c3p136 := sched3 from start_3_136

theorem period_3_136 : Period clock3 136 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_136 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p136_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_136).overflow = false
    rw [c3p136_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_136).overflow = false
    rw [c3p136_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_136).overflow = false
    rw [c3p136_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_136).overflow = false
    rw [c3p136_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_136).overflow = false
    rw [c3p136_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_136).overflow = false
    rw [c3p136_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_136).overflow = false
    rw [c3p136_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_136).overflow = false
    rw [c3p136_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_136).overflow = false
    rw [c3p136_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_136).overflow = false
    rw [c3p136_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_136).overflow = false
    rw [c3p136_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_136).overflow = false
    rw [c3p136_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_136).overflow = false
    rw [c3p136_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_136).overflow = false
    rw [c3p136_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_136).overflow = false
    rw [c3p136_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_136).overflow = false
    rw [c3p136_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_136).overflow = false
    rw [c3p136_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_136).overflow = false
    rw [c3p136_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_136).overflow = false
    rw [c3p136_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_136).overflow = false
    rw [c3p136_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_136).overflow = false
    rw [c3p136_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_136).overflow = false
    rw [c3p136_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_136).overflow = false
    rw [c3p136_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_136).overflow = false
    rw [c3p136_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_136).overflow = false
    rw [c3p136_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_136).overflow = false
    rw [c3p136_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_136).overflow = false
    rw [c3p136_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_136).overflow = false
    rw [c3p136_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_136).overflow = false
    rw [c3p136_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_136).overflow = false
    rw [c3p136_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_136).overflow = false
    rw [c3p136_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_136).overflow = false
    rw [c3p136_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_136).overflow = false
    rw [c3p136_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_136).overflow = false
    rw [c3p136_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_136) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_136).overflow = false
    rw [c3p136_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 137. -/
def start_3_137 : Level := canon clock3 137

checkpoints c3p137 := sched3 from start_3_137

theorem period_3_137 : Period clock3 137 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_137 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p137_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_137).overflow = false
    rw [c3p137_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_137).overflow = false
    rw [c3p137_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_137).overflow = false
    rw [c3p137_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_137).overflow = false
    rw [c3p137_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_137).overflow = false
    rw [c3p137_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_137).overflow = false
    rw [c3p137_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_137).overflow = false
    rw [c3p137_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_137).overflow = false
    rw [c3p137_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_137).overflow = false
    rw [c3p137_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_137).overflow = false
    rw [c3p137_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_137).overflow = false
    rw [c3p137_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_137).overflow = false
    rw [c3p137_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_137).overflow = false
    rw [c3p137_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_137).overflow = false
    rw [c3p137_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_137).overflow = false
    rw [c3p137_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_137).overflow = false
    rw [c3p137_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_137).overflow = false
    rw [c3p137_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_137).overflow = false
    rw [c3p137_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_137).overflow = false
    rw [c3p137_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_137).overflow = false
    rw [c3p137_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_137).overflow = false
    rw [c3p137_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_137).overflow = false
    rw [c3p137_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_137).overflow = false
    rw [c3p137_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_137).overflow = false
    rw [c3p137_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_137).overflow = false
    rw [c3p137_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_137).overflow = false
    rw [c3p137_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_137).overflow = false
    rw [c3p137_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_137).overflow = false
    rw [c3p137_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_137).overflow = false
    rw [c3p137_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_137).overflow = false
    rw [c3p137_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_137).overflow = false
    rw [c3p137_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_137).overflow = false
    rw [c3p137_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_137).overflow = false
    rw [c3p137_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_137).overflow = false
    rw [c3p137_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_137) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_137).overflow = false
    rw [c3p137_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 138. -/
def start_3_138 : Level := canon clock3 138

checkpoints c3p138 := sched3 from start_3_138

theorem period_3_138 : Period clock3 138 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_138 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p138_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_138).overflow = false
    rw [c3p138_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_138).overflow = false
    rw [c3p138_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_138).overflow = false
    rw [c3p138_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_138).overflow = false
    rw [c3p138_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_138).overflow = false
    rw [c3p138_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_138).overflow = false
    rw [c3p138_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_138).overflow = false
    rw [c3p138_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_138).overflow = false
    rw [c3p138_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_138).overflow = false
    rw [c3p138_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_138).overflow = false
    rw [c3p138_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_138).overflow = false
    rw [c3p138_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_138).overflow = false
    rw [c3p138_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_138).overflow = false
    rw [c3p138_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_138).overflow = false
    rw [c3p138_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_138).overflow = false
    rw [c3p138_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_138).overflow = false
    rw [c3p138_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_138).overflow = false
    rw [c3p138_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_138).overflow = false
    rw [c3p138_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_138).overflow = false
    rw [c3p138_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_138).overflow = false
    rw [c3p138_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_138).overflow = false
    rw [c3p138_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_138).overflow = false
    rw [c3p138_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_138).overflow = false
    rw [c3p138_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_138).overflow = false
    rw [c3p138_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_138).overflow = false
    rw [c3p138_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_138).overflow = false
    rw [c3p138_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_138).overflow = false
    rw [c3p138_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_138).overflow = false
    rw [c3p138_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_138).overflow = false
    rw [c3p138_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_138).overflow = false
    rw [c3p138_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_138).overflow = false
    rw [c3p138_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_138).overflow = false
    rw [c3p138_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_138).overflow = false
    rw [c3p138_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_138).overflow = false
    rw [c3p138_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_138) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_138).overflow = false
    rw [c3p138_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 139. -/
def start_3_139 : Level := canon clock3 139

checkpoints c3p139 := sched3 from start_3_139

theorem period_3_139 : Period clock3 139 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_139 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p139_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_139).overflow = false
    rw [c3p139_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_139).overflow = false
    rw [c3p139_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_139).overflow = false
    rw [c3p139_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_139).overflow = false
    rw [c3p139_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_139).overflow = false
    rw [c3p139_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_139).overflow = false
    rw [c3p139_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_139).overflow = false
    rw [c3p139_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_139).overflow = false
    rw [c3p139_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_139).overflow = false
    rw [c3p139_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_139).overflow = false
    rw [c3p139_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_139).overflow = false
    rw [c3p139_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_139).overflow = false
    rw [c3p139_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_139).overflow = false
    rw [c3p139_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_139).overflow = false
    rw [c3p139_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_139).overflow = false
    rw [c3p139_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_139).overflow = false
    rw [c3p139_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_139).overflow = false
    rw [c3p139_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_139).overflow = false
    rw [c3p139_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_139).overflow = false
    rw [c3p139_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_139).overflow = false
    rw [c3p139_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_139).overflow = false
    rw [c3p139_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_139).overflow = false
    rw [c3p139_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_139).overflow = false
    rw [c3p139_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_139).overflow = false
    rw [c3p139_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_139).overflow = false
    rw [c3p139_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_139).overflow = false
    rw [c3p139_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_139).overflow = false
    rw [c3p139_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_139).overflow = false
    rw [c3p139_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_139).overflow = false
    rw [c3p139_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_139).overflow = false
    rw [c3p139_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_139).overflow = false
    rw [c3p139_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_139).overflow = false
    rw [c3p139_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_139).overflow = false
    rw [c3p139_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_139).overflow = false
    rw [c3p139_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_139) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_139).overflow = false
    rw [c3p139_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 140. -/
def start_3_140 : Level := canon clock3 140

checkpoints c3p140 := sched3 from start_3_140

theorem period_3_140 : Period clock3 140 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_140 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p140_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_140).overflow = false
    rw [c3p140_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_140).overflow = false
    rw [c3p140_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_140).overflow = false
    rw [c3p140_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_140).overflow = false
    rw [c3p140_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_140).overflow = false
    rw [c3p140_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_140).overflow = false
    rw [c3p140_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_140).overflow = false
    rw [c3p140_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_140).overflow = false
    rw [c3p140_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_140).overflow = false
    rw [c3p140_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_140).overflow = false
    rw [c3p140_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_140).overflow = false
    rw [c3p140_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_140).overflow = false
    rw [c3p140_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_140).overflow = false
    rw [c3p140_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_140).overflow = false
    rw [c3p140_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_140).overflow = false
    rw [c3p140_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_140).overflow = false
    rw [c3p140_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_140).overflow = false
    rw [c3p140_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_140).overflow = false
    rw [c3p140_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_140).overflow = false
    rw [c3p140_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_140).overflow = false
    rw [c3p140_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_140).overflow = false
    rw [c3p140_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_140).overflow = false
    rw [c3p140_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_140).overflow = false
    rw [c3p140_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_140).overflow = false
    rw [c3p140_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_140).overflow = false
    rw [c3p140_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_140).overflow = false
    rw [c3p140_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_140).overflow = false
    rw [c3p140_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_140).overflow = false
    rw [c3p140_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_140).overflow = false
    rw [c3p140_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_140).overflow = false
    rw [c3p140_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_140).overflow = false
    rw [c3p140_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_140).overflow = false
    rw [c3p140_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_140).overflow = false
    rw [c3p140_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_140).overflow = false
    rw [c3p140_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_140) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_140).overflow = false
    rw [c3p140_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 141. -/
def start_3_141 : Level := canon clock3 141

checkpoints c3p141 := sched3 from start_3_141

theorem period_3_141 : Period clock3 141 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_141 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p141_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_141).overflow = false
    rw [c3p141_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_141).overflow = false
    rw [c3p141_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_141).overflow = false
    rw [c3p141_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_141).overflow = false
    rw [c3p141_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_141).overflow = false
    rw [c3p141_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_141).overflow = false
    rw [c3p141_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_141).overflow = false
    rw [c3p141_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_141).overflow = false
    rw [c3p141_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_141).overflow = false
    rw [c3p141_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_141).overflow = false
    rw [c3p141_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_141).overflow = false
    rw [c3p141_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_141).overflow = false
    rw [c3p141_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_141).overflow = false
    rw [c3p141_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_141).overflow = false
    rw [c3p141_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_141).overflow = false
    rw [c3p141_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_141).overflow = false
    rw [c3p141_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_141).overflow = false
    rw [c3p141_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_141).overflow = false
    rw [c3p141_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_141).overflow = false
    rw [c3p141_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_141).overflow = false
    rw [c3p141_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_141).overflow = false
    rw [c3p141_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_141).overflow = false
    rw [c3p141_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_141).overflow = false
    rw [c3p141_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_141).overflow = false
    rw [c3p141_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_141).overflow = false
    rw [c3p141_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_141).overflow = false
    rw [c3p141_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_141).overflow = false
    rw [c3p141_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_141).overflow = false
    rw [c3p141_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_141).overflow = false
    rw [c3p141_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_141).overflow = false
    rw [c3p141_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_141).overflow = false
    rw [c3p141_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_141).overflow = false
    rw [c3p141_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_141).overflow = false
    rw [c3p141_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_141).overflow = false
    rw [c3p141_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_141) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_141).overflow = false
    rw [c3p141_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 142. -/
def start_3_142 : Level := canon clock3 142

checkpoints c3p142 := sched3 from start_3_142

theorem period_3_142 : Period clock3 142 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_142 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p142_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_142).overflow = false
    rw [c3p142_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_142).overflow = false
    rw [c3p142_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_142).overflow = false
    rw [c3p142_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_142).overflow = false
    rw [c3p142_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_142).overflow = false
    rw [c3p142_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_142).overflow = false
    rw [c3p142_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_142).overflow = false
    rw [c3p142_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_142).overflow = false
    rw [c3p142_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_142).overflow = false
    rw [c3p142_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_142).overflow = false
    rw [c3p142_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_142).overflow = false
    rw [c3p142_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_142).overflow = false
    rw [c3p142_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_142).overflow = false
    rw [c3p142_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_142).overflow = false
    rw [c3p142_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_142).overflow = false
    rw [c3p142_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_142).overflow = false
    rw [c3p142_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_142).overflow = false
    rw [c3p142_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_142).overflow = false
    rw [c3p142_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_142).overflow = false
    rw [c3p142_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_142).overflow = false
    rw [c3p142_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_142).overflow = false
    rw [c3p142_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_142).overflow = false
    rw [c3p142_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_142).overflow = false
    rw [c3p142_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_142).overflow = false
    rw [c3p142_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_142).overflow = false
    rw [c3p142_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_142).overflow = false
    rw [c3p142_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_142).overflow = false
    rw [c3p142_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_142).overflow = false
    rw [c3p142_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_142).overflow = false
    rw [c3p142_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_142).overflow = false
    rw [c3p142_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_142).overflow = false
    rw [c3p142_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_142).overflow = false
    rw [c3p142_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_142).overflow = false
    rw [c3p142_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_142).overflow = false
    rw [c3p142_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_142) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_142).overflow = false
    rw [c3p142_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 143. -/
def start_3_143 : Level := canon clock3 143

checkpoints c3p143 := sched3 from start_3_143

theorem period_3_143 : Period clock3 143 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_143 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p143_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_143).overflow = false
    rw [c3p143_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_143).overflow = false
    rw [c3p143_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_143).overflow = false
    rw [c3p143_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_143).overflow = false
    rw [c3p143_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_143).overflow = false
    rw [c3p143_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_143).overflow = false
    rw [c3p143_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_143).overflow = false
    rw [c3p143_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_143).overflow = false
    rw [c3p143_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_143).overflow = false
    rw [c3p143_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_143).overflow = false
    rw [c3p143_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_143).overflow = false
    rw [c3p143_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_143).overflow = false
    rw [c3p143_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_143).overflow = false
    rw [c3p143_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_143).overflow = false
    rw [c3p143_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_143).overflow = false
    rw [c3p143_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_143).overflow = false
    rw [c3p143_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_143).overflow = false
    rw [c3p143_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_143).overflow = false
    rw [c3p143_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_143).overflow = false
    rw [c3p143_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_143).overflow = false
    rw [c3p143_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_143).overflow = false
    rw [c3p143_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_143).overflow = false
    rw [c3p143_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_143).overflow = false
    rw [c3p143_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_143).overflow = false
    rw [c3p143_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_143).overflow = false
    rw [c3p143_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_143).overflow = false
    rw [c3p143_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_143).overflow = false
    rw [c3p143_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_143).overflow = false
    rw [c3p143_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_143).overflow = false
    rw [c3p143_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_143).overflow = false
    rw [c3p143_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_143).overflow = false
    rw [c3p143_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_143).overflow = false
    rw [c3p143_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_143).overflow = false
    rw [c3p143_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_143).overflow = false
    rw [c3p143_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_143) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_143).overflow = false
    rw [c3p143_run_35]
    circuit_decide

theorem periods_3_132 (j : ℕ) (h1 : 132 ≤ j) (h2 : j < 144) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_132, period_3_133, period_3_134, period_3_135, period_3_136, period_3_137,
    period_3_138, period_3_139, period_3_140, period_3_141, period_3_142, period_3_143]

assert_standard_axioms periods_3_132

end Redstone.Exhaustive.HopperClock
