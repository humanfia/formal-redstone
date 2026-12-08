import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `96 ≤ j < 108` (`periods_3_96`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 96. -/
def start_3_96 : Level := canon clock3 96

checkpoints c3p96 := sched3 from start_3_96

theorem period_3_96 : Period clock3 96 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_96 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p96_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_96).overflow = false
    rw [c3p96_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_96).overflow = false
    rw [c3p96_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_96).overflow = false
    rw [c3p96_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_96).overflow = false
    rw [c3p96_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_96).overflow = false
    rw [c3p96_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_96).overflow = false
    rw [c3p96_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_96).overflow = false
    rw [c3p96_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_96).overflow = false
    rw [c3p96_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_96).overflow = false
    rw [c3p96_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_96).overflow = false
    rw [c3p96_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_96).overflow = false
    rw [c3p96_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_96).overflow = false
    rw [c3p96_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_96).overflow = false
    rw [c3p96_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_96).overflow = false
    rw [c3p96_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_96).overflow = false
    rw [c3p96_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_96).overflow = false
    rw [c3p96_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_96).overflow = false
    rw [c3p96_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_96).overflow = false
    rw [c3p96_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_96).overflow = false
    rw [c3p96_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_96).overflow = false
    rw [c3p96_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_96).overflow = false
    rw [c3p96_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_96).overflow = false
    rw [c3p96_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_96).overflow = false
    rw [c3p96_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_96).overflow = false
    rw [c3p96_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_96).overflow = false
    rw [c3p96_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_96).overflow = false
    rw [c3p96_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_96).overflow = false
    rw [c3p96_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_96).overflow = false
    rw [c3p96_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_96).overflow = false
    rw [c3p96_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_96).overflow = false
    rw [c3p96_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_96).overflow = false
    rw [c3p96_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_96).overflow = false
    rw [c3p96_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_96).overflow = false
    rw [c3p96_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_96).overflow = false
    rw [c3p96_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_96) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_96).overflow = false
    rw [c3p96_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 97. -/
def start_3_97 : Level := canon clock3 97

checkpoints c3p97 := sched3 from start_3_97

theorem period_3_97 : Period clock3 97 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_97 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p97_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_97).overflow = false
    rw [c3p97_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_97).overflow = false
    rw [c3p97_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_97).overflow = false
    rw [c3p97_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_97).overflow = false
    rw [c3p97_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_97).overflow = false
    rw [c3p97_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_97).overflow = false
    rw [c3p97_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_97).overflow = false
    rw [c3p97_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_97).overflow = false
    rw [c3p97_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_97).overflow = false
    rw [c3p97_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_97).overflow = false
    rw [c3p97_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_97).overflow = false
    rw [c3p97_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_97).overflow = false
    rw [c3p97_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_97).overflow = false
    rw [c3p97_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_97).overflow = false
    rw [c3p97_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_97).overflow = false
    rw [c3p97_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_97).overflow = false
    rw [c3p97_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_97).overflow = false
    rw [c3p97_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_97).overflow = false
    rw [c3p97_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_97).overflow = false
    rw [c3p97_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_97).overflow = false
    rw [c3p97_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_97).overflow = false
    rw [c3p97_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_97).overflow = false
    rw [c3p97_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_97).overflow = false
    rw [c3p97_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_97).overflow = false
    rw [c3p97_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_97).overflow = false
    rw [c3p97_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_97).overflow = false
    rw [c3p97_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_97).overflow = false
    rw [c3p97_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_97).overflow = false
    rw [c3p97_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_97).overflow = false
    rw [c3p97_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_97).overflow = false
    rw [c3p97_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_97).overflow = false
    rw [c3p97_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_97).overflow = false
    rw [c3p97_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_97).overflow = false
    rw [c3p97_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_97).overflow = false
    rw [c3p97_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_97) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_97).overflow = false
    rw [c3p97_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 98. -/
def start_3_98 : Level := canon clock3 98

checkpoints c3p98 := sched3 from start_3_98

theorem period_3_98 : Period clock3 98 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_98 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p98_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_98).overflow = false
    rw [c3p98_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_98).overflow = false
    rw [c3p98_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_98).overflow = false
    rw [c3p98_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_98).overflow = false
    rw [c3p98_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_98).overflow = false
    rw [c3p98_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_98).overflow = false
    rw [c3p98_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_98).overflow = false
    rw [c3p98_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_98).overflow = false
    rw [c3p98_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_98).overflow = false
    rw [c3p98_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_98).overflow = false
    rw [c3p98_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_98).overflow = false
    rw [c3p98_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_98).overflow = false
    rw [c3p98_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_98).overflow = false
    rw [c3p98_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_98).overflow = false
    rw [c3p98_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_98).overflow = false
    rw [c3p98_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_98).overflow = false
    rw [c3p98_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_98).overflow = false
    rw [c3p98_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_98).overflow = false
    rw [c3p98_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_98).overflow = false
    rw [c3p98_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_98).overflow = false
    rw [c3p98_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_98).overflow = false
    rw [c3p98_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_98).overflow = false
    rw [c3p98_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_98).overflow = false
    rw [c3p98_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_98).overflow = false
    rw [c3p98_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_98).overflow = false
    rw [c3p98_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_98).overflow = false
    rw [c3p98_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_98).overflow = false
    rw [c3p98_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_98).overflow = false
    rw [c3p98_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_98).overflow = false
    rw [c3p98_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_98).overflow = false
    rw [c3p98_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_98).overflow = false
    rw [c3p98_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_98).overflow = false
    rw [c3p98_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_98).overflow = false
    rw [c3p98_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_98).overflow = false
    rw [c3p98_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_98) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_98).overflow = false
    rw [c3p98_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 99. -/
def start_3_99 : Level := canon clock3 99

checkpoints c3p99 := sched3 from start_3_99

theorem period_3_99 : Period clock3 99 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_99 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p99_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_99).overflow = false
    rw [c3p99_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_99).overflow = false
    rw [c3p99_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_99).overflow = false
    rw [c3p99_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_99).overflow = false
    rw [c3p99_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_99).overflow = false
    rw [c3p99_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_99).overflow = false
    rw [c3p99_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_99).overflow = false
    rw [c3p99_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_99).overflow = false
    rw [c3p99_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_99).overflow = false
    rw [c3p99_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_99).overflow = false
    rw [c3p99_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_99).overflow = false
    rw [c3p99_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_99).overflow = false
    rw [c3p99_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_99).overflow = false
    rw [c3p99_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_99).overflow = false
    rw [c3p99_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_99).overflow = false
    rw [c3p99_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_99).overflow = false
    rw [c3p99_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_99).overflow = false
    rw [c3p99_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_99).overflow = false
    rw [c3p99_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_99).overflow = false
    rw [c3p99_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_99).overflow = false
    rw [c3p99_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_99).overflow = false
    rw [c3p99_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_99).overflow = false
    rw [c3p99_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_99).overflow = false
    rw [c3p99_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_99).overflow = false
    rw [c3p99_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_99).overflow = false
    rw [c3p99_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_99).overflow = false
    rw [c3p99_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_99).overflow = false
    rw [c3p99_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_99).overflow = false
    rw [c3p99_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_99).overflow = false
    rw [c3p99_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_99).overflow = false
    rw [c3p99_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_99).overflow = false
    rw [c3p99_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_99).overflow = false
    rw [c3p99_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_99).overflow = false
    rw [c3p99_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_99).overflow = false
    rw [c3p99_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_99) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_99).overflow = false
    rw [c3p99_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 100. -/
def start_3_100 : Level := canon clock3 100

checkpoints c3p100 := sched3 from start_3_100

theorem period_3_100 : Period clock3 100 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_100 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p100_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_100).overflow = false
    rw [c3p100_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_100).overflow = false
    rw [c3p100_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_100).overflow = false
    rw [c3p100_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_100).overflow = false
    rw [c3p100_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_100).overflow = false
    rw [c3p100_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_100).overflow = false
    rw [c3p100_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_100).overflow = false
    rw [c3p100_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_100).overflow = false
    rw [c3p100_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_100).overflow = false
    rw [c3p100_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_100).overflow = false
    rw [c3p100_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_100).overflow = false
    rw [c3p100_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_100).overflow = false
    rw [c3p100_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_100).overflow = false
    rw [c3p100_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_100).overflow = false
    rw [c3p100_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_100).overflow = false
    rw [c3p100_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_100).overflow = false
    rw [c3p100_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_100).overflow = false
    rw [c3p100_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_100).overflow = false
    rw [c3p100_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_100).overflow = false
    rw [c3p100_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_100).overflow = false
    rw [c3p100_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_100).overflow = false
    rw [c3p100_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_100).overflow = false
    rw [c3p100_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_100).overflow = false
    rw [c3p100_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_100).overflow = false
    rw [c3p100_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_100).overflow = false
    rw [c3p100_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_100).overflow = false
    rw [c3p100_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_100).overflow = false
    rw [c3p100_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_100).overflow = false
    rw [c3p100_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_100).overflow = false
    rw [c3p100_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_100).overflow = false
    rw [c3p100_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_100).overflow = false
    rw [c3p100_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_100).overflow = false
    rw [c3p100_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_100).overflow = false
    rw [c3p100_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_100).overflow = false
    rw [c3p100_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_100) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_100).overflow = false
    rw [c3p100_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 101. -/
def start_3_101 : Level := canon clock3 101

checkpoints c3p101 := sched3 from start_3_101

theorem period_3_101 : Period clock3 101 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_101 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p101_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_101).overflow = false
    rw [c3p101_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_101).overflow = false
    rw [c3p101_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_101).overflow = false
    rw [c3p101_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_101).overflow = false
    rw [c3p101_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_101).overflow = false
    rw [c3p101_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_101).overflow = false
    rw [c3p101_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_101).overflow = false
    rw [c3p101_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_101).overflow = false
    rw [c3p101_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_101).overflow = false
    rw [c3p101_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_101).overflow = false
    rw [c3p101_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_101).overflow = false
    rw [c3p101_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_101).overflow = false
    rw [c3p101_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_101).overflow = false
    rw [c3p101_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_101).overflow = false
    rw [c3p101_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_101).overflow = false
    rw [c3p101_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_101).overflow = false
    rw [c3p101_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_101).overflow = false
    rw [c3p101_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_101).overflow = false
    rw [c3p101_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_101).overflow = false
    rw [c3p101_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_101).overflow = false
    rw [c3p101_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_101).overflow = false
    rw [c3p101_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_101).overflow = false
    rw [c3p101_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_101).overflow = false
    rw [c3p101_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_101).overflow = false
    rw [c3p101_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_101).overflow = false
    rw [c3p101_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_101).overflow = false
    rw [c3p101_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_101).overflow = false
    rw [c3p101_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_101).overflow = false
    rw [c3p101_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_101).overflow = false
    rw [c3p101_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_101).overflow = false
    rw [c3p101_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_101).overflow = false
    rw [c3p101_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_101).overflow = false
    rw [c3p101_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_101).overflow = false
    rw [c3p101_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_101).overflow = false
    rw [c3p101_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_101) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_101).overflow = false
    rw [c3p101_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 102. -/
def start_3_102 : Level := canon clock3 102

checkpoints c3p102 := sched3 from start_3_102

theorem period_3_102 : Period clock3 102 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_102 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p102_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_102).overflow = false
    rw [c3p102_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_102).overflow = false
    rw [c3p102_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_102).overflow = false
    rw [c3p102_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_102).overflow = false
    rw [c3p102_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_102).overflow = false
    rw [c3p102_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_102).overflow = false
    rw [c3p102_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_102).overflow = false
    rw [c3p102_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_102).overflow = false
    rw [c3p102_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_102).overflow = false
    rw [c3p102_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_102).overflow = false
    rw [c3p102_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_102).overflow = false
    rw [c3p102_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_102).overflow = false
    rw [c3p102_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_102).overflow = false
    rw [c3p102_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_102).overflow = false
    rw [c3p102_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_102).overflow = false
    rw [c3p102_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_102).overflow = false
    rw [c3p102_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_102).overflow = false
    rw [c3p102_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_102).overflow = false
    rw [c3p102_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_102).overflow = false
    rw [c3p102_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_102).overflow = false
    rw [c3p102_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_102).overflow = false
    rw [c3p102_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_102).overflow = false
    rw [c3p102_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_102).overflow = false
    rw [c3p102_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_102).overflow = false
    rw [c3p102_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_102).overflow = false
    rw [c3p102_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_102).overflow = false
    rw [c3p102_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_102).overflow = false
    rw [c3p102_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_102).overflow = false
    rw [c3p102_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_102).overflow = false
    rw [c3p102_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_102).overflow = false
    rw [c3p102_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_102).overflow = false
    rw [c3p102_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_102).overflow = false
    rw [c3p102_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_102).overflow = false
    rw [c3p102_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_102).overflow = false
    rw [c3p102_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_102) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_102).overflow = false
    rw [c3p102_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 103. -/
def start_3_103 : Level := canon clock3 103

checkpoints c3p103 := sched3 from start_3_103

theorem period_3_103 : Period clock3 103 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_103 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p103_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_103).overflow = false
    rw [c3p103_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_103).overflow = false
    rw [c3p103_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_103).overflow = false
    rw [c3p103_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_103).overflow = false
    rw [c3p103_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_103).overflow = false
    rw [c3p103_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_103).overflow = false
    rw [c3p103_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_103).overflow = false
    rw [c3p103_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_103).overflow = false
    rw [c3p103_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_103).overflow = false
    rw [c3p103_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_103).overflow = false
    rw [c3p103_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_103).overflow = false
    rw [c3p103_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_103).overflow = false
    rw [c3p103_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_103).overflow = false
    rw [c3p103_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_103).overflow = false
    rw [c3p103_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_103).overflow = false
    rw [c3p103_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_103).overflow = false
    rw [c3p103_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_103).overflow = false
    rw [c3p103_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_103).overflow = false
    rw [c3p103_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_103).overflow = false
    rw [c3p103_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_103).overflow = false
    rw [c3p103_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_103).overflow = false
    rw [c3p103_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_103).overflow = false
    rw [c3p103_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_103).overflow = false
    rw [c3p103_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_103).overflow = false
    rw [c3p103_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_103).overflow = false
    rw [c3p103_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_103).overflow = false
    rw [c3p103_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_103).overflow = false
    rw [c3p103_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_103).overflow = false
    rw [c3p103_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_103).overflow = false
    rw [c3p103_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_103).overflow = false
    rw [c3p103_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_103).overflow = false
    rw [c3p103_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_103).overflow = false
    rw [c3p103_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_103).overflow = false
    rw [c3p103_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_103).overflow = false
    rw [c3p103_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_103) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_103).overflow = false
    rw [c3p103_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 104. -/
def start_3_104 : Level := canon clock3 104

checkpoints c3p104 := sched3 from start_3_104

theorem period_3_104 : Period clock3 104 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_104 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p104_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_104).overflow = false
    rw [c3p104_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_104).overflow = false
    rw [c3p104_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_104).overflow = false
    rw [c3p104_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_104).overflow = false
    rw [c3p104_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_104).overflow = false
    rw [c3p104_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_104).overflow = false
    rw [c3p104_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_104).overflow = false
    rw [c3p104_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_104).overflow = false
    rw [c3p104_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_104).overflow = false
    rw [c3p104_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_104).overflow = false
    rw [c3p104_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_104).overflow = false
    rw [c3p104_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_104).overflow = false
    rw [c3p104_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_104).overflow = false
    rw [c3p104_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_104).overflow = false
    rw [c3p104_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_104).overflow = false
    rw [c3p104_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_104).overflow = false
    rw [c3p104_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_104).overflow = false
    rw [c3p104_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_104).overflow = false
    rw [c3p104_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_104).overflow = false
    rw [c3p104_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_104).overflow = false
    rw [c3p104_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_104).overflow = false
    rw [c3p104_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_104).overflow = false
    rw [c3p104_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_104).overflow = false
    rw [c3p104_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_104).overflow = false
    rw [c3p104_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_104).overflow = false
    rw [c3p104_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_104).overflow = false
    rw [c3p104_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_104).overflow = false
    rw [c3p104_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_104).overflow = false
    rw [c3p104_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_104).overflow = false
    rw [c3p104_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_104).overflow = false
    rw [c3p104_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_104).overflow = false
    rw [c3p104_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_104).overflow = false
    rw [c3p104_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_104).overflow = false
    rw [c3p104_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_104).overflow = false
    rw [c3p104_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_104) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_104).overflow = false
    rw [c3p104_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 105. -/
def start_3_105 : Level := canon clock3 105

checkpoints c3p105 := sched3 from start_3_105

theorem period_3_105 : Period clock3 105 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_105 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p105_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_105).overflow = false
    rw [c3p105_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_105).overflow = false
    rw [c3p105_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_105).overflow = false
    rw [c3p105_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_105).overflow = false
    rw [c3p105_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_105).overflow = false
    rw [c3p105_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_105).overflow = false
    rw [c3p105_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_105).overflow = false
    rw [c3p105_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_105).overflow = false
    rw [c3p105_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_105).overflow = false
    rw [c3p105_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_105).overflow = false
    rw [c3p105_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_105).overflow = false
    rw [c3p105_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_105).overflow = false
    rw [c3p105_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_105).overflow = false
    rw [c3p105_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_105).overflow = false
    rw [c3p105_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_105).overflow = false
    rw [c3p105_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_105).overflow = false
    rw [c3p105_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_105).overflow = false
    rw [c3p105_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_105).overflow = false
    rw [c3p105_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_105).overflow = false
    rw [c3p105_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_105).overflow = false
    rw [c3p105_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_105).overflow = false
    rw [c3p105_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_105).overflow = false
    rw [c3p105_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_105).overflow = false
    rw [c3p105_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_105).overflow = false
    rw [c3p105_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_105).overflow = false
    rw [c3p105_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_105).overflow = false
    rw [c3p105_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_105).overflow = false
    rw [c3p105_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_105).overflow = false
    rw [c3p105_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_105).overflow = false
    rw [c3p105_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_105).overflow = false
    rw [c3p105_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_105).overflow = false
    rw [c3p105_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_105).overflow = false
    rw [c3p105_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_105).overflow = false
    rw [c3p105_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_105).overflow = false
    rw [c3p105_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_105) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_105).overflow = false
    rw [c3p105_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 106. -/
def start_3_106 : Level := canon clock3 106

checkpoints c3p106 := sched3 from start_3_106

theorem period_3_106 : Period clock3 106 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_106 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p106_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_106).overflow = false
    rw [c3p106_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_106).overflow = false
    rw [c3p106_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_106).overflow = false
    rw [c3p106_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_106).overflow = false
    rw [c3p106_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_106).overflow = false
    rw [c3p106_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_106).overflow = false
    rw [c3p106_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_106).overflow = false
    rw [c3p106_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_106).overflow = false
    rw [c3p106_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_106).overflow = false
    rw [c3p106_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_106).overflow = false
    rw [c3p106_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_106).overflow = false
    rw [c3p106_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_106).overflow = false
    rw [c3p106_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_106).overflow = false
    rw [c3p106_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_106).overflow = false
    rw [c3p106_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_106).overflow = false
    rw [c3p106_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_106).overflow = false
    rw [c3p106_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_106).overflow = false
    rw [c3p106_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_106).overflow = false
    rw [c3p106_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_106).overflow = false
    rw [c3p106_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_106).overflow = false
    rw [c3p106_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_106).overflow = false
    rw [c3p106_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_106).overflow = false
    rw [c3p106_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_106).overflow = false
    rw [c3p106_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_106).overflow = false
    rw [c3p106_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_106).overflow = false
    rw [c3p106_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_106).overflow = false
    rw [c3p106_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_106).overflow = false
    rw [c3p106_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_106).overflow = false
    rw [c3p106_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_106).overflow = false
    rw [c3p106_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_106).overflow = false
    rw [c3p106_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_106).overflow = false
    rw [c3p106_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_106).overflow = false
    rw [c3p106_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_106).overflow = false
    rw [c3p106_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_106).overflow = false
    rw [c3p106_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_106) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_106).overflow = false
    rw [c3p106_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 107. -/
def start_3_107 : Level := canon clock3 107

checkpoints c3p107 := sched3 from start_3_107

theorem period_3_107 : Period clock3 107 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_107 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p107_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_107).overflow = false
    rw [c3p107_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_107).overflow = false
    rw [c3p107_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_107).overflow = false
    rw [c3p107_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_107).overflow = false
    rw [c3p107_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_107).overflow = false
    rw [c3p107_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_107).overflow = false
    rw [c3p107_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_107).overflow = false
    rw [c3p107_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_107).overflow = false
    rw [c3p107_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_107).overflow = false
    rw [c3p107_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_107).overflow = false
    rw [c3p107_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_107).overflow = false
    rw [c3p107_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_107).overflow = false
    rw [c3p107_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_107).overflow = false
    rw [c3p107_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_107).overflow = false
    rw [c3p107_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_107).overflow = false
    rw [c3p107_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_107).overflow = false
    rw [c3p107_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_107).overflow = false
    rw [c3p107_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_107).overflow = false
    rw [c3p107_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_107).overflow = false
    rw [c3p107_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_107).overflow = false
    rw [c3p107_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_107).overflow = false
    rw [c3p107_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_107).overflow = false
    rw [c3p107_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_107).overflow = false
    rw [c3p107_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_107).overflow = false
    rw [c3p107_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_107).overflow = false
    rw [c3p107_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_107).overflow = false
    rw [c3p107_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_107).overflow = false
    rw [c3p107_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_107).overflow = false
    rw [c3p107_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_107).overflow = false
    rw [c3p107_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_107).overflow = false
    rw [c3p107_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_107).overflow = false
    rw [c3p107_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_107).overflow = false
    rw [c3p107_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_107).overflow = false
    rw [c3p107_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_107).overflow = false
    rw [c3p107_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_107) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_107).overflow = false
    rw [c3p107_run_35]
    circuit_decide

theorem periods_3_96 (j : ℕ) (h1 : 96 ≤ j) (h2 : j < 108) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_96, period_3_97, period_3_98, period_3_99, period_3_100, period_3_101, period_3_102,
    period_3_103, period_3_104, period_3_105, period_3_106, period_3_107]

assert_standard_axioms periods_3_96

end Redstone.Exhaustive.HopperClock
