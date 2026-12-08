import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 3 items: the periods `84 ≤ j < 96` (`periods_3_84`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 3 items at the start of period 84. -/
def start_3_84 : Level := canon clock3 84

checkpoints c3p84 := sched3 from start_3_84

theorem period_3_84 : Period clock3 84 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_84 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p84_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_84).overflow = false
    rw [c3p84_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_84).overflow = false
    rw [c3p84_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_84).overflow = false
    rw [c3p84_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_84).overflow = false
    rw [c3p84_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_84).overflow = false
    rw [c3p84_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_84).overflow = false
    rw [c3p84_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_84).overflow = false
    rw [c3p84_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_84).overflow = false
    rw [c3p84_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_84).overflow = false
    rw [c3p84_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_84).overflow = false
    rw [c3p84_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_84).overflow = false
    rw [c3p84_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_84).overflow = false
    rw [c3p84_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_84).overflow = false
    rw [c3p84_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_84).overflow = false
    rw [c3p84_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_84).overflow = false
    rw [c3p84_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_84).overflow = false
    rw [c3p84_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_84).overflow = false
    rw [c3p84_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_84).overflow = false
    rw [c3p84_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_84).overflow = false
    rw [c3p84_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_84).overflow = false
    rw [c3p84_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_84).overflow = false
    rw [c3p84_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_84).overflow = false
    rw [c3p84_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_84).overflow = false
    rw [c3p84_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_84).overflow = false
    rw [c3p84_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_84).overflow = false
    rw [c3p84_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_84).overflow = false
    rw [c3p84_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_84).overflow = false
    rw [c3p84_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_84).overflow = false
    rw [c3p84_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_84).overflow = false
    rw [c3p84_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_84).overflow = false
    rw [c3p84_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_84).overflow = false
    rw [c3p84_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_84).overflow = false
    rw [c3p84_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_84).overflow = false
    rw [c3p84_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_84).overflow = false
    rw [c3p84_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_84) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_84).overflow = false
    rw [c3p84_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 85. -/
def start_3_85 : Level := canon clock3 85

checkpoints c3p85 := sched3 from start_3_85

theorem period_3_85 : Period clock3 85 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_85 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p85_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_85).overflow = false
    rw [c3p85_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_85).overflow = false
    rw [c3p85_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_85).overflow = false
    rw [c3p85_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_85).overflow = false
    rw [c3p85_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_85).overflow = false
    rw [c3p85_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_85).overflow = false
    rw [c3p85_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_85).overflow = false
    rw [c3p85_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_85).overflow = false
    rw [c3p85_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_85).overflow = false
    rw [c3p85_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_85).overflow = false
    rw [c3p85_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_85).overflow = false
    rw [c3p85_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_85).overflow = false
    rw [c3p85_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_85).overflow = false
    rw [c3p85_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_85).overflow = false
    rw [c3p85_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_85).overflow = false
    rw [c3p85_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_85).overflow = false
    rw [c3p85_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_85).overflow = false
    rw [c3p85_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_85).overflow = false
    rw [c3p85_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_85).overflow = false
    rw [c3p85_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_85).overflow = false
    rw [c3p85_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_85).overflow = false
    rw [c3p85_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_85).overflow = false
    rw [c3p85_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_85).overflow = false
    rw [c3p85_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_85).overflow = false
    rw [c3p85_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_85).overflow = false
    rw [c3p85_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_85).overflow = false
    rw [c3p85_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_85).overflow = false
    rw [c3p85_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_85).overflow = false
    rw [c3p85_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_85).overflow = false
    rw [c3p85_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_85).overflow = false
    rw [c3p85_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_85).overflow = false
    rw [c3p85_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_85).overflow = false
    rw [c3p85_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_85).overflow = false
    rw [c3p85_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_85).overflow = false
    rw [c3p85_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_85) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_85).overflow = false
    rw [c3p85_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 86. -/
def start_3_86 : Level := canon clock3 86

checkpoints c3p86 := sched3 from start_3_86

theorem period_3_86 : Period clock3 86 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_86 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p86_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_86).overflow = false
    rw [c3p86_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_86).overflow = false
    rw [c3p86_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_86).overflow = false
    rw [c3p86_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_86).overflow = false
    rw [c3p86_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_86).overflow = false
    rw [c3p86_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_86).overflow = false
    rw [c3p86_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_86).overflow = false
    rw [c3p86_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_86).overflow = false
    rw [c3p86_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_86).overflow = false
    rw [c3p86_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_86).overflow = false
    rw [c3p86_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_86).overflow = false
    rw [c3p86_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_86).overflow = false
    rw [c3p86_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_86).overflow = false
    rw [c3p86_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_86).overflow = false
    rw [c3p86_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_86).overflow = false
    rw [c3p86_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_86).overflow = false
    rw [c3p86_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_86).overflow = false
    rw [c3p86_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_86).overflow = false
    rw [c3p86_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_86).overflow = false
    rw [c3p86_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_86).overflow = false
    rw [c3p86_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_86).overflow = false
    rw [c3p86_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_86).overflow = false
    rw [c3p86_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_86).overflow = false
    rw [c3p86_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_86).overflow = false
    rw [c3p86_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_86).overflow = false
    rw [c3p86_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_86).overflow = false
    rw [c3p86_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_86).overflow = false
    rw [c3p86_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_86).overflow = false
    rw [c3p86_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_86).overflow = false
    rw [c3p86_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_86).overflow = false
    rw [c3p86_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_86).overflow = false
    rw [c3p86_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_86).overflow = false
    rw [c3p86_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_86).overflow = false
    rw [c3p86_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_86).overflow = false
    rw [c3p86_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_86) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_86).overflow = false
    rw [c3p86_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 87. -/
def start_3_87 : Level := canon clock3 87

checkpoints c3p87 := sched3 from start_3_87

theorem period_3_87 : Period clock3 87 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_87 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p87_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_87).overflow = false
    rw [c3p87_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_87).overflow = false
    rw [c3p87_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_87).overflow = false
    rw [c3p87_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_87).overflow = false
    rw [c3p87_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_87).overflow = false
    rw [c3p87_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_87).overflow = false
    rw [c3p87_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_87).overflow = false
    rw [c3p87_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_87).overflow = false
    rw [c3p87_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_87).overflow = false
    rw [c3p87_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_87).overflow = false
    rw [c3p87_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_87).overflow = false
    rw [c3p87_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_87).overflow = false
    rw [c3p87_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_87).overflow = false
    rw [c3p87_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_87).overflow = false
    rw [c3p87_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_87).overflow = false
    rw [c3p87_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_87).overflow = false
    rw [c3p87_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_87).overflow = false
    rw [c3p87_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_87).overflow = false
    rw [c3p87_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_87).overflow = false
    rw [c3p87_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_87).overflow = false
    rw [c3p87_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_87).overflow = false
    rw [c3p87_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_87).overflow = false
    rw [c3p87_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_87).overflow = false
    rw [c3p87_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_87).overflow = false
    rw [c3p87_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_87).overflow = false
    rw [c3p87_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_87).overflow = false
    rw [c3p87_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_87).overflow = false
    rw [c3p87_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_87).overflow = false
    rw [c3p87_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_87).overflow = false
    rw [c3p87_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_87).overflow = false
    rw [c3p87_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_87).overflow = false
    rw [c3p87_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_87).overflow = false
    rw [c3p87_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_87).overflow = false
    rw [c3p87_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_87).overflow = false
    rw [c3p87_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_87) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_87).overflow = false
    rw [c3p87_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 88. -/
def start_3_88 : Level := canon clock3 88

checkpoints c3p88 := sched3 from start_3_88

theorem period_3_88 : Period clock3 88 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_88 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p88_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_88).overflow = false
    rw [c3p88_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_88).overflow = false
    rw [c3p88_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_88).overflow = false
    rw [c3p88_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_88).overflow = false
    rw [c3p88_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_88).overflow = false
    rw [c3p88_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_88).overflow = false
    rw [c3p88_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_88).overflow = false
    rw [c3p88_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_88).overflow = false
    rw [c3p88_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_88).overflow = false
    rw [c3p88_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_88).overflow = false
    rw [c3p88_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_88).overflow = false
    rw [c3p88_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_88).overflow = false
    rw [c3p88_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_88).overflow = false
    rw [c3p88_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_88).overflow = false
    rw [c3p88_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_88).overflow = false
    rw [c3p88_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_88).overflow = false
    rw [c3p88_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_88).overflow = false
    rw [c3p88_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_88).overflow = false
    rw [c3p88_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_88).overflow = false
    rw [c3p88_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_88).overflow = false
    rw [c3p88_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_88).overflow = false
    rw [c3p88_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_88).overflow = false
    rw [c3p88_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_88).overflow = false
    rw [c3p88_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_88).overflow = false
    rw [c3p88_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_88).overflow = false
    rw [c3p88_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_88).overflow = false
    rw [c3p88_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_88).overflow = false
    rw [c3p88_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_88).overflow = false
    rw [c3p88_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_88).overflow = false
    rw [c3p88_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_88).overflow = false
    rw [c3p88_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_88).overflow = false
    rw [c3p88_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_88).overflow = false
    rw [c3p88_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_88).overflow = false
    rw [c3p88_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_88).overflow = false
    rw [c3p88_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_88) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_88).overflow = false
    rw [c3p88_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 89. -/
def start_3_89 : Level := canon clock3 89

checkpoints c3p89 := sched3 from start_3_89

theorem period_3_89 : Period clock3 89 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_89 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p89_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_89).overflow = false
    rw [c3p89_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_89).overflow = false
    rw [c3p89_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_89).overflow = false
    rw [c3p89_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_89).overflow = false
    rw [c3p89_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_89).overflow = false
    rw [c3p89_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_89).overflow = false
    rw [c3p89_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_89).overflow = false
    rw [c3p89_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_89).overflow = false
    rw [c3p89_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_89).overflow = false
    rw [c3p89_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_89).overflow = false
    rw [c3p89_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_89).overflow = false
    rw [c3p89_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_89).overflow = false
    rw [c3p89_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_89).overflow = false
    rw [c3p89_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_89).overflow = false
    rw [c3p89_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_89).overflow = false
    rw [c3p89_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_89).overflow = false
    rw [c3p89_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_89).overflow = false
    rw [c3p89_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_89).overflow = false
    rw [c3p89_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_89).overflow = false
    rw [c3p89_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_89).overflow = false
    rw [c3p89_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_89).overflow = false
    rw [c3p89_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_89).overflow = false
    rw [c3p89_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_89).overflow = false
    rw [c3p89_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_89).overflow = false
    rw [c3p89_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_89).overflow = false
    rw [c3p89_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_89).overflow = false
    rw [c3p89_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_89).overflow = false
    rw [c3p89_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_89).overflow = false
    rw [c3p89_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_89).overflow = false
    rw [c3p89_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_89).overflow = false
    rw [c3p89_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_89).overflow = false
    rw [c3p89_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_89).overflow = false
    rw [c3p89_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_89).overflow = false
    rw [c3p89_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_89).overflow = false
    rw [c3p89_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_89) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_89).overflow = false
    rw [c3p89_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 90. -/
def start_3_90 : Level := canon clock3 90

checkpoints c3p90 := sched3 from start_3_90

theorem period_3_90 : Period clock3 90 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_90 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p90_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_90).overflow = false
    rw [c3p90_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_90).overflow = false
    rw [c3p90_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_90).overflow = false
    rw [c3p90_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_90).overflow = false
    rw [c3p90_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_90).overflow = false
    rw [c3p90_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_90).overflow = false
    rw [c3p90_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_90).overflow = false
    rw [c3p90_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_90).overflow = false
    rw [c3p90_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_90).overflow = false
    rw [c3p90_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_90).overflow = false
    rw [c3p90_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_90).overflow = false
    rw [c3p90_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_90).overflow = false
    rw [c3p90_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_90).overflow = false
    rw [c3p90_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_90).overflow = false
    rw [c3p90_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_90).overflow = false
    rw [c3p90_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_90).overflow = false
    rw [c3p90_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_90).overflow = false
    rw [c3p90_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_90).overflow = false
    rw [c3p90_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_90).overflow = false
    rw [c3p90_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_90).overflow = false
    rw [c3p90_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_90).overflow = false
    rw [c3p90_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_90).overflow = false
    rw [c3p90_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_90).overflow = false
    rw [c3p90_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_90).overflow = false
    rw [c3p90_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_90).overflow = false
    rw [c3p90_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_90).overflow = false
    rw [c3p90_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_90).overflow = false
    rw [c3p90_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_90).overflow = false
    rw [c3p90_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_90).overflow = false
    rw [c3p90_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_90).overflow = false
    rw [c3p90_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_90).overflow = false
    rw [c3p90_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_90).overflow = false
    rw [c3p90_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_90).overflow = false
    rw [c3p90_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_90).overflow = false
    rw [c3p90_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_90) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_90).overflow = false
    rw [c3p90_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 91. -/
def start_3_91 : Level := canon clock3 91

checkpoints c3p91 := sched3 from start_3_91

theorem period_3_91 : Period clock3 91 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_91 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p91_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_91).overflow = false
    rw [c3p91_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_91).overflow = false
    rw [c3p91_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_91).overflow = false
    rw [c3p91_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_91).overflow = false
    rw [c3p91_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_91).overflow = false
    rw [c3p91_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_91).overflow = false
    rw [c3p91_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_91).overflow = false
    rw [c3p91_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_91).overflow = false
    rw [c3p91_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_91).overflow = false
    rw [c3p91_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_91).overflow = false
    rw [c3p91_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_91).overflow = false
    rw [c3p91_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_91).overflow = false
    rw [c3p91_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_91).overflow = false
    rw [c3p91_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_91).overflow = false
    rw [c3p91_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_91).overflow = false
    rw [c3p91_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_91).overflow = false
    rw [c3p91_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_91).overflow = false
    rw [c3p91_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_91).overflow = false
    rw [c3p91_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_91).overflow = false
    rw [c3p91_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_91).overflow = false
    rw [c3p91_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_91).overflow = false
    rw [c3p91_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_91).overflow = false
    rw [c3p91_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_91).overflow = false
    rw [c3p91_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_91).overflow = false
    rw [c3p91_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_91).overflow = false
    rw [c3p91_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_91).overflow = false
    rw [c3p91_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_91).overflow = false
    rw [c3p91_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_91).overflow = false
    rw [c3p91_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_91).overflow = false
    rw [c3p91_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_91).overflow = false
    rw [c3p91_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_91).overflow = false
    rw [c3p91_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_91).overflow = false
    rw [c3p91_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_91).overflow = false
    rw [c3p91_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_91).overflow = false
    rw [c3p91_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_91) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_91).overflow = false
    rw [c3p91_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 92. -/
def start_3_92 : Level := canon clock3 92

checkpoints c3p92 := sched3 from start_3_92

theorem period_3_92 : Period clock3 92 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_92 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p92_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_92).overflow = false
    rw [c3p92_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_92).overflow = false
    rw [c3p92_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_92).overflow = false
    rw [c3p92_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_92).overflow = false
    rw [c3p92_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_92).overflow = false
    rw [c3p92_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_92).overflow = false
    rw [c3p92_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_92).overflow = false
    rw [c3p92_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_92).overflow = false
    rw [c3p92_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_92).overflow = false
    rw [c3p92_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_92).overflow = false
    rw [c3p92_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_92).overflow = false
    rw [c3p92_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_92).overflow = false
    rw [c3p92_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_92).overflow = false
    rw [c3p92_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_92).overflow = false
    rw [c3p92_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_92).overflow = false
    rw [c3p92_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_92).overflow = false
    rw [c3p92_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_92).overflow = false
    rw [c3p92_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_92).overflow = false
    rw [c3p92_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_92).overflow = false
    rw [c3p92_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_92).overflow = false
    rw [c3p92_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_92).overflow = false
    rw [c3p92_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_92).overflow = false
    rw [c3p92_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_92).overflow = false
    rw [c3p92_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_92).overflow = false
    rw [c3p92_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_92).overflow = false
    rw [c3p92_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_92).overflow = false
    rw [c3p92_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_92).overflow = false
    rw [c3p92_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_92).overflow = false
    rw [c3p92_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_92).overflow = false
    rw [c3p92_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_92).overflow = false
    rw [c3p92_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_92).overflow = false
    rw [c3p92_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_92).overflow = false
    rw [c3p92_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_92).overflow = false
    rw [c3p92_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_92).overflow = false
    rw [c3p92_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_92) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_92).overflow = false
    rw [c3p92_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 93. -/
def start_3_93 : Level := canon clock3 93

checkpoints c3p93 := sched3 from start_3_93

theorem period_3_93 : Period clock3 93 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_93 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p93_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_93).overflow = false
    rw [c3p93_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_93).overflow = false
    rw [c3p93_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_93).overflow = false
    rw [c3p93_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_93).overflow = false
    rw [c3p93_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_93).overflow = false
    rw [c3p93_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_93).overflow = false
    rw [c3p93_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_93).overflow = false
    rw [c3p93_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_93).overflow = false
    rw [c3p93_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_93).overflow = false
    rw [c3p93_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_93).overflow = false
    rw [c3p93_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_93).overflow = false
    rw [c3p93_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_93).overflow = false
    rw [c3p93_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_93).overflow = false
    rw [c3p93_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_93).overflow = false
    rw [c3p93_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_93).overflow = false
    rw [c3p93_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_93).overflow = false
    rw [c3p93_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_93).overflow = false
    rw [c3p93_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_93).overflow = false
    rw [c3p93_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_93).overflow = false
    rw [c3p93_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_93).overflow = false
    rw [c3p93_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_93).overflow = false
    rw [c3p93_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_93).overflow = false
    rw [c3p93_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_93).overflow = false
    rw [c3p93_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_93).overflow = false
    rw [c3p93_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_93).overflow = false
    rw [c3p93_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_93).overflow = false
    rw [c3p93_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_93).overflow = false
    rw [c3p93_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_93).overflow = false
    rw [c3p93_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_93).overflow = false
    rw [c3p93_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_93).overflow = false
    rw [c3p93_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_93).overflow = false
    rw [c3p93_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_93).overflow = false
    rw [c3p93_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_93).overflow = false
    rw [c3p93_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_93).overflow = false
    rw [c3p93_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_93) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_93).overflow = false
    rw [c3p93_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 94. -/
def start_3_94 : Level := canon clock3 94

checkpoints c3p94 := sched3 from start_3_94

theorem period_3_94 : Period clock3 94 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_94 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p94_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_94).overflow = false
    rw [c3p94_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_94).overflow = false
    rw [c3p94_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_94).overflow = false
    rw [c3p94_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_94).overflow = false
    rw [c3p94_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_94).overflow = false
    rw [c3p94_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_94).overflow = false
    rw [c3p94_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_94).overflow = false
    rw [c3p94_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_94).overflow = false
    rw [c3p94_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_94).overflow = false
    rw [c3p94_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_94).overflow = false
    rw [c3p94_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_94).overflow = false
    rw [c3p94_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_94).overflow = false
    rw [c3p94_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_94).overflow = false
    rw [c3p94_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_94).overflow = false
    rw [c3p94_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_94).overflow = false
    rw [c3p94_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_94).overflow = false
    rw [c3p94_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_94).overflow = false
    rw [c3p94_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_94).overflow = false
    rw [c3p94_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_94).overflow = false
    rw [c3p94_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_94).overflow = false
    rw [c3p94_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_94).overflow = false
    rw [c3p94_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_94).overflow = false
    rw [c3p94_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_94).overflow = false
    rw [c3p94_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_94).overflow = false
    rw [c3p94_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_94).overflow = false
    rw [c3p94_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_94).overflow = false
    rw [c3p94_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_94).overflow = false
    rw [c3p94_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_94).overflow = false
    rw [c3p94_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_94).overflow = false
    rw [c3p94_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_94).overflow = false
    rw [c3p94_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_94).overflow = false
    rw [c3p94_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_94).overflow = false
    rw [c3p94_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_94).overflow = false
    rw [c3p94_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_94).overflow = false
    rw [c3p94_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_94) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_94).overflow = false
    rw [c3p94_run_35]
    circuit_decide

/-- The clock with 3 items at the start of period 95. -/
def start_3_95 : Level := canon clock3 95

checkpoints c3p95 := sched3 from start_3_95

theorem period_3_95 : Period clock3 95 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 36 start_3_95 = _
    rw [← Rules.runSchedule_idle, ← show sched3 = .idle 36 from rfl, c3p95_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 36 at hi
  rw [steps_eq_take' (s := sched3) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 1 sched3) start_3_95).overflow = false
    rw [c3p95_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 2 sched3) start_3_95).overflow = false
    rw [c3p95_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 3 sched3) start_3_95).overflow = false
    rw [c3p95_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 4 sched3) start_3_95).overflow = false
    rw [c3p95_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 5 sched3) start_3_95).overflow = false
    rw [c3p95_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 6 sched3) start_3_95).overflow = false
    rw [c3p95_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 7 sched3) start_3_95).overflow = false
    rw [c3p95_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 8 sched3) start_3_95).overflow = false
    rw [c3p95_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 9 sched3) start_3_95).overflow = false
    rw [c3p95_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 10 sched3) start_3_95).overflow = false
    rw [c3p95_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 11 sched3) start_3_95).overflow = false
    rw [c3p95_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 12 sched3) start_3_95).overflow = false
    rw [c3p95_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 13 sched3) start_3_95).overflow = false
    rw [c3p95_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 14 sched3) start_3_95).overflow = false
    rw [c3p95_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 15 sched3) start_3_95).overflow = false
    rw [c3p95_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 16 sched3) start_3_95).overflow = false
    rw [c3p95_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 17 sched3) start_3_95).overflow = false
    rw [c3p95_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 18 sched3) start_3_95).overflow = false
    rw [c3p95_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 19 sched3) start_3_95).overflow = false
    rw [c3p95_run_19]
    circuit_decide
  · change observe (rules.runSchedule (List.take 20 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 20 sched3) start_3_95).overflow = false
    rw [c3p95_run_20]
    circuit_decide
  · change observe (rules.runSchedule (List.take 21 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 21 sched3) start_3_95).overflow = false
    rw [c3p95_run_21]
    circuit_decide
  · change observe (rules.runSchedule (List.take 22 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 22 sched3) start_3_95).overflow = false
    rw [c3p95_run_22]
    circuit_decide
  · change observe (rules.runSchedule (List.take 23 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 23 sched3) start_3_95).overflow = false
    rw [c3p95_run_23]
    circuit_decide
  · change observe (rules.runSchedule (List.take 24 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 24 sched3) start_3_95).overflow = false
    rw [c3p95_run_24]
    circuit_decide
  · change observe (rules.runSchedule (List.take 25 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 25 sched3) start_3_95).overflow = false
    rw [c3p95_run_25]
    circuit_decide
  · change observe (rules.runSchedule (List.take 26 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 26 sched3) start_3_95).overflow = false
    rw [c3p95_run_26]
    circuit_decide
  · change observe (rules.runSchedule (List.take 27 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 27 sched3) start_3_95).overflow = false
    rw [c3p95_run_27]
    circuit_decide
  · change observe (rules.runSchedule (List.take 28 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 28 sched3) start_3_95).overflow = false
    rw [c3p95_run_28]
    circuit_decide
  · change observe (rules.runSchedule (List.take 29 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 29 sched3) start_3_95).overflow = false
    rw [c3p95_run_29]
    circuit_decide
  · change observe (rules.runSchedule (List.take 30 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 30 sched3) start_3_95).overflow = false
    rw [c3p95_run_30]
    circuit_decide
  · change observe (rules.runSchedule (List.take 31 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 31 sched3) start_3_95).overflow = false
    rw [c3p95_run_31]
    circuit_decide
  · change observe (rules.runSchedule (List.take 32 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 32 sched3) start_3_95).overflow = false
    rw [c3p95_run_32]
    circuit_decide
  · change observe (rules.runSchedule (List.take 33 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 33 sched3) start_3_95).overflow = false
    rw [c3p95_run_33]
    circuit_decide
  · change observe (rules.runSchedule (List.take 34 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 34 sched3) start_3_95).overflow = false
    rw [c3p95_run_34]
    circuit_decide
  · change observe (rules.runSchedule (List.take 35 sched3) start_3_95) = _ ∧
      (rules.runSchedule (List.take 35 sched3) start_3_95).overflow = false
    rw [c3p95_run_35]
    circuit_decide

theorem periods_3_84 (j : ℕ) (h1 : 84 ≤ j) (h2 : j < 96) :
    Period clock3 j := by
  interval_cases j
  exacts [
    period_3_84, period_3_85, period_3_86, period_3_87, period_3_88, period_3_89, period_3_90,
    period_3_91, period_3_92, period_3_93, period_3_94, period_3_95]

assert_standard_axioms periods_3_84

end Redstone.Exhaustive.HopperClock
