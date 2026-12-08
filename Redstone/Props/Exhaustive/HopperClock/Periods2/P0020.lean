import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `20 ≤ j < 40` (`periods_2_20`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 20. -/
def start_2_20 : Level := canon clock2 20

checkpoints c2p20 := sched2 from start_2_20

theorem period_2_20 : Period clock2 20 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_20 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p20_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_20) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_20).overflow = false
    rw [c2p20_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_20) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_20).overflow = false
    rw [c2p20_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_20) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_20).overflow = false
    rw [c2p20_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_20) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_20).overflow = false
    rw [c2p20_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_20) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_20).overflow = false
    rw [c2p20_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_20) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_20).overflow = false
    rw [c2p20_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_20) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_20).overflow = false
    rw [c2p20_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_20) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_20).overflow = false
    rw [c2p20_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_20) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_20).overflow = false
    rw [c2p20_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_20) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_20).overflow = false
    rw [c2p20_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_20) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_20).overflow = false
    rw [c2p20_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_20) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_20).overflow = false
    rw [c2p20_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_20) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_20).overflow = false
    rw [c2p20_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_20) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_20).overflow = false
    rw [c2p20_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_20) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_20).overflow = false
    rw [c2p20_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_20) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_20).overflow = false
    rw [c2p20_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_20) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_20).overflow = false
    rw [c2p20_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_20) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_20).overflow = false
    rw [c2p20_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_20) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_20).overflow = false
    rw [c2p20_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 21. -/
def start_2_21 : Level := canon clock2 21

checkpoints c2p21 := sched2 from start_2_21

theorem period_2_21 : Period clock2 21 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_21 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p21_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_21) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_21).overflow = false
    rw [c2p21_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_21) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_21).overflow = false
    rw [c2p21_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_21) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_21).overflow = false
    rw [c2p21_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_21) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_21).overflow = false
    rw [c2p21_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_21) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_21).overflow = false
    rw [c2p21_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_21) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_21).overflow = false
    rw [c2p21_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_21) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_21).overflow = false
    rw [c2p21_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_21) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_21).overflow = false
    rw [c2p21_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_21) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_21).overflow = false
    rw [c2p21_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_21) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_21).overflow = false
    rw [c2p21_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_21) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_21).overflow = false
    rw [c2p21_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_21) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_21).overflow = false
    rw [c2p21_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_21) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_21).overflow = false
    rw [c2p21_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_21) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_21).overflow = false
    rw [c2p21_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_21) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_21).overflow = false
    rw [c2p21_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_21) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_21).overflow = false
    rw [c2p21_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_21) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_21).overflow = false
    rw [c2p21_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_21) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_21).overflow = false
    rw [c2p21_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_21) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_21).overflow = false
    rw [c2p21_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 22. -/
def start_2_22 : Level := canon clock2 22

checkpoints c2p22 := sched2 from start_2_22

theorem period_2_22 : Period clock2 22 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_22 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p22_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_22) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_22).overflow = false
    rw [c2p22_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_22) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_22).overflow = false
    rw [c2p22_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_22) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_22).overflow = false
    rw [c2p22_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_22) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_22).overflow = false
    rw [c2p22_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_22) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_22).overflow = false
    rw [c2p22_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_22) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_22).overflow = false
    rw [c2p22_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_22) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_22).overflow = false
    rw [c2p22_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_22) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_22).overflow = false
    rw [c2p22_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_22) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_22).overflow = false
    rw [c2p22_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_22) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_22).overflow = false
    rw [c2p22_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_22) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_22).overflow = false
    rw [c2p22_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_22) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_22).overflow = false
    rw [c2p22_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_22) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_22).overflow = false
    rw [c2p22_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_22) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_22).overflow = false
    rw [c2p22_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_22) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_22).overflow = false
    rw [c2p22_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_22) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_22).overflow = false
    rw [c2p22_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_22) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_22).overflow = false
    rw [c2p22_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_22) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_22).overflow = false
    rw [c2p22_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_22) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_22).overflow = false
    rw [c2p22_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 23. -/
def start_2_23 : Level := canon clock2 23

checkpoints c2p23 := sched2 from start_2_23

theorem period_2_23 : Period clock2 23 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_23 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p23_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_23) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_23).overflow = false
    rw [c2p23_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_23) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_23).overflow = false
    rw [c2p23_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_23) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_23).overflow = false
    rw [c2p23_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_23) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_23).overflow = false
    rw [c2p23_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_23) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_23).overflow = false
    rw [c2p23_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_23) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_23).overflow = false
    rw [c2p23_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_23) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_23).overflow = false
    rw [c2p23_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_23) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_23).overflow = false
    rw [c2p23_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_23) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_23).overflow = false
    rw [c2p23_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_23) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_23).overflow = false
    rw [c2p23_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_23) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_23).overflow = false
    rw [c2p23_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_23) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_23).overflow = false
    rw [c2p23_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_23) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_23).overflow = false
    rw [c2p23_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_23) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_23).overflow = false
    rw [c2p23_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_23) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_23).overflow = false
    rw [c2p23_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_23) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_23).overflow = false
    rw [c2p23_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_23) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_23).overflow = false
    rw [c2p23_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_23) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_23).overflow = false
    rw [c2p23_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_23) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_23).overflow = false
    rw [c2p23_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 24. -/
def start_2_24 : Level := canon clock2 24

checkpoints c2p24 := sched2 from start_2_24

theorem period_2_24 : Period clock2 24 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_24 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p24_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_24) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_24).overflow = false
    rw [c2p24_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_24) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_24).overflow = false
    rw [c2p24_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_24) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_24).overflow = false
    rw [c2p24_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_24) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_24).overflow = false
    rw [c2p24_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_24) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_24).overflow = false
    rw [c2p24_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_24) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_24).overflow = false
    rw [c2p24_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_24) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_24).overflow = false
    rw [c2p24_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_24) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_24).overflow = false
    rw [c2p24_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_24) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_24).overflow = false
    rw [c2p24_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_24) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_24).overflow = false
    rw [c2p24_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_24) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_24).overflow = false
    rw [c2p24_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_24) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_24).overflow = false
    rw [c2p24_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_24) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_24).overflow = false
    rw [c2p24_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_24) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_24).overflow = false
    rw [c2p24_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_24) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_24).overflow = false
    rw [c2p24_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_24) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_24).overflow = false
    rw [c2p24_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_24) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_24).overflow = false
    rw [c2p24_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_24) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_24).overflow = false
    rw [c2p24_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_24) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_24).overflow = false
    rw [c2p24_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 25. -/
def start_2_25 : Level := canon clock2 25

checkpoints c2p25 := sched2 from start_2_25

theorem period_2_25 : Period clock2 25 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_25 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p25_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_25) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_25).overflow = false
    rw [c2p25_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_25) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_25).overflow = false
    rw [c2p25_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_25) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_25).overflow = false
    rw [c2p25_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_25) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_25).overflow = false
    rw [c2p25_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_25) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_25).overflow = false
    rw [c2p25_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_25) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_25).overflow = false
    rw [c2p25_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_25) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_25).overflow = false
    rw [c2p25_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_25) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_25).overflow = false
    rw [c2p25_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_25) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_25).overflow = false
    rw [c2p25_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_25) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_25).overflow = false
    rw [c2p25_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_25) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_25).overflow = false
    rw [c2p25_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_25) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_25).overflow = false
    rw [c2p25_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_25) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_25).overflow = false
    rw [c2p25_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_25) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_25).overflow = false
    rw [c2p25_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_25) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_25).overflow = false
    rw [c2p25_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_25) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_25).overflow = false
    rw [c2p25_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_25) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_25).overflow = false
    rw [c2p25_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_25) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_25).overflow = false
    rw [c2p25_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_25) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_25).overflow = false
    rw [c2p25_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 26. -/
def start_2_26 : Level := canon clock2 26

checkpoints c2p26 := sched2 from start_2_26

theorem period_2_26 : Period clock2 26 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_26 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p26_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_26) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_26).overflow = false
    rw [c2p26_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_26) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_26).overflow = false
    rw [c2p26_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_26) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_26).overflow = false
    rw [c2p26_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_26) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_26).overflow = false
    rw [c2p26_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_26) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_26).overflow = false
    rw [c2p26_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_26) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_26).overflow = false
    rw [c2p26_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_26) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_26).overflow = false
    rw [c2p26_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_26) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_26).overflow = false
    rw [c2p26_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_26) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_26).overflow = false
    rw [c2p26_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_26) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_26).overflow = false
    rw [c2p26_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_26) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_26).overflow = false
    rw [c2p26_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_26) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_26).overflow = false
    rw [c2p26_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_26) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_26).overflow = false
    rw [c2p26_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_26) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_26).overflow = false
    rw [c2p26_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_26) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_26).overflow = false
    rw [c2p26_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_26) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_26).overflow = false
    rw [c2p26_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_26) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_26).overflow = false
    rw [c2p26_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_26) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_26).overflow = false
    rw [c2p26_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_26) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_26).overflow = false
    rw [c2p26_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 27. -/
def start_2_27 : Level := canon clock2 27

checkpoints c2p27 := sched2 from start_2_27

theorem period_2_27 : Period clock2 27 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_27 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p27_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_27) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_27).overflow = false
    rw [c2p27_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_27) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_27).overflow = false
    rw [c2p27_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_27) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_27).overflow = false
    rw [c2p27_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_27) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_27).overflow = false
    rw [c2p27_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_27) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_27).overflow = false
    rw [c2p27_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_27) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_27).overflow = false
    rw [c2p27_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_27) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_27).overflow = false
    rw [c2p27_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_27) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_27).overflow = false
    rw [c2p27_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_27) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_27).overflow = false
    rw [c2p27_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_27) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_27).overflow = false
    rw [c2p27_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_27) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_27).overflow = false
    rw [c2p27_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_27) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_27).overflow = false
    rw [c2p27_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_27) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_27).overflow = false
    rw [c2p27_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_27) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_27).overflow = false
    rw [c2p27_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_27) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_27).overflow = false
    rw [c2p27_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_27) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_27).overflow = false
    rw [c2p27_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_27) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_27).overflow = false
    rw [c2p27_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_27) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_27).overflow = false
    rw [c2p27_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_27) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_27).overflow = false
    rw [c2p27_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 28. -/
def start_2_28 : Level := canon clock2 28

checkpoints c2p28 := sched2 from start_2_28

theorem period_2_28 : Period clock2 28 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_28 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p28_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_28) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_28).overflow = false
    rw [c2p28_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_28) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_28).overflow = false
    rw [c2p28_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_28) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_28).overflow = false
    rw [c2p28_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_28) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_28).overflow = false
    rw [c2p28_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_28) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_28).overflow = false
    rw [c2p28_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_28) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_28).overflow = false
    rw [c2p28_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_28) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_28).overflow = false
    rw [c2p28_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_28) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_28).overflow = false
    rw [c2p28_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_28) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_28).overflow = false
    rw [c2p28_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_28) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_28).overflow = false
    rw [c2p28_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_28) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_28).overflow = false
    rw [c2p28_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_28) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_28).overflow = false
    rw [c2p28_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_28) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_28).overflow = false
    rw [c2p28_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_28) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_28).overflow = false
    rw [c2p28_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_28) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_28).overflow = false
    rw [c2p28_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_28) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_28).overflow = false
    rw [c2p28_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_28) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_28).overflow = false
    rw [c2p28_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_28) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_28).overflow = false
    rw [c2p28_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_28) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_28).overflow = false
    rw [c2p28_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 29. -/
def start_2_29 : Level := canon clock2 29

checkpoints c2p29 := sched2 from start_2_29

theorem period_2_29 : Period clock2 29 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_29 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p29_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_29) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_29).overflow = false
    rw [c2p29_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_29) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_29).overflow = false
    rw [c2p29_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_29) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_29).overflow = false
    rw [c2p29_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_29) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_29).overflow = false
    rw [c2p29_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_29) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_29).overflow = false
    rw [c2p29_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_29) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_29).overflow = false
    rw [c2p29_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_29) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_29).overflow = false
    rw [c2p29_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_29) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_29).overflow = false
    rw [c2p29_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_29) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_29).overflow = false
    rw [c2p29_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_29) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_29).overflow = false
    rw [c2p29_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_29) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_29).overflow = false
    rw [c2p29_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_29) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_29).overflow = false
    rw [c2p29_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_29) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_29).overflow = false
    rw [c2p29_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_29) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_29).overflow = false
    rw [c2p29_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_29) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_29).overflow = false
    rw [c2p29_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_29) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_29).overflow = false
    rw [c2p29_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_29) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_29).overflow = false
    rw [c2p29_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_29) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_29).overflow = false
    rw [c2p29_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_29) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_29).overflow = false
    rw [c2p29_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 30. -/
def start_2_30 : Level := canon clock2 30

checkpoints c2p30 := sched2 from start_2_30

theorem period_2_30 : Period clock2 30 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_30 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p30_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_30) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_30).overflow = false
    rw [c2p30_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_30) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_30).overflow = false
    rw [c2p30_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_30) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_30).overflow = false
    rw [c2p30_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_30) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_30).overflow = false
    rw [c2p30_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_30) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_30).overflow = false
    rw [c2p30_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_30) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_30).overflow = false
    rw [c2p30_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_30) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_30).overflow = false
    rw [c2p30_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_30) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_30).overflow = false
    rw [c2p30_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_30) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_30).overflow = false
    rw [c2p30_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_30) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_30).overflow = false
    rw [c2p30_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_30) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_30).overflow = false
    rw [c2p30_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_30) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_30).overflow = false
    rw [c2p30_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_30) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_30).overflow = false
    rw [c2p30_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_30) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_30).overflow = false
    rw [c2p30_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_30) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_30).overflow = false
    rw [c2p30_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_30) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_30).overflow = false
    rw [c2p30_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_30) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_30).overflow = false
    rw [c2p30_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_30) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_30).overflow = false
    rw [c2p30_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_30) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_30).overflow = false
    rw [c2p30_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 31. -/
def start_2_31 : Level := canon clock2 31

checkpoints c2p31 := sched2 from start_2_31

theorem period_2_31 : Period clock2 31 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_31 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p31_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_31) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_31).overflow = false
    rw [c2p31_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_31) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_31).overflow = false
    rw [c2p31_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_31) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_31).overflow = false
    rw [c2p31_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_31) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_31).overflow = false
    rw [c2p31_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_31) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_31).overflow = false
    rw [c2p31_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_31) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_31).overflow = false
    rw [c2p31_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_31) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_31).overflow = false
    rw [c2p31_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_31) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_31).overflow = false
    rw [c2p31_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_31) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_31).overflow = false
    rw [c2p31_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_31) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_31).overflow = false
    rw [c2p31_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_31) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_31).overflow = false
    rw [c2p31_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_31) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_31).overflow = false
    rw [c2p31_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_31) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_31).overflow = false
    rw [c2p31_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_31) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_31).overflow = false
    rw [c2p31_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_31) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_31).overflow = false
    rw [c2p31_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_31) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_31).overflow = false
    rw [c2p31_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_31) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_31).overflow = false
    rw [c2p31_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_31) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_31).overflow = false
    rw [c2p31_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_31) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_31).overflow = false
    rw [c2p31_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 32. -/
def start_2_32 : Level := canon clock2 32

checkpoints c2p32 := sched2 from start_2_32

theorem period_2_32 : Period clock2 32 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_32 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p32_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_32) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_32).overflow = false
    rw [c2p32_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_32) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_32).overflow = false
    rw [c2p32_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_32) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_32).overflow = false
    rw [c2p32_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_32) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_32).overflow = false
    rw [c2p32_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_32) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_32).overflow = false
    rw [c2p32_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_32) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_32).overflow = false
    rw [c2p32_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_32) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_32).overflow = false
    rw [c2p32_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_32) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_32).overflow = false
    rw [c2p32_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_32) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_32).overflow = false
    rw [c2p32_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_32) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_32).overflow = false
    rw [c2p32_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_32) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_32).overflow = false
    rw [c2p32_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_32) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_32).overflow = false
    rw [c2p32_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_32) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_32).overflow = false
    rw [c2p32_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_32) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_32).overflow = false
    rw [c2p32_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_32) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_32).overflow = false
    rw [c2p32_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_32) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_32).overflow = false
    rw [c2p32_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_32) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_32).overflow = false
    rw [c2p32_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_32) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_32).overflow = false
    rw [c2p32_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_32) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_32).overflow = false
    rw [c2p32_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 33. -/
def start_2_33 : Level := canon clock2 33

checkpoints c2p33 := sched2 from start_2_33

theorem period_2_33 : Period clock2 33 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_33 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p33_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_33) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_33).overflow = false
    rw [c2p33_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_33) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_33).overflow = false
    rw [c2p33_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_33) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_33).overflow = false
    rw [c2p33_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_33) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_33).overflow = false
    rw [c2p33_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_33) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_33).overflow = false
    rw [c2p33_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_33) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_33).overflow = false
    rw [c2p33_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_33) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_33).overflow = false
    rw [c2p33_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_33) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_33).overflow = false
    rw [c2p33_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_33) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_33).overflow = false
    rw [c2p33_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_33) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_33).overflow = false
    rw [c2p33_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_33) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_33).overflow = false
    rw [c2p33_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_33) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_33).overflow = false
    rw [c2p33_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_33) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_33).overflow = false
    rw [c2p33_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_33) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_33).overflow = false
    rw [c2p33_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_33) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_33).overflow = false
    rw [c2p33_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_33) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_33).overflow = false
    rw [c2p33_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_33) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_33).overflow = false
    rw [c2p33_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_33) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_33).overflow = false
    rw [c2p33_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_33) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_33).overflow = false
    rw [c2p33_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 34. -/
def start_2_34 : Level := canon clock2 34

checkpoints c2p34 := sched2 from start_2_34

theorem period_2_34 : Period clock2 34 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_34 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p34_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_34) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_34).overflow = false
    rw [c2p34_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_34) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_34).overflow = false
    rw [c2p34_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_34) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_34).overflow = false
    rw [c2p34_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_34) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_34).overflow = false
    rw [c2p34_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_34) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_34).overflow = false
    rw [c2p34_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_34) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_34).overflow = false
    rw [c2p34_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_34) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_34).overflow = false
    rw [c2p34_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_34) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_34).overflow = false
    rw [c2p34_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_34) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_34).overflow = false
    rw [c2p34_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_34) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_34).overflow = false
    rw [c2p34_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_34) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_34).overflow = false
    rw [c2p34_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_34) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_34).overflow = false
    rw [c2p34_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_34) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_34).overflow = false
    rw [c2p34_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_34) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_34).overflow = false
    rw [c2p34_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_34) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_34).overflow = false
    rw [c2p34_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_34) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_34).overflow = false
    rw [c2p34_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_34) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_34).overflow = false
    rw [c2p34_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_34) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_34).overflow = false
    rw [c2p34_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_34) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_34).overflow = false
    rw [c2p34_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 35. -/
def start_2_35 : Level := canon clock2 35

checkpoints c2p35 := sched2 from start_2_35

theorem period_2_35 : Period clock2 35 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_35 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p35_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_35) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_35).overflow = false
    rw [c2p35_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_35) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_35).overflow = false
    rw [c2p35_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_35) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_35).overflow = false
    rw [c2p35_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_35) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_35).overflow = false
    rw [c2p35_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_35) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_35).overflow = false
    rw [c2p35_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_35) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_35).overflow = false
    rw [c2p35_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_35) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_35).overflow = false
    rw [c2p35_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_35) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_35).overflow = false
    rw [c2p35_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_35) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_35).overflow = false
    rw [c2p35_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_35) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_35).overflow = false
    rw [c2p35_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_35) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_35).overflow = false
    rw [c2p35_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_35) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_35).overflow = false
    rw [c2p35_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_35) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_35).overflow = false
    rw [c2p35_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_35) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_35).overflow = false
    rw [c2p35_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_35) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_35).overflow = false
    rw [c2p35_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_35) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_35).overflow = false
    rw [c2p35_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_35) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_35).overflow = false
    rw [c2p35_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_35) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_35).overflow = false
    rw [c2p35_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_35) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_35).overflow = false
    rw [c2p35_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 36. -/
def start_2_36 : Level := canon clock2 36

checkpoints c2p36 := sched2 from start_2_36

theorem period_2_36 : Period clock2 36 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_36 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p36_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_36) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_36).overflow = false
    rw [c2p36_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_36) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_36).overflow = false
    rw [c2p36_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_36) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_36).overflow = false
    rw [c2p36_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_36) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_36).overflow = false
    rw [c2p36_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_36) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_36).overflow = false
    rw [c2p36_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_36) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_36).overflow = false
    rw [c2p36_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_36) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_36).overflow = false
    rw [c2p36_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_36) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_36).overflow = false
    rw [c2p36_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_36) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_36).overflow = false
    rw [c2p36_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_36) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_36).overflow = false
    rw [c2p36_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_36) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_36).overflow = false
    rw [c2p36_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_36) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_36).overflow = false
    rw [c2p36_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_36) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_36).overflow = false
    rw [c2p36_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_36) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_36).overflow = false
    rw [c2p36_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_36) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_36).overflow = false
    rw [c2p36_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_36) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_36).overflow = false
    rw [c2p36_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_36) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_36).overflow = false
    rw [c2p36_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_36) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_36).overflow = false
    rw [c2p36_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_36) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_36).overflow = false
    rw [c2p36_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 37. -/
def start_2_37 : Level := canon clock2 37

checkpoints c2p37 := sched2 from start_2_37

theorem period_2_37 : Period clock2 37 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_37 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p37_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_37) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_37).overflow = false
    rw [c2p37_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_37) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_37).overflow = false
    rw [c2p37_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_37) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_37).overflow = false
    rw [c2p37_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_37) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_37).overflow = false
    rw [c2p37_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_37) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_37).overflow = false
    rw [c2p37_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_37) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_37).overflow = false
    rw [c2p37_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_37) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_37).overflow = false
    rw [c2p37_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_37) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_37).overflow = false
    rw [c2p37_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_37) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_37).overflow = false
    rw [c2p37_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_37) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_37).overflow = false
    rw [c2p37_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_37) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_37).overflow = false
    rw [c2p37_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_37) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_37).overflow = false
    rw [c2p37_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_37) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_37).overflow = false
    rw [c2p37_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_37) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_37).overflow = false
    rw [c2p37_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_37) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_37).overflow = false
    rw [c2p37_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_37) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_37).overflow = false
    rw [c2p37_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_37) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_37).overflow = false
    rw [c2p37_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_37) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_37).overflow = false
    rw [c2p37_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_37) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_37).overflow = false
    rw [c2p37_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 38. -/
def start_2_38 : Level := canon clock2 38

checkpoints c2p38 := sched2 from start_2_38

theorem period_2_38 : Period clock2 38 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_38 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p38_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_38) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_38).overflow = false
    rw [c2p38_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_38) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_38).overflow = false
    rw [c2p38_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_38) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_38).overflow = false
    rw [c2p38_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_38) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_38).overflow = false
    rw [c2p38_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_38) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_38).overflow = false
    rw [c2p38_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_38) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_38).overflow = false
    rw [c2p38_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_38) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_38).overflow = false
    rw [c2p38_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_38) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_38).overflow = false
    rw [c2p38_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_38) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_38).overflow = false
    rw [c2p38_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_38) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_38).overflow = false
    rw [c2p38_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_38) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_38).overflow = false
    rw [c2p38_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_38) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_38).overflow = false
    rw [c2p38_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_38) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_38).overflow = false
    rw [c2p38_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_38) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_38).overflow = false
    rw [c2p38_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_38) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_38).overflow = false
    rw [c2p38_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_38) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_38).overflow = false
    rw [c2p38_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_38) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_38).overflow = false
    rw [c2p38_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_38) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_38).overflow = false
    rw [c2p38_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_38) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_38).overflow = false
    rw [c2p38_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 39. -/
def start_2_39 : Level := canon clock2 39

checkpoints c2p39 := sched2 from start_2_39

theorem period_2_39 : Period clock2 39 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_39 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p39_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_39) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_39).overflow = false
    rw [c2p39_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_39) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_39).overflow = false
    rw [c2p39_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_39) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_39).overflow = false
    rw [c2p39_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_39) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_39).overflow = false
    rw [c2p39_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_39) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_39).overflow = false
    rw [c2p39_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_39) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_39).overflow = false
    rw [c2p39_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_39) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_39).overflow = false
    rw [c2p39_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_39) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_39).overflow = false
    rw [c2p39_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_39) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_39).overflow = false
    rw [c2p39_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_39) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_39).overflow = false
    rw [c2p39_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_39) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_39).overflow = false
    rw [c2p39_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_39) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_39).overflow = false
    rw [c2p39_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_39) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_39).overflow = false
    rw [c2p39_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_39) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_39).overflow = false
    rw [c2p39_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_39) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_39).overflow = false
    rw [c2p39_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_39) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_39).overflow = false
    rw [c2p39_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_39) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_39).overflow = false
    rw [c2p39_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_39) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_39).overflow = false
    rw [c2p39_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_39) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_39).overflow = false
    rw [c2p39_run_19]
    circuit_decide

theorem periods_2_20 (j : ℕ) (h1 : 20 ≤ j) (h2 : j < 40) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_20, period_2_21, period_2_22, period_2_23, period_2_24, period_2_25, period_2_26,
    period_2_27, period_2_28, period_2_29, period_2_30, period_2_31, period_2_32, period_2_33,
    period_2_34, period_2_35, period_2_36, period_2_37, period_2_38, period_2_39]

assert_standard_axioms periods_2_20

end Redstone.Exhaustive.HopperClock
