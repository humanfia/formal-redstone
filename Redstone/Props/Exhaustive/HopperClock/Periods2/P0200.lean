import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `200 ≤ j < 220` (`periods_2_200`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 200. -/
def start_2_200 : Level := canon clock2 200

checkpoints c2p200 := sched2 from start_2_200

theorem period_2_200 : Period clock2 200 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_200 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p200_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_200) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_200).overflow = false
    rw [c2p200_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_200) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_200).overflow = false
    rw [c2p200_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_200) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_200).overflow = false
    rw [c2p200_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_200) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_200).overflow = false
    rw [c2p200_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_200) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_200).overflow = false
    rw [c2p200_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_200) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_200).overflow = false
    rw [c2p200_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_200) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_200).overflow = false
    rw [c2p200_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_200) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_200).overflow = false
    rw [c2p200_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_200) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_200).overflow = false
    rw [c2p200_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_200) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_200).overflow = false
    rw [c2p200_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_200) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_200).overflow = false
    rw [c2p200_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_200) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_200).overflow = false
    rw [c2p200_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_200) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_200).overflow = false
    rw [c2p200_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_200) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_200).overflow = false
    rw [c2p200_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_200) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_200).overflow = false
    rw [c2p200_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_200) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_200).overflow = false
    rw [c2p200_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_200) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_200).overflow = false
    rw [c2p200_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_200) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_200).overflow = false
    rw [c2p200_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_200) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_200).overflow = false
    rw [c2p200_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 201. -/
def start_2_201 : Level := canon clock2 201

checkpoints c2p201 := sched2 from start_2_201

theorem period_2_201 : Period clock2 201 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_201 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p201_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_201) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_201).overflow = false
    rw [c2p201_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_201) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_201).overflow = false
    rw [c2p201_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_201) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_201).overflow = false
    rw [c2p201_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_201) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_201).overflow = false
    rw [c2p201_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_201) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_201).overflow = false
    rw [c2p201_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_201) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_201).overflow = false
    rw [c2p201_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_201) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_201).overflow = false
    rw [c2p201_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_201) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_201).overflow = false
    rw [c2p201_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_201) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_201).overflow = false
    rw [c2p201_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_201) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_201).overflow = false
    rw [c2p201_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_201) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_201).overflow = false
    rw [c2p201_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_201) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_201).overflow = false
    rw [c2p201_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_201) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_201).overflow = false
    rw [c2p201_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_201) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_201).overflow = false
    rw [c2p201_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_201) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_201).overflow = false
    rw [c2p201_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_201) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_201).overflow = false
    rw [c2p201_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_201) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_201).overflow = false
    rw [c2p201_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_201) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_201).overflow = false
    rw [c2p201_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_201) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_201).overflow = false
    rw [c2p201_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 202. -/
def start_2_202 : Level := canon clock2 202

checkpoints c2p202 := sched2 from start_2_202

theorem period_2_202 : Period clock2 202 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_202 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p202_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_202) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_202).overflow = false
    rw [c2p202_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_202) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_202).overflow = false
    rw [c2p202_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_202) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_202).overflow = false
    rw [c2p202_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_202) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_202).overflow = false
    rw [c2p202_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_202) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_202).overflow = false
    rw [c2p202_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_202) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_202).overflow = false
    rw [c2p202_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_202) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_202).overflow = false
    rw [c2p202_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_202) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_202).overflow = false
    rw [c2p202_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_202) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_202).overflow = false
    rw [c2p202_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_202) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_202).overflow = false
    rw [c2p202_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_202) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_202).overflow = false
    rw [c2p202_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_202) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_202).overflow = false
    rw [c2p202_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_202) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_202).overflow = false
    rw [c2p202_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_202) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_202).overflow = false
    rw [c2p202_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_202) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_202).overflow = false
    rw [c2p202_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_202) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_202).overflow = false
    rw [c2p202_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_202) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_202).overflow = false
    rw [c2p202_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_202) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_202).overflow = false
    rw [c2p202_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_202) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_202).overflow = false
    rw [c2p202_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 203. -/
def start_2_203 : Level := canon clock2 203

checkpoints c2p203 := sched2 from start_2_203

theorem period_2_203 : Period clock2 203 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_203 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p203_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_203) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_203).overflow = false
    rw [c2p203_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_203) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_203).overflow = false
    rw [c2p203_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_203) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_203).overflow = false
    rw [c2p203_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_203) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_203).overflow = false
    rw [c2p203_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_203) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_203).overflow = false
    rw [c2p203_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_203) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_203).overflow = false
    rw [c2p203_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_203) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_203).overflow = false
    rw [c2p203_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_203) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_203).overflow = false
    rw [c2p203_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_203) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_203).overflow = false
    rw [c2p203_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_203) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_203).overflow = false
    rw [c2p203_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_203) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_203).overflow = false
    rw [c2p203_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_203) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_203).overflow = false
    rw [c2p203_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_203) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_203).overflow = false
    rw [c2p203_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_203) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_203).overflow = false
    rw [c2p203_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_203) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_203).overflow = false
    rw [c2p203_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_203) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_203).overflow = false
    rw [c2p203_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_203) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_203).overflow = false
    rw [c2p203_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_203) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_203).overflow = false
    rw [c2p203_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_203) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_203).overflow = false
    rw [c2p203_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 204. -/
def start_2_204 : Level := canon clock2 204

checkpoints c2p204 := sched2 from start_2_204

theorem period_2_204 : Period clock2 204 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_204 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p204_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_204) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_204).overflow = false
    rw [c2p204_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_204) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_204).overflow = false
    rw [c2p204_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_204) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_204).overflow = false
    rw [c2p204_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_204) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_204).overflow = false
    rw [c2p204_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_204) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_204).overflow = false
    rw [c2p204_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_204) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_204).overflow = false
    rw [c2p204_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_204) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_204).overflow = false
    rw [c2p204_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_204) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_204).overflow = false
    rw [c2p204_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_204) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_204).overflow = false
    rw [c2p204_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_204) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_204).overflow = false
    rw [c2p204_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_204) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_204).overflow = false
    rw [c2p204_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_204) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_204).overflow = false
    rw [c2p204_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_204) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_204).overflow = false
    rw [c2p204_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_204) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_204).overflow = false
    rw [c2p204_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_204) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_204).overflow = false
    rw [c2p204_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_204) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_204).overflow = false
    rw [c2p204_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_204) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_204).overflow = false
    rw [c2p204_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_204) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_204).overflow = false
    rw [c2p204_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_204) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_204).overflow = false
    rw [c2p204_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 205. -/
def start_2_205 : Level := canon clock2 205

checkpoints c2p205 := sched2 from start_2_205

theorem period_2_205 : Period clock2 205 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_205 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p205_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_205) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_205).overflow = false
    rw [c2p205_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_205) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_205).overflow = false
    rw [c2p205_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_205) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_205).overflow = false
    rw [c2p205_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_205) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_205).overflow = false
    rw [c2p205_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_205) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_205).overflow = false
    rw [c2p205_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_205) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_205).overflow = false
    rw [c2p205_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_205) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_205).overflow = false
    rw [c2p205_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_205) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_205).overflow = false
    rw [c2p205_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_205) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_205).overflow = false
    rw [c2p205_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_205) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_205).overflow = false
    rw [c2p205_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_205) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_205).overflow = false
    rw [c2p205_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_205) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_205).overflow = false
    rw [c2p205_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_205) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_205).overflow = false
    rw [c2p205_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_205) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_205).overflow = false
    rw [c2p205_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_205) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_205).overflow = false
    rw [c2p205_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_205) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_205).overflow = false
    rw [c2p205_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_205) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_205).overflow = false
    rw [c2p205_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_205) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_205).overflow = false
    rw [c2p205_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_205) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_205).overflow = false
    rw [c2p205_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 206. -/
def start_2_206 : Level := canon clock2 206

checkpoints c2p206 := sched2 from start_2_206

theorem period_2_206 : Period clock2 206 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_206 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p206_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_206) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_206).overflow = false
    rw [c2p206_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_206) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_206).overflow = false
    rw [c2p206_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_206) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_206).overflow = false
    rw [c2p206_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_206) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_206).overflow = false
    rw [c2p206_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_206) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_206).overflow = false
    rw [c2p206_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_206) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_206).overflow = false
    rw [c2p206_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_206) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_206).overflow = false
    rw [c2p206_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_206) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_206).overflow = false
    rw [c2p206_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_206) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_206).overflow = false
    rw [c2p206_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_206) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_206).overflow = false
    rw [c2p206_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_206) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_206).overflow = false
    rw [c2p206_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_206) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_206).overflow = false
    rw [c2p206_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_206) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_206).overflow = false
    rw [c2p206_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_206) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_206).overflow = false
    rw [c2p206_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_206) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_206).overflow = false
    rw [c2p206_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_206) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_206).overflow = false
    rw [c2p206_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_206) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_206).overflow = false
    rw [c2p206_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_206) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_206).overflow = false
    rw [c2p206_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_206) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_206).overflow = false
    rw [c2p206_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 207. -/
def start_2_207 : Level := canon clock2 207

checkpoints c2p207 := sched2 from start_2_207

theorem period_2_207 : Period clock2 207 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_207 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p207_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_207) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_207).overflow = false
    rw [c2p207_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_207) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_207).overflow = false
    rw [c2p207_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_207) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_207).overflow = false
    rw [c2p207_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_207) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_207).overflow = false
    rw [c2p207_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_207) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_207).overflow = false
    rw [c2p207_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_207) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_207).overflow = false
    rw [c2p207_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_207) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_207).overflow = false
    rw [c2p207_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_207) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_207).overflow = false
    rw [c2p207_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_207) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_207).overflow = false
    rw [c2p207_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_207) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_207).overflow = false
    rw [c2p207_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_207) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_207).overflow = false
    rw [c2p207_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_207) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_207).overflow = false
    rw [c2p207_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_207) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_207).overflow = false
    rw [c2p207_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_207) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_207).overflow = false
    rw [c2p207_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_207) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_207).overflow = false
    rw [c2p207_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_207) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_207).overflow = false
    rw [c2p207_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_207) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_207).overflow = false
    rw [c2p207_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_207) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_207).overflow = false
    rw [c2p207_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_207) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_207).overflow = false
    rw [c2p207_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 208. -/
def start_2_208 : Level := canon clock2 208

checkpoints c2p208 := sched2 from start_2_208

theorem period_2_208 : Period clock2 208 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_208 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p208_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_208) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_208).overflow = false
    rw [c2p208_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_208) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_208).overflow = false
    rw [c2p208_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_208) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_208).overflow = false
    rw [c2p208_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_208) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_208).overflow = false
    rw [c2p208_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_208) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_208).overflow = false
    rw [c2p208_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_208) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_208).overflow = false
    rw [c2p208_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_208) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_208).overflow = false
    rw [c2p208_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_208) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_208).overflow = false
    rw [c2p208_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_208) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_208).overflow = false
    rw [c2p208_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_208) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_208).overflow = false
    rw [c2p208_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_208) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_208).overflow = false
    rw [c2p208_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_208) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_208).overflow = false
    rw [c2p208_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_208) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_208).overflow = false
    rw [c2p208_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_208) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_208).overflow = false
    rw [c2p208_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_208) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_208).overflow = false
    rw [c2p208_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_208) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_208).overflow = false
    rw [c2p208_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_208) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_208).overflow = false
    rw [c2p208_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_208) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_208).overflow = false
    rw [c2p208_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_208) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_208).overflow = false
    rw [c2p208_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 209. -/
def start_2_209 : Level := canon clock2 209

checkpoints c2p209 := sched2 from start_2_209

theorem period_2_209 : Period clock2 209 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_209 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p209_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_209) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_209).overflow = false
    rw [c2p209_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_209) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_209).overflow = false
    rw [c2p209_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_209) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_209).overflow = false
    rw [c2p209_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_209) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_209).overflow = false
    rw [c2p209_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_209) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_209).overflow = false
    rw [c2p209_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_209) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_209).overflow = false
    rw [c2p209_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_209) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_209).overflow = false
    rw [c2p209_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_209) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_209).overflow = false
    rw [c2p209_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_209) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_209).overflow = false
    rw [c2p209_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_209) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_209).overflow = false
    rw [c2p209_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_209) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_209).overflow = false
    rw [c2p209_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_209) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_209).overflow = false
    rw [c2p209_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_209) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_209).overflow = false
    rw [c2p209_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_209) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_209).overflow = false
    rw [c2p209_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_209) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_209).overflow = false
    rw [c2p209_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_209) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_209).overflow = false
    rw [c2p209_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_209) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_209).overflow = false
    rw [c2p209_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_209) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_209).overflow = false
    rw [c2p209_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_209) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_209).overflow = false
    rw [c2p209_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 210. -/
def start_2_210 : Level := canon clock2 210

checkpoints c2p210 := sched2 from start_2_210

theorem period_2_210 : Period clock2 210 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_210 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p210_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_210) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_210).overflow = false
    rw [c2p210_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_210) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_210).overflow = false
    rw [c2p210_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_210) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_210).overflow = false
    rw [c2p210_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_210) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_210).overflow = false
    rw [c2p210_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_210) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_210).overflow = false
    rw [c2p210_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_210) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_210).overflow = false
    rw [c2p210_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_210) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_210).overflow = false
    rw [c2p210_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_210) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_210).overflow = false
    rw [c2p210_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_210) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_210).overflow = false
    rw [c2p210_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_210) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_210).overflow = false
    rw [c2p210_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_210) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_210).overflow = false
    rw [c2p210_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_210) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_210).overflow = false
    rw [c2p210_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_210) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_210).overflow = false
    rw [c2p210_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_210) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_210).overflow = false
    rw [c2p210_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_210) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_210).overflow = false
    rw [c2p210_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_210) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_210).overflow = false
    rw [c2p210_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_210) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_210).overflow = false
    rw [c2p210_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_210) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_210).overflow = false
    rw [c2p210_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_210) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_210).overflow = false
    rw [c2p210_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 211. -/
def start_2_211 : Level := canon clock2 211

checkpoints c2p211 := sched2 from start_2_211

theorem period_2_211 : Period clock2 211 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_211 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p211_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_211) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_211).overflow = false
    rw [c2p211_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_211) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_211).overflow = false
    rw [c2p211_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_211) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_211).overflow = false
    rw [c2p211_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_211) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_211).overflow = false
    rw [c2p211_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_211) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_211).overflow = false
    rw [c2p211_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_211) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_211).overflow = false
    rw [c2p211_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_211) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_211).overflow = false
    rw [c2p211_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_211) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_211).overflow = false
    rw [c2p211_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_211) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_211).overflow = false
    rw [c2p211_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_211) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_211).overflow = false
    rw [c2p211_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_211) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_211).overflow = false
    rw [c2p211_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_211) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_211).overflow = false
    rw [c2p211_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_211) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_211).overflow = false
    rw [c2p211_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_211) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_211).overflow = false
    rw [c2p211_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_211) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_211).overflow = false
    rw [c2p211_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_211) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_211).overflow = false
    rw [c2p211_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_211) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_211).overflow = false
    rw [c2p211_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_211) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_211).overflow = false
    rw [c2p211_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_211) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_211).overflow = false
    rw [c2p211_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 212. -/
def start_2_212 : Level := canon clock2 212

checkpoints c2p212 := sched2 from start_2_212

theorem period_2_212 : Period clock2 212 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_212 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p212_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_212) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_212).overflow = false
    rw [c2p212_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_212) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_212).overflow = false
    rw [c2p212_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_212) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_212).overflow = false
    rw [c2p212_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_212) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_212).overflow = false
    rw [c2p212_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_212) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_212).overflow = false
    rw [c2p212_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_212) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_212).overflow = false
    rw [c2p212_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_212) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_212).overflow = false
    rw [c2p212_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_212) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_212).overflow = false
    rw [c2p212_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_212) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_212).overflow = false
    rw [c2p212_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_212) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_212).overflow = false
    rw [c2p212_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_212) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_212).overflow = false
    rw [c2p212_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_212) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_212).overflow = false
    rw [c2p212_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_212) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_212).overflow = false
    rw [c2p212_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_212) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_212).overflow = false
    rw [c2p212_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_212) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_212).overflow = false
    rw [c2p212_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_212) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_212).overflow = false
    rw [c2p212_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_212) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_212).overflow = false
    rw [c2p212_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_212) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_212).overflow = false
    rw [c2p212_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_212) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_212).overflow = false
    rw [c2p212_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 213. -/
def start_2_213 : Level := canon clock2 213

checkpoints c2p213 := sched2 from start_2_213

theorem period_2_213 : Period clock2 213 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_213 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p213_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_213) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_213).overflow = false
    rw [c2p213_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_213) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_213).overflow = false
    rw [c2p213_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_213) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_213).overflow = false
    rw [c2p213_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_213) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_213).overflow = false
    rw [c2p213_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_213) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_213).overflow = false
    rw [c2p213_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_213) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_213).overflow = false
    rw [c2p213_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_213) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_213).overflow = false
    rw [c2p213_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_213) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_213).overflow = false
    rw [c2p213_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_213) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_213).overflow = false
    rw [c2p213_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_213) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_213).overflow = false
    rw [c2p213_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_213) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_213).overflow = false
    rw [c2p213_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_213) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_213).overflow = false
    rw [c2p213_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_213) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_213).overflow = false
    rw [c2p213_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_213) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_213).overflow = false
    rw [c2p213_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_213) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_213).overflow = false
    rw [c2p213_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_213) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_213).overflow = false
    rw [c2p213_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_213) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_213).overflow = false
    rw [c2p213_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_213) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_213).overflow = false
    rw [c2p213_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_213) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_213).overflow = false
    rw [c2p213_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 214. -/
def start_2_214 : Level := canon clock2 214

checkpoints c2p214 := sched2 from start_2_214

theorem period_2_214 : Period clock2 214 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_214 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p214_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_214) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_214).overflow = false
    rw [c2p214_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_214) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_214).overflow = false
    rw [c2p214_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_214) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_214).overflow = false
    rw [c2p214_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_214) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_214).overflow = false
    rw [c2p214_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_214) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_214).overflow = false
    rw [c2p214_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_214) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_214).overflow = false
    rw [c2p214_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_214) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_214).overflow = false
    rw [c2p214_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_214) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_214).overflow = false
    rw [c2p214_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_214) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_214).overflow = false
    rw [c2p214_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_214) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_214).overflow = false
    rw [c2p214_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_214) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_214).overflow = false
    rw [c2p214_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_214) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_214).overflow = false
    rw [c2p214_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_214) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_214).overflow = false
    rw [c2p214_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_214) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_214).overflow = false
    rw [c2p214_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_214) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_214).overflow = false
    rw [c2p214_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_214) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_214).overflow = false
    rw [c2p214_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_214) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_214).overflow = false
    rw [c2p214_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_214) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_214).overflow = false
    rw [c2p214_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_214) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_214).overflow = false
    rw [c2p214_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 215. -/
def start_2_215 : Level := canon clock2 215

checkpoints c2p215 := sched2 from start_2_215

theorem period_2_215 : Period clock2 215 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_215 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p215_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_215) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_215).overflow = false
    rw [c2p215_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_215) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_215).overflow = false
    rw [c2p215_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_215) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_215).overflow = false
    rw [c2p215_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_215) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_215).overflow = false
    rw [c2p215_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_215) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_215).overflow = false
    rw [c2p215_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_215) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_215).overflow = false
    rw [c2p215_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_215) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_215).overflow = false
    rw [c2p215_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_215) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_215).overflow = false
    rw [c2p215_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_215) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_215).overflow = false
    rw [c2p215_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_215) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_215).overflow = false
    rw [c2p215_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_215) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_215).overflow = false
    rw [c2p215_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_215) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_215).overflow = false
    rw [c2p215_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_215) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_215).overflow = false
    rw [c2p215_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_215) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_215).overflow = false
    rw [c2p215_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_215) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_215).overflow = false
    rw [c2p215_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_215) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_215).overflow = false
    rw [c2p215_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_215) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_215).overflow = false
    rw [c2p215_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_215) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_215).overflow = false
    rw [c2p215_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_215) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_215).overflow = false
    rw [c2p215_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 216. -/
def start_2_216 : Level := canon clock2 216

checkpoints c2p216 := sched2 from start_2_216

theorem period_2_216 : Period clock2 216 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_216 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p216_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_216) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_216).overflow = false
    rw [c2p216_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_216) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_216).overflow = false
    rw [c2p216_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_216) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_216).overflow = false
    rw [c2p216_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_216) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_216).overflow = false
    rw [c2p216_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_216) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_216).overflow = false
    rw [c2p216_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_216) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_216).overflow = false
    rw [c2p216_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_216) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_216).overflow = false
    rw [c2p216_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_216) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_216).overflow = false
    rw [c2p216_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_216) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_216).overflow = false
    rw [c2p216_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_216) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_216).overflow = false
    rw [c2p216_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_216) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_216).overflow = false
    rw [c2p216_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_216) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_216).overflow = false
    rw [c2p216_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_216) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_216).overflow = false
    rw [c2p216_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_216) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_216).overflow = false
    rw [c2p216_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_216) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_216).overflow = false
    rw [c2p216_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_216) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_216).overflow = false
    rw [c2p216_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_216) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_216).overflow = false
    rw [c2p216_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_216) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_216).overflow = false
    rw [c2p216_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_216) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_216).overflow = false
    rw [c2p216_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 217. -/
def start_2_217 : Level := canon clock2 217

checkpoints c2p217 := sched2 from start_2_217

theorem period_2_217 : Period clock2 217 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_217 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p217_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_217) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_217).overflow = false
    rw [c2p217_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_217) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_217).overflow = false
    rw [c2p217_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_217) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_217).overflow = false
    rw [c2p217_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_217) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_217).overflow = false
    rw [c2p217_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_217) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_217).overflow = false
    rw [c2p217_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_217) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_217).overflow = false
    rw [c2p217_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_217) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_217).overflow = false
    rw [c2p217_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_217) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_217).overflow = false
    rw [c2p217_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_217) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_217).overflow = false
    rw [c2p217_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_217) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_217).overflow = false
    rw [c2p217_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_217) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_217).overflow = false
    rw [c2p217_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_217) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_217).overflow = false
    rw [c2p217_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_217) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_217).overflow = false
    rw [c2p217_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_217) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_217).overflow = false
    rw [c2p217_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_217) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_217).overflow = false
    rw [c2p217_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_217) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_217).overflow = false
    rw [c2p217_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_217) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_217).overflow = false
    rw [c2p217_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_217) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_217).overflow = false
    rw [c2p217_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_217) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_217).overflow = false
    rw [c2p217_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 218. -/
def start_2_218 : Level := canon clock2 218

checkpoints c2p218 := sched2 from start_2_218

theorem period_2_218 : Period clock2 218 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_218 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p218_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_218) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_218).overflow = false
    rw [c2p218_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_218) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_218).overflow = false
    rw [c2p218_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_218) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_218).overflow = false
    rw [c2p218_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_218) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_218).overflow = false
    rw [c2p218_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_218) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_218).overflow = false
    rw [c2p218_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_218) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_218).overflow = false
    rw [c2p218_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_218) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_218).overflow = false
    rw [c2p218_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_218) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_218).overflow = false
    rw [c2p218_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_218) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_218).overflow = false
    rw [c2p218_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_218) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_218).overflow = false
    rw [c2p218_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_218) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_218).overflow = false
    rw [c2p218_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_218) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_218).overflow = false
    rw [c2p218_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_218) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_218).overflow = false
    rw [c2p218_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_218) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_218).overflow = false
    rw [c2p218_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_218) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_218).overflow = false
    rw [c2p218_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_218) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_218).overflow = false
    rw [c2p218_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_218) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_218).overflow = false
    rw [c2p218_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_218) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_218).overflow = false
    rw [c2p218_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_218) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_218).overflow = false
    rw [c2p218_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 219. -/
def start_2_219 : Level := canon clock2 219

checkpoints c2p219 := sched2 from start_2_219

theorem period_2_219 : Period clock2 219 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_219 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p219_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_219) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_219).overflow = false
    rw [c2p219_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_219) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_219).overflow = false
    rw [c2p219_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_219) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_219).overflow = false
    rw [c2p219_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_219) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_219).overflow = false
    rw [c2p219_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_219) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_219).overflow = false
    rw [c2p219_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_219) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_219).overflow = false
    rw [c2p219_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_219) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_219).overflow = false
    rw [c2p219_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_219) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_219).overflow = false
    rw [c2p219_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_219) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_219).overflow = false
    rw [c2p219_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_219) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_219).overflow = false
    rw [c2p219_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_219) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_219).overflow = false
    rw [c2p219_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_219) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_219).overflow = false
    rw [c2p219_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_219) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_219).overflow = false
    rw [c2p219_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_219) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_219).overflow = false
    rw [c2p219_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_219) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_219).overflow = false
    rw [c2p219_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_219) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_219).overflow = false
    rw [c2p219_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_219) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_219).overflow = false
    rw [c2p219_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_219) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_219).overflow = false
    rw [c2p219_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_219) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_219).overflow = false
    rw [c2p219_run_19]
    circuit_decide

theorem periods_2_200 (j : ℕ) (h1 : 200 ≤ j) (h2 : j < 220) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_200, period_2_201, period_2_202, period_2_203, period_2_204, period_2_205,
    period_2_206, period_2_207, period_2_208, period_2_209, period_2_210, period_2_211,
    period_2_212, period_2_213, period_2_214, period_2_215, period_2_216, period_2_217,
    period_2_218, period_2_219]

assert_standard_axioms periods_2_200

end Redstone.Exhaustive.HopperClock
