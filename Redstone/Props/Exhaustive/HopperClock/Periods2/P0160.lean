import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `160 ≤ j < 180` (`periods_2_160`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 160. -/
def start_2_160 : Level := canon clock2 160

checkpoints c2p160 := sched2 from start_2_160

theorem period_2_160 : Period clock2 160 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_160 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p160_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_160) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_160).overflow = false
    rw [c2p160_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_160) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_160).overflow = false
    rw [c2p160_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_160) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_160).overflow = false
    rw [c2p160_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_160) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_160).overflow = false
    rw [c2p160_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_160) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_160).overflow = false
    rw [c2p160_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_160) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_160).overflow = false
    rw [c2p160_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_160) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_160).overflow = false
    rw [c2p160_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_160) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_160).overflow = false
    rw [c2p160_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_160) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_160).overflow = false
    rw [c2p160_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_160) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_160).overflow = false
    rw [c2p160_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_160) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_160).overflow = false
    rw [c2p160_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_160) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_160).overflow = false
    rw [c2p160_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_160) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_160).overflow = false
    rw [c2p160_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_160) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_160).overflow = false
    rw [c2p160_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_160) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_160).overflow = false
    rw [c2p160_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_160) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_160).overflow = false
    rw [c2p160_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_160) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_160).overflow = false
    rw [c2p160_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_160) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_160).overflow = false
    rw [c2p160_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_160) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_160).overflow = false
    rw [c2p160_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 161. -/
def start_2_161 : Level := canon clock2 161

checkpoints c2p161 := sched2 from start_2_161

theorem period_2_161 : Period clock2 161 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_161 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p161_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_161) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_161).overflow = false
    rw [c2p161_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_161) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_161).overflow = false
    rw [c2p161_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_161) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_161).overflow = false
    rw [c2p161_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_161) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_161).overflow = false
    rw [c2p161_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_161) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_161).overflow = false
    rw [c2p161_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_161) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_161).overflow = false
    rw [c2p161_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_161) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_161).overflow = false
    rw [c2p161_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_161) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_161).overflow = false
    rw [c2p161_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_161) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_161).overflow = false
    rw [c2p161_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_161) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_161).overflow = false
    rw [c2p161_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_161) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_161).overflow = false
    rw [c2p161_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_161) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_161).overflow = false
    rw [c2p161_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_161) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_161).overflow = false
    rw [c2p161_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_161) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_161).overflow = false
    rw [c2p161_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_161) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_161).overflow = false
    rw [c2p161_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_161) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_161).overflow = false
    rw [c2p161_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_161) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_161).overflow = false
    rw [c2p161_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_161) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_161).overflow = false
    rw [c2p161_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_161) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_161).overflow = false
    rw [c2p161_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 162. -/
def start_2_162 : Level := canon clock2 162

checkpoints c2p162 := sched2 from start_2_162

theorem period_2_162 : Period clock2 162 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_162 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p162_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_162) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_162).overflow = false
    rw [c2p162_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_162) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_162).overflow = false
    rw [c2p162_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_162) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_162).overflow = false
    rw [c2p162_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_162) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_162).overflow = false
    rw [c2p162_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_162) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_162).overflow = false
    rw [c2p162_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_162) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_162).overflow = false
    rw [c2p162_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_162) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_162).overflow = false
    rw [c2p162_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_162) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_162).overflow = false
    rw [c2p162_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_162) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_162).overflow = false
    rw [c2p162_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_162) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_162).overflow = false
    rw [c2p162_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_162) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_162).overflow = false
    rw [c2p162_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_162) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_162).overflow = false
    rw [c2p162_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_162) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_162).overflow = false
    rw [c2p162_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_162) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_162).overflow = false
    rw [c2p162_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_162) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_162).overflow = false
    rw [c2p162_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_162) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_162).overflow = false
    rw [c2p162_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_162) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_162).overflow = false
    rw [c2p162_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_162) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_162).overflow = false
    rw [c2p162_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_162) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_162).overflow = false
    rw [c2p162_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 163. -/
def start_2_163 : Level := canon clock2 163

checkpoints c2p163 := sched2 from start_2_163

theorem period_2_163 : Period clock2 163 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_163 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p163_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_163) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_163).overflow = false
    rw [c2p163_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_163) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_163).overflow = false
    rw [c2p163_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_163) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_163).overflow = false
    rw [c2p163_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_163) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_163).overflow = false
    rw [c2p163_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_163) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_163).overflow = false
    rw [c2p163_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_163) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_163).overflow = false
    rw [c2p163_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_163) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_163).overflow = false
    rw [c2p163_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_163) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_163).overflow = false
    rw [c2p163_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_163) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_163).overflow = false
    rw [c2p163_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_163) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_163).overflow = false
    rw [c2p163_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_163) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_163).overflow = false
    rw [c2p163_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_163) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_163).overflow = false
    rw [c2p163_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_163) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_163).overflow = false
    rw [c2p163_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_163) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_163).overflow = false
    rw [c2p163_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_163) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_163).overflow = false
    rw [c2p163_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_163) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_163).overflow = false
    rw [c2p163_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_163) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_163).overflow = false
    rw [c2p163_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_163) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_163).overflow = false
    rw [c2p163_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_163) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_163).overflow = false
    rw [c2p163_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 164. -/
def start_2_164 : Level := canon clock2 164

checkpoints c2p164 := sched2 from start_2_164

theorem period_2_164 : Period clock2 164 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_164 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p164_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_164) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_164).overflow = false
    rw [c2p164_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_164) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_164).overflow = false
    rw [c2p164_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_164) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_164).overflow = false
    rw [c2p164_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_164) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_164).overflow = false
    rw [c2p164_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_164) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_164).overflow = false
    rw [c2p164_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_164) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_164).overflow = false
    rw [c2p164_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_164) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_164).overflow = false
    rw [c2p164_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_164) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_164).overflow = false
    rw [c2p164_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_164) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_164).overflow = false
    rw [c2p164_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_164) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_164).overflow = false
    rw [c2p164_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_164) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_164).overflow = false
    rw [c2p164_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_164) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_164).overflow = false
    rw [c2p164_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_164) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_164).overflow = false
    rw [c2p164_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_164) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_164).overflow = false
    rw [c2p164_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_164) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_164).overflow = false
    rw [c2p164_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_164) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_164).overflow = false
    rw [c2p164_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_164) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_164).overflow = false
    rw [c2p164_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_164) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_164).overflow = false
    rw [c2p164_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_164) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_164).overflow = false
    rw [c2p164_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 165. -/
def start_2_165 : Level := canon clock2 165

checkpoints c2p165 := sched2 from start_2_165

theorem period_2_165 : Period clock2 165 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_165 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p165_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_165) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_165).overflow = false
    rw [c2p165_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_165) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_165).overflow = false
    rw [c2p165_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_165) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_165).overflow = false
    rw [c2p165_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_165) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_165).overflow = false
    rw [c2p165_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_165) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_165).overflow = false
    rw [c2p165_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_165) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_165).overflow = false
    rw [c2p165_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_165) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_165).overflow = false
    rw [c2p165_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_165) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_165).overflow = false
    rw [c2p165_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_165) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_165).overflow = false
    rw [c2p165_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_165) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_165).overflow = false
    rw [c2p165_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_165) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_165).overflow = false
    rw [c2p165_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_165) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_165).overflow = false
    rw [c2p165_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_165) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_165).overflow = false
    rw [c2p165_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_165) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_165).overflow = false
    rw [c2p165_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_165) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_165).overflow = false
    rw [c2p165_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_165) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_165).overflow = false
    rw [c2p165_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_165) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_165).overflow = false
    rw [c2p165_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_165) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_165).overflow = false
    rw [c2p165_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_165) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_165).overflow = false
    rw [c2p165_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 166. -/
def start_2_166 : Level := canon clock2 166

checkpoints c2p166 := sched2 from start_2_166

theorem period_2_166 : Period clock2 166 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_166 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p166_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_166) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_166).overflow = false
    rw [c2p166_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_166) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_166).overflow = false
    rw [c2p166_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_166) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_166).overflow = false
    rw [c2p166_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_166) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_166).overflow = false
    rw [c2p166_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_166) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_166).overflow = false
    rw [c2p166_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_166) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_166).overflow = false
    rw [c2p166_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_166) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_166).overflow = false
    rw [c2p166_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_166) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_166).overflow = false
    rw [c2p166_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_166) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_166).overflow = false
    rw [c2p166_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_166) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_166).overflow = false
    rw [c2p166_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_166) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_166).overflow = false
    rw [c2p166_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_166) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_166).overflow = false
    rw [c2p166_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_166) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_166).overflow = false
    rw [c2p166_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_166) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_166).overflow = false
    rw [c2p166_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_166) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_166).overflow = false
    rw [c2p166_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_166) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_166).overflow = false
    rw [c2p166_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_166) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_166).overflow = false
    rw [c2p166_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_166) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_166).overflow = false
    rw [c2p166_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_166) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_166).overflow = false
    rw [c2p166_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 167. -/
def start_2_167 : Level := canon clock2 167

checkpoints c2p167 := sched2 from start_2_167

theorem period_2_167 : Period clock2 167 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_167 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p167_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_167) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_167).overflow = false
    rw [c2p167_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_167) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_167).overflow = false
    rw [c2p167_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_167) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_167).overflow = false
    rw [c2p167_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_167) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_167).overflow = false
    rw [c2p167_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_167) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_167).overflow = false
    rw [c2p167_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_167) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_167).overflow = false
    rw [c2p167_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_167) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_167).overflow = false
    rw [c2p167_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_167) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_167).overflow = false
    rw [c2p167_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_167) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_167).overflow = false
    rw [c2p167_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_167) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_167).overflow = false
    rw [c2p167_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_167) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_167).overflow = false
    rw [c2p167_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_167) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_167).overflow = false
    rw [c2p167_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_167) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_167).overflow = false
    rw [c2p167_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_167) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_167).overflow = false
    rw [c2p167_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_167) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_167).overflow = false
    rw [c2p167_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_167) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_167).overflow = false
    rw [c2p167_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_167) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_167).overflow = false
    rw [c2p167_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_167) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_167).overflow = false
    rw [c2p167_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_167) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_167).overflow = false
    rw [c2p167_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 168. -/
def start_2_168 : Level := canon clock2 168

checkpoints c2p168 := sched2 from start_2_168

theorem period_2_168 : Period clock2 168 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_168 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p168_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_168) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_168).overflow = false
    rw [c2p168_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_168) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_168).overflow = false
    rw [c2p168_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_168) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_168).overflow = false
    rw [c2p168_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_168) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_168).overflow = false
    rw [c2p168_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_168) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_168).overflow = false
    rw [c2p168_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_168) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_168).overflow = false
    rw [c2p168_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_168) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_168).overflow = false
    rw [c2p168_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_168) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_168).overflow = false
    rw [c2p168_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_168) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_168).overflow = false
    rw [c2p168_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_168) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_168).overflow = false
    rw [c2p168_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_168) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_168).overflow = false
    rw [c2p168_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_168) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_168).overflow = false
    rw [c2p168_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_168) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_168).overflow = false
    rw [c2p168_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_168) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_168).overflow = false
    rw [c2p168_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_168) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_168).overflow = false
    rw [c2p168_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_168) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_168).overflow = false
    rw [c2p168_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_168) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_168).overflow = false
    rw [c2p168_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_168) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_168).overflow = false
    rw [c2p168_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_168) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_168).overflow = false
    rw [c2p168_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 169. -/
def start_2_169 : Level := canon clock2 169

checkpoints c2p169 := sched2 from start_2_169

theorem period_2_169 : Period clock2 169 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_169 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p169_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_169) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_169).overflow = false
    rw [c2p169_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_169) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_169).overflow = false
    rw [c2p169_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_169) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_169).overflow = false
    rw [c2p169_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_169) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_169).overflow = false
    rw [c2p169_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_169) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_169).overflow = false
    rw [c2p169_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_169) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_169).overflow = false
    rw [c2p169_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_169) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_169).overflow = false
    rw [c2p169_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_169) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_169).overflow = false
    rw [c2p169_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_169) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_169).overflow = false
    rw [c2p169_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_169) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_169).overflow = false
    rw [c2p169_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_169) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_169).overflow = false
    rw [c2p169_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_169) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_169).overflow = false
    rw [c2p169_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_169) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_169).overflow = false
    rw [c2p169_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_169) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_169).overflow = false
    rw [c2p169_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_169) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_169).overflow = false
    rw [c2p169_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_169) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_169).overflow = false
    rw [c2p169_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_169) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_169).overflow = false
    rw [c2p169_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_169) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_169).overflow = false
    rw [c2p169_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_169) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_169).overflow = false
    rw [c2p169_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 170. -/
def start_2_170 : Level := canon clock2 170

checkpoints c2p170 := sched2 from start_2_170

theorem period_2_170 : Period clock2 170 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_170 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p170_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_170) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_170).overflow = false
    rw [c2p170_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_170) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_170).overflow = false
    rw [c2p170_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_170) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_170).overflow = false
    rw [c2p170_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_170) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_170).overflow = false
    rw [c2p170_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_170) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_170).overflow = false
    rw [c2p170_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_170) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_170).overflow = false
    rw [c2p170_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_170) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_170).overflow = false
    rw [c2p170_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_170) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_170).overflow = false
    rw [c2p170_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_170) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_170).overflow = false
    rw [c2p170_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_170) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_170).overflow = false
    rw [c2p170_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_170) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_170).overflow = false
    rw [c2p170_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_170) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_170).overflow = false
    rw [c2p170_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_170) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_170).overflow = false
    rw [c2p170_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_170) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_170).overflow = false
    rw [c2p170_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_170) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_170).overflow = false
    rw [c2p170_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_170) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_170).overflow = false
    rw [c2p170_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_170) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_170).overflow = false
    rw [c2p170_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_170) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_170).overflow = false
    rw [c2p170_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_170) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_170).overflow = false
    rw [c2p170_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 171. -/
def start_2_171 : Level := canon clock2 171

checkpoints c2p171 := sched2 from start_2_171

theorem period_2_171 : Period clock2 171 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_171 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p171_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_171) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_171).overflow = false
    rw [c2p171_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_171) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_171).overflow = false
    rw [c2p171_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_171) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_171).overflow = false
    rw [c2p171_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_171) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_171).overflow = false
    rw [c2p171_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_171) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_171).overflow = false
    rw [c2p171_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_171) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_171).overflow = false
    rw [c2p171_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_171) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_171).overflow = false
    rw [c2p171_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_171) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_171).overflow = false
    rw [c2p171_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_171) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_171).overflow = false
    rw [c2p171_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_171) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_171).overflow = false
    rw [c2p171_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_171) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_171).overflow = false
    rw [c2p171_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_171) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_171).overflow = false
    rw [c2p171_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_171) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_171).overflow = false
    rw [c2p171_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_171) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_171).overflow = false
    rw [c2p171_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_171) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_171).overflow = false
    rw [c2p171_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_171) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_171).overflow = false
    rw [c2p171_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_171) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_171).overflow = false
    rw [c2p171_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_171) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_171).overflow = false
    rw [c2p171_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_171) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_171).overflow = false
    rw [c2p171_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 172. -/
def start_2_172 : Level := canon clock2 172

checkpoints c2p172 := sched2 from start_2_172

theorem period_2_172 : Period clock2 172 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_172 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p172_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_172) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_172).overflow = false
    rw [c2p172_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_172) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_172).overflow = false
    rw [c2p172_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_172) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_172).overflow = false
    rw [c2p172_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_172) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_172).overflow = false
    rw [c2p172_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_172) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_172).overflow = false
    rw [c2p172_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_172) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_172).overflow = false
    rw [c2p172_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_172) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_172).overflow = false
    rw [c2p172_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_172) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_172).overflow = false
    rw [c2p172_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_172) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_172).overflow = false
    rw [c2p172_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_172) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_172).overflow = false
    rw [c2p172_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_172) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_172).overflow = false
    rw [c2p172_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_172) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_172).overflow = false
    rw [c2p172_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_172) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_172).overflow = false
    rw [c2p172_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_172) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_172).overflow = false
    rw [c2p172_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_172) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_172).overflow = false
    rw [c2p172_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_172) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_172).overflow = false
    rw [c2p172_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_172) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_172).overflow = false
    rw [c2p172_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_172) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_172).overflow = false
    rw [c2p172_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_172) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_172).overflow = false
    rw [c2p172_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 173. -/
def start_2_173 : Level := canon clock2 173

checkpoints c2p173 := sched2 from start_2_173

theorem period_2_173 : Period clock2 173 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_173 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p173_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_173) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_173).overflow = false
    rw [c2p173_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_173) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_173).overflow = false
    rw [c2p173_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_173) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_173).overflow = false
    rw [c2p173_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_173) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_173).overflow = false
    rw [c2p173_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_173) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_173).overflow = false
    rw [c2p173_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_173) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_173).overflow = false
    rw [c2p173_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_173) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_173).overflow = false
    rw [c2p173_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_173) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_173).overflow = false
    rw [c2p173_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_173) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_173).overflow = false
    rw [c2p173_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_173) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_173).overflow = false
    rw [c2p173_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_173) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_173).overflow = false
    rw [c2p173_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_173) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_173).overflow = false
    rw [c2p173_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_173) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_173).overflow = false
    rw [c2p173_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_173) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_173).overflow = false
    rw [c2p173_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_173) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_173).overflow = false
    rw [c2p173_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_173) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_173).overflow = false
    rw [c2p173_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_173) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_173).overflow = false
    rw [c2p173_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_173) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_173).overflow = false
    rw [c2p173_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_173) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_173).overflow = false
    rw [c2p173_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 174. -/
def start_2_174 : Level := canon clock2 174

checkpoints c2p174 := sched2 from start_2_174

theorem period_2_174 : Period clock2 174 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_174 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p174_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_174) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_174).overflow = false
    rw [c2p174_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_174) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_174).overflow = false
    rw [c2p174_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_174) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_174).overflow = false
    rw [c2p174_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_174) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_174).overflow = false
    rw [c2p174_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_174) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_174).overflow = false
    rw [c2p174_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_174) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_174).overflow = false
    rw [c2p174_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_174) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_174).overflow = false
    rw [c2p174_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_174) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_174).overflow = false
    rw [c2p174_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_174) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_174).overflow = false
    rw [c2p174_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_174) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_174).overflow = false
    rw [c2p174_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_174) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_174).overflow = false
    rw [c2p174_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_174) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_174).overflow = false
    rw [c2p174_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_174) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_174).overflow = false
    rw [c2p174_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_174) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_174).overflow = false
    rw [c2p174_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_174) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_174).overflow = false
    rw [c2p174_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_174) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_174).overflow = false
    rw [c2p174_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_174) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_174).overflow = false
    rw [c2p174_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_174) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_174).overflow = false
    rw [c2p174_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_174) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_174).overflow = false
    rw [c2p174_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 175. -/
def start_2_175 : Level := canon clock2 175

checkpoints c2p175 := sched2 from start_2_175

theorem period_2_175 : Period clock2 175 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_175 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p175_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_175) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_175).overflow = false
    rw [c2p175_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_175) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_175).overflow = false
    rw [c2p175_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_175) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_175).overflow = false
    rw [c2p175_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_175) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_175).overflow = false
    rw [c2p175_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_175) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_175).overflow = false
    rw [c2p175_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_175) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_175).overflow = false
    rw [c2p175_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_175) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_175).overflow = false
    rw [c2p175_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_175) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_175).overflow = false
    rw [c2p175_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_175) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_175).overflow = false
    rw [c2p175_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_175) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_175).overflow = false
    rw [c2p175_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_175) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_175).overflow = false
    rw [c2p175_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_175) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_175).overflow = false
    rw [c2p175_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_175) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_175).overflow = false
    rw [c2p175_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_175) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_175).overflow = false
    rw [c2p175_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_175) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_175).overflow = false
    rw [c2p175_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_175) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_175).overflow = false
    rw [c2p175_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_175) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_175).overflow = false
    rw [c2p175_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_175) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_175).overflow = false
    rw [c2p175_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_175) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_175).overflow = false
    rw [c2p175_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 176. -/
def start_2_176 : Level := canon clock2 176

checkpoints c2p176 := sched2 from start_2_176

theorem period_2_176 : Period clock2 176 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_176 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p176_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_176) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_176).overflow = false
    rw [c2p176_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_176) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_176).overflow = false
    rw [c2p176_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_176) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_176).overflow = false
    rw [c2p176_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_176) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_176).overflow = false
    rw [c2p176_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_176) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_176).overflow = false
    rw [c2p176_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_176) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_176).overflow = false
    rw [c2p176_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_176) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_176).overflow = false
    rw [c2p176_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_176) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_176).overflow = false
    rw [c2p176_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_176) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_176).overflow = false
    rw [c2p176_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_176) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_176).overflow = false
    rw [c2p176_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_176) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_176).overflow = false
    rw [c2p176_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_176) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_176).overflow = false
    rw [c2p176_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_176) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_176).overflow = false
    rw [c2p176_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_176) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_176).overflow = false
    rw [c2p176_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_176) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_176).overflow = false
    rw [c2p176_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_176) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_176).overflow = false
    rw [c2p176_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_176) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_176).overflow = false
    rw [c2p176_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_176) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_176).overflow = false
    rw [c2p176_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_176) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_176).overflow = false
    rw [c2p176_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 177. -/
def start_2_177 : Level := canon clock2 177

checkpoints c2p177 := sched2 from start_2_177

theorem period_2_177 : Period clock2 177 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_177 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p177_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_177) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_177).overflow = false
    rw [c2p177_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_177) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_177).overflow = false
    rw [c2p177_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_177) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_177).overflow = false
    rw [c2p177_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_177) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_177).overflow = false
    rw [c2p177_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_177) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_177).overflow = false
    rw [c2p177_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_177) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_177).overflow = false
    rw [c2p177_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_177) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_177).overflow = false
    rw [c2p177_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_177) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_177).overflow = false
    rw [c2p177_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_177) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_177).overflow = false
    rw [c2p177_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_177) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_177).overflow = false
    rw [c2p177_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_177) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_177).overflow = false
    rw [c2p177_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_177) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_177).overflow = false
    rw [c2p177_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_177) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_177).overflow = false
    rw [c2p177_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_177) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_177).overflow = false
    rw [c2p177_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_177) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_177).overflow = false
    rw [c2p177_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_177) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_177).overflow = false
    rw [c2p177_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_177) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_177).overflow = false
    rw [c2p177_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_177) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_177).overflow = false
    rw [c2p177_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_177) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_177).overflow = false
    rw [c2p177_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 178. -/
def start_2_178 : Level := canon clock2 178

checkpoints c2p178 := sched2 from start_2_178

theorem period_2_178 : Period clock2 178 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_178 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p178_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_178) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_178).overflow = false
    rw [c2p178_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_178) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_178).overflow = false
    rw [c2p178_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_178) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_178).overflow = false
    rw [c2p178_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_178) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_178).overflow = false
    rw [c2p178_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_178) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_178).overflow = false
    rw [c2p178_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_178) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_178).overflow = false
    rw [c2p178_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_178) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_178).overflow = false
    rw [c2p178_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_178) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_178).overflow = false
    rw [c2p178_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_178) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_178).overflow = false
    rw [c2p178_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_178) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_178).overflow = false
    rw [c2p178_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_178) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_178).overflow = false
    rw [c2p178_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_178) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_178).overflow = false
    rw [c2p178_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_178) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_178).overflow = false
    rw [c2p178_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_178) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_178).overflow = false
    rw [c2p178_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_178) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_178).overflow = false
    rw [c2p178_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_178) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_178).overflow = false
    rw [c2p178_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_178) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_178).overflow = false
    rw [c2p178_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_178) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_178).overflow = false
    rw [c2p178_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_178) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_178).overflow = false
    rw [c2p178_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 179. -/
def start_2_179 : Level := canon clock2 179

checkpoints c2p179 := sched2 from start_2_179

theorem period_2_179 : Period clock2 179 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_179 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p179_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_179) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_179).overflow = false
    rw [c2p179_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_179) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_179).overflow = false
    rw [c2p179_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_179) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_179).overflow = false
    rw [c2p179_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_179) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_179).overflow = false
    rw [c2p179_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_179) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_179).overflow = false
    rw [c2p179_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_179) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_179).overflow = false
    rw [c2p179_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_179) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_179).overflow = false
    rw [c2p179_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_179) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_179).overflow = false
    rw [c2p179_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_179) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_179).overflow = false
    rw [c2p179_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_179) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_179).overflow = false
    rw [c2p179_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_179) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_179).overflow = false
    rw [c2p179_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_179) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_179).overflow = false
    rw [c2p179_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_179) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_179).overflow = false
    rw [c2p179_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_179) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_179).overflow = false
    rw [c2p179_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_179) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_179).overflow = false
    rw [c2p179_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_179) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_179).overflow = false
    rw [c2p179_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_179) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_179).overflow = false
    rw [c2p179_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_179) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_179).overflow = false
    rw [c2p179_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_179) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_179).overflow = false
    rw [c2p179_run_19]
    circuit_decide

theorem periods_2_160 (j : ℕ) (h1 : 160 ≤ j) (h2 : j < 180) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_160, period_2_161, period_2_162, period_2_163, period_2_164, period_2_165,
    period_2_166, period_2_167, period_2_168, period_2_169, period_2_170, period_2_171,
    period_2_172, period_2_173, period_2_174, period_2_175, period_2_176, period_2_177,
    period_2_178, period_2_179]

assert_standard_axioms periods_2_160

end Redstone.Exhaustive.HopperClock
