import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `140 ≤ j < 160` (`periods_2_140`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 140. -/
def start_2_140 : Level := canon clock2 140

checkpoints c2p140 := sched2 from start_2_140

theorem period_2_140 : Period clock2 140 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_140 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p140_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_140) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_140).overflow = false
    rw [c2p140_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_140) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_140).overflow = false
    rw [c2p140_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_140) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_140).overflow = false
    rw [c2p140_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_140) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_140).overflow = false
    rw [c2p140_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_140) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_140).overflow = false
    rw [c2p140_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_140) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_140).overflow = false
    rw [c2p140_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_140) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_140).overflow = false
    rw [c2p140_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_140) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_140).overflow = false
    rw [c2p140_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_140) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_140).overflow = false
    rw [c2p140_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_140) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_140).overflow = false
    rw [c2p140_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_140) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_140).overflow = false
    rw [c2p140_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_140) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_140).overflow = false
    rw [c2p140_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_140) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_140).overflow = false
    rw [c2p140_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_140) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_140).overflow = false
    rw [c2p140_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_140) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_140).overflow = false
    rw [c2p140_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_140) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_140).overflow = false
    rw [c2p140_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_140) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_140).overflow = false
    rw [c2p140_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_140) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_140).overflow = false
    rw [c2p140_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_140) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_140).overflow = false
    rw [c2p140_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 141. -/
def start_2_141 : Level := canon clock2 141

checkpoints c2p141 := sched2 from start_2_141

theorem period_2_141 : Period clock2 141 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_141 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p141_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_141) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_141).overflow = false
    rw [c2p141_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_141) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_141).overflow = false
    rw [c2p141_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_141) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_141).overflow = false
    rw [c2p141_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_141) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_141).overflow = false
    rw [c2p141_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_141) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_141).overflow = false
    rw [c2p141_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_141) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_141).overflow = false
    rw [c2p141_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_141) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_141).overflow = false
    rw [c2p141_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_141) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_141).overflow = false
    rw [c2p141_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_141) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_141).overflow = false
    rw [c2p141_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_141) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_141).overflow = false
    rw [c2p141_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_141) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_141).overflow = false
    rw [c2p141_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_141) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_141).overflow = false
    rw [c2p141_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_141) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_141).overflow = false
    rw [c2p141_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_141) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_141).overflow = false
    rw [c2p141_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_141) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_141).overflow = false
    rw [c2p141_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_141) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_141).overflow = false
    rw [c2p141_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_141) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_141).overflow = false
    rw [c2p141_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_141) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_141).overflow = false
    rw [c2p141_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_141) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_141).overflow = false
    rw [c2p141_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 142. -/
def start_2_142 : Level := canon clock2 142

checkpoints c2p142 := sched2 from start_2_142

theorem period_2_142 : Period clock2 142 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_142 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p142_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_142) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_142).overflow = false
    rw [c2p142_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_142) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_142).overflow = false
    rw [c2p142_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_142) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_142).overflow = false
    rw [c2p142_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_142) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_142).overflow = false
    rw [c2p142_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_142) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_142).overflow = false
    rw [c2p142_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_142) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_142).overflow = false
    rw [c2p142_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_142) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_142).overflow = false
    rw [c2p142_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_142) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_142).overflow = false
    rw [c2p142_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_142) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_142).overflow = false
    rw [c2p142_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_142) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_142).overflow = false
    rw [c2p142_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_142) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_142).overflow = false
    rw [c2p142_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_142) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_142).overflow = false
    rw [c2p142_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_142) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_142).overflow = false
    rw [c2p142_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_142) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_142).overflow = false
    rw [c2p142_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_142) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_142).overflow = false
    rw [c2p142_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_142) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_142).overflow = false
    rw [c2p142_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_142) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_142).overflow = false
    rw [c2p142_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_142) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_142).overflow = false
    rw [c2p142_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_142) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_142).overflow = false
    rw [c2p142_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 143. -/
def start_2_143 : Level := canon clock2 143

checkpoints c2p143 := sched2 from start_2_143

theorem period_2_143 : Period clock2 143 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_143 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p143_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_143) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_143).overflow = false
    rw [c2p143_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_143) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_143).overflow = false
    rw [c2p143_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_143) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_143).overflow = false
    rw [c2p143_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_143) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_143).overflow = false
    rw [c2p143_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_143) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_143).overflow = false
    rw [c2p143_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_143) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_143).overflow = false
    rw [c2p143_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_143) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_143).overflow = false
    rw [c2p143_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_143) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_143).overflow = false
    rw [c2p143_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_143) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_143).overflow = false
    rw [c2p143_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_143) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_143).overflow = false
    rw [c2p143_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_143) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_143).overflow = false
    rw [c2p143_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_143) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_143).overflow = false
    rw [c2p143_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_143) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_143).overflow = false
    rw [c2p143_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_143) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_143).overflow = false
    rw [c2p143_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_143) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_143).overflow = false
    rw [c2p143_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_143) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_143).overflow = false
    rw [c2p143_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_143) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_143).overflow = false
    rw [c2p143_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_143) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_143).overflow = false
    rw [c2p143_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_143) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_143).overflow = false
    rw [c2p143_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 144. -/
def start_2_144 : Level := canon clock2 144

checkpoints c2p144 := sched2 from start_2_144

theorem period_2_144 : Period clock2 144 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_144 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p144_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_144) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_144).overflow = false
    rw [c2p144_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_144) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_144).overflow = false
    rw [c2p144_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_144) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_144).overflow = false
    rw [c2p144_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_144) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_144).overflow = false
    rw [c2p144_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_144) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_144).overflow = false
    rw [c2p144_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_144) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_144).overflow = false
    rw [c2p144_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_144) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_144).overflow = false
    rw [c2p144_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_144) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_144).overflow = false
    rw [c2p144_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_144) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_144).overflow = false
    rw [c2p144_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_144) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_144).overflow = false
    rw [c2p144_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_144) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_144).overflow = false
    rw [c2p144_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_144) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_144).overflow = false
    rw [c2p144_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_144) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_144).overflow = false
    rw [c2p144_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_144) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_144).overflow = false
    rw [c2p144_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_144) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_144).overflow = false
    rw [c2p144_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_144) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_144).overflow = false
    rw [c2p144_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_144) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_144).overflow = false
    rw [c2p144_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_144) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_144).overflow = false
    rw [c2p144_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_144) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_144).overflow = false
    rw [c2p144_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 145. -/
def start_2_145 : Level := canon clock2 145

checkpoints c2p145 := sched2 from start_2_145

theorem period_2_145 : Period clock2 145 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_145 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p145_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_145) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_145).overflow = false
    rw [c2p145_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_145) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_145).overflow = false
    rw [c2p145_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_145) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_145).overflow = false
    rw [c2p145_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_145) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_145).overflow = false
    rw [c2p145_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_145) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_145).overflow = false
    rw [c2p145_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_145) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_145).overflow = false
    rw [c2p145_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_145) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_145).overflow = false
    rw [c2p145_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_145) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_145).overflow = false
    rw [c2p145_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_145) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_145).overflow = false
    rw [c2p145_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_145) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_145).overflow = false
    rw [c2p145_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_145) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_145).overflow = false
    rw [c2p145_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_145) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_145).overflow = false
    rw [c2p145_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_145) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_145).overflow = false
    rw [c2p145_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_145) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_145).overflow = false
    rw [c2p145_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_145) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_145).overflow = false
    rw [c2p145_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_145) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_145).overflow = false
    rw [c2p145_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_145) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_145).overflow = false
    rw [c2p145_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_145) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_145).overflow = false
    rw [c2p145_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_145) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_145).overflow = false
    rw [c2p145_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 146. -/
def start_2_146 : Level := canon clock2 146

checkpoints c2p146 := sched2 from start_2_146

theorem period_2_146 : Period clock2 146 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_146 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p146_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_146) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_146).overflow = false
    rw [c2p146_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_146) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_146).overflow = false
    rw [c2p146_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_146) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_146).overflow = false
    rw [c2p146_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_146) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_146).overflow = false
    rw [c2p146_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_146) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_146).overflow = false
    rw [c2p146_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_146) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_146).overflow = false
    rw [c2p146_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_146) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_146).overflow = false
    rw [c2p146_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_146) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_146).overflow = false
    rw [c2p146_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_146) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_146).overflow = false
    rw [c2p146_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_146) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_146).overflow = false
    rw [c2p146_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_146) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_146).overflow = false
    rw [c2p146_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_146) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_146).overflow = false
    rw [c2p146_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_146) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_146).overflow = false
    rw [c2p146_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_146) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_146).overflow = false
    rw [c2p146_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_146) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_146).overflow = false
    rw [c2p146_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_146) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_146).overflow = false
    rw [c2p146_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_146) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_146).overflow = false
    rw [c2p146_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_146) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_146).overflow = false
    rw [c2p146_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_146) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_146).overflow = false
    rw [c2p146_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 147. -/
def start_2_147 : Level := canon clock2 147

checkpoints c2p147 := sched2 from start_2_147

theorem period_2_147 : Period clock2 147 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_147 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p147_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_147) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_147).overflow = false
    rw [c2p147_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_147) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_147).overflow = false
    rw [c2p147_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_147) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_147).overflow = false
    rw [c2p147_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_147) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_147).overflow = false
    rw [c2p147_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_147) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_147).overflow = false
    rw [c2p147_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_147) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_147).overflow = false
    rw [c2p147_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_147) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_147).overflow = false
    rw [c2p147_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_147) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_147).overflow = false
    rw [c2p147_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_147) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_147).overflow = false
    rw [c2p147_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_147) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_147).overflow = false
    rw [c2p147_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_147) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_147).overflow = false
    rw [c2p147_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_147) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_147).overflow = false
    rw [c2p147_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_147) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_147).overflow = false
    rw [c2p147_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_147) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_147).overflow = false
    rw [c2p147_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_147) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_147).overflow = false
    rw [c2p147_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_147) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_147).overflow = false
    rw [c2p147_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_147) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_147).overflow = false
    rw [c2p147_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_147) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_147).overflow = false
    rw [c2p147_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_147) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_147).overflow = false
    rw [c2p147_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 148. -/
def start_2_148 : Level := canon clock2 148

checkpoints c2p148 := sched2 from start_2_148

theorem period_2_148 : Period clock2 148 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_148 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p148_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_148) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_148).overflow = false
    rw [c2p148_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_148) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_148).overflow = false
    rw [c2p148_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_148) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_148).overflow = false
    rw [c2p148_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_148) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_148).overflow = false
    rw [c2p148_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_148) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_148).overflow = false
    rw [c2p148_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_148) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_148).overflow = false
    rw [c2p148_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_148) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_148).overflow = false
    rw [c2p148_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_148) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_148).overflow = false
    rw [c2p148_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_148) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_148).overflow = false
    rw [c2p148_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_148) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_148).overflow = false
    rw [c2p148_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_148) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_148).overflow = false
    rw [c2p148_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_148) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_148).overflow = false
    rw [c2p148_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_148) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_148).overflow = false
    rw [c2p148_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_148) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_148).overflow = false
    rw [c2p148_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_148) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_148).overflow = false
    rw [c2p148_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_148) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_148).overflow = false
    rw [c2p148_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_148) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_148).overflow = false
    rw [c2p148_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_148) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_148).overflow = false
    rw [c2p148_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_148) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_148).overflow = false
    rw [c2p148_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 149. -/
def start_2_149 : Level := canon clock2 149

checkpoints c2p149 := sched2 from start_2_149

theorem period_2_149 : Period clock2 149 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_149 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p149_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_149) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_149).overflow = false
    rw [c2p149_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_149) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_149).overflow = false
    rw [c2p149_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_149) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_149).overflow = false
    rw [c2p149_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_149) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_149).overflow = false
    rw [c2p149_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_149) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_149).overflow = false
    rw [c2p149_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_149) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_149).overflow = false
    rw [c2p149_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_149) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_149).overflow = false
    rw [c2p149_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_149) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_149).overflow = false
    rw [c2p149_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_149) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_149).overflow = false
    rw [c2p149_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_149) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_149).overflow = false
    rw [c2p149_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_149) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_149).overflow = false
    rw [c2p149_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_149) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_149).overflow = false
    rw [c2p149_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_149) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_149).overflow = false
    rw [c2p149_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_149) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_149).overflow = false
    rw [c2p149_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_149) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_149).overflow = false
    rw [c2p149_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_149) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_149).overflow = false
    rw [c2p149_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_149) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_149).overflow = false
    rw [c2p149_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_149) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_149).overflow = false
    rw [c2p149_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_149) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_149).overflow = false
    rw [c2p149_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 150. -/
def start_2_150 : Level := canon clock2 150

checkpoints c2p150 := sched2 from start_2_150

theorem period_2_150 : Period clock2 150 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_150 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p150_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_150) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_150).overflow = false
    rw [c2p150_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_150) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_150).overflow = false
    rw [c2p150_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_150) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_150).overflow = false
    rw [c2p150_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_150) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_150).overflow = false
    rw [c2p150_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_150) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_150).overflow = false
    rw [c2p150_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_150) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_150).overflow = false
    rw [c2p150_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_150) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_150).overflow = false
    rw [c2p150_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_150) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_150).overflow = false
    rw [c2p150_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_150) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_150).overflow = false
    rw [c2p150_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_150) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_150).overflow = false
    rw [c2p150_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_150) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_150).overflow = false
    rw [c2p150_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_150) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_150).overflow = false
    rw [c2p150_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_150) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_150).overflow = false
    rw [c2p150_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_150) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_150).overflow = false
    rw [c2p150_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_150) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_150).overflow = false
    rw [c2p150_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_150) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_150).overflow = false
    rw [c2p150_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_150) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_150).overflow = false
    rw [c2p150_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_150) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_150).overflow = false
    rw [c2p150_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_150) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_150).overflow = false
    rw [c2p150_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 151. -/
def start_2_151 : Level := canon clock2 151

checkpoints c2p151 := sched2 from start_2_151

theorem period_2_151 : Period clock2 151 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_151 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p151_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_151) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_151).overflow = false
    rw [c2p151_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_151) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_151).overflow = false
    rw [c2p151_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_151) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_151).overflow = false
    rw [c2p151_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_151) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_151).overflow = false
    rw [c2p151_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_151) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_151).overflow = false
    rw [c2p151_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_151) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_151).overflow = false
    rw [c2p151_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_151) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_151).overflow = false
    rw [c2p151_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_151) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_151).overflow = false
    rw [c2p151_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_151) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_151).overflow = false
    rw [c2p151_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_151) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_151).overflow = false
    rw [c2p151_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_151) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_151).overflow = false
    rw [c2p151_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_151) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_151).overflow = false
    rw [c2p151_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_151) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_151).overflow = false
    rw [c2p151_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_151) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_151).overflow = false
    rw [c2p151_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_151) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_151).overflow = false
    rw [c2p151_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_151) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_151).overflow = false
    rw [c2p151_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_151) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_151).overflow = false
    rw [c2p151_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_151) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_151).overflow = false
    rw [c2p151_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_151) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_151).overflow = false
    rw [c2p151_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 152. -/
def start_2_152 : Level := canon clock2 152

checkpoints c2p152 := sched2 from start_2_152

theorem period_2_152 : Period clock2 152 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_152 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p152_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_152) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_152).overflow = false
    rw [c2p152_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_152) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_152).overflow = false
    rw [c2p152_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_152) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_152).overflow = false
    rw [c2p152_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_152) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_152).overflow = false
    rw [c2p152_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_152) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_152).overflow = false
    rw [c2p152_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_152) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_152).overflow = false
    rw [c2p152_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_152) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_152).overflow = false
    rw [c2p152_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_152) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_152).overflow = false
    rw [c2p152_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_152) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_152).overflow = false
    rw [c2p152_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_152) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_152).overflow = false
    rw [c2p152_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_152) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_152).overflow = false
    rw [c2p152_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_152) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_152).overflow = false
    rw [c2p152_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_152) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_152).overflow = false
    rw [c2p152_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_152) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_152).overflow = false
    rw [c2p152_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_152) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_152).overflow = false
    rw [c2p152_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_152) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_152).overflow = false
    rw [c2p152_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_152) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_152).overflow = false
    rw [c2p152_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_152) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_152).overflow = false
    rw [c2p152_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_152) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_152).overflow = false
    rw [c2p152_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 153. -/
def start_2_153 : Level := canon clock2 153

checkpoints c2p153 := sched2 from start_2_153

theorem period_2_153 : Period clock2 153 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_153 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p153_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_153) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_153).overflow = false
    rw [c2p153_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_153) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_153).overflow = false
    rw [c2p153_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_153) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_153).overflow = false
    rw [c2p153_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_153) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_153).overflow = false
    rw [c2p153_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_153) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_153).overflow = false
    rw [c2p153_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_153) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_153).overflow = false
    rw [c2p153_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_153) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_153).overflow = false
    rw [c2p153_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_153) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_153).overflow = false
    rw [c2p153_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_153) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_153).overflow = false
    rw [c2p153_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_153) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_153).overflow = false
    rw [c2p153_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_153) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_153).overflow = false
    rw [c2p153_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_153) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_153).overflow = false
    rw [c2p153_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_153) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_153).overflow = false
    rw [c2p153_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_153) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_153).overflow = false
    rw [c2p153_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_153) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_153).overflow = false
    rw [c2p153_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_153) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_153).overflow = false
    rw [c2p153_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_153) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_153).overflow = false
    rw [c2p153_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_153) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_153).overflow = false
    rw [c2p153_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_153) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_153).overflow = false
    rw [c2p153_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 154. -/
def start_2_154 : Level := canon clock2 154

checkpoints c2p154 := sched2 from start_2_154

theorem period_2_154 : Period clock2 154 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_154 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p154_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_154) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_154).overflow = false
    rw [c2p154_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_154) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_154).overflow = false
    rw [c2p154_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_154) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_154).overflow = false
    rw [c2p154_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_154) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_154).overflow = false
    rw [c2p154_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_154) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_154).overflow = false
    rw [c2p154_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_154) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_154).overflow = false
    rw [c2p154_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_154) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_154).overflow = false
    rw [c2p154_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_154) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_154).overflow = false
    rw [c2p154_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_154) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_154).overflow = false
    rw [c2p154_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_154) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_154).overflow = false
    rw [c2p154_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_154) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_154).overflow = false
    rw [c2p154_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_154) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_154).overflow = false
    rw [c2p154_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_154) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_154).overflow = false
    rw [c2p154_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_154) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_154).overflow = false
    rw [c2p154_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_154) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_154).overflow = false
    rw [c2p154_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_154) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_154).overflow = false
    rw [c2p154_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_154) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_154).overflow = false
    rw [c2p154_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_154) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_154).overflow = false
    rw [c2p154_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_154) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_154).overflow = false
    rw [c2p154_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 155. -/
def start_2_155 : Level := canon clock2 155

checkpoints c2p155 := sched2 from start_2_155

theorem period_2_155 : Period clock2 155 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_155 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p155_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_155) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_155).overflow = false
    rw [c2p155_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_155) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_155).overflow = false
    rw [c2p155_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_155) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_155).overflow = false
    rw [c2p155_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_155) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_155).overflow = false
    rw [c2p155_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_155) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_155).overflow = false
    rw [c2p155_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_155) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_155).overflow = false
    rw [c2p155_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_155) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_155).overflow = false
    rw [c2p155_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_155) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_155).overflow = false
    rw [c2p155_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_155) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_155).overflow = false
    rw [c2p155_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_155) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_155).overflow = false
    rw [c2p155_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_155) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_155).overflow = false
    rw [c2p155_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_155) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_155).overflow = false
    rw [c2p155_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_155) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_155).overflow = false
    rw [c2p155_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_155) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_155).overflow = false
    rw [c2p155_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_155) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_155).overflow = false
    rw [c2p155_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_155) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_155).overflow = false
    rw [c2p155_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_155) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_155).overflow = false
    rw [c2p155_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_155) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_155).overflow = false
    rw [c2p155_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_155) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_155).overflow = false
    rw [c2p155_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 156. -/
def start_2_156 : Level := canon clock2 156

checkpoints c2p156 := sched2 from start_2_156

theorem period_2_156 : Period clock2 156 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_156 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p156_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_156) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_156).overflow = false
    rw [c2p156_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_156) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_156).overflow = false
    rw [c2p156_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_156) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_156).overflow = false
    rw [c2p156_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_156) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_156).overflow = false
    rw [c2p156_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_156) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_156).overflow = false
    rw [c2p156_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_156) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_156).overflow = false
    rw [c2p156_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_156) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_156).overflow = false
    rw [c2p156_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_156) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_156).overflow = false
    rw [c2p156_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_156) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_156).overflow = false
    rw [c2p156_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_156) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_156).overflow = false
    rw [c2p156_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_156) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_156).overflow = false
    rw [c2p156_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_156) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_156).overflow = false
    rw [c2p156_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_156) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_156).overflow = false
    rw [c2p156_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_156) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_156).overflow = false
    rw [c2p156_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_156) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_156).overflow = false
    rw [c2p156_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_156) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_156).overflow = false
    rw [c2p156_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_156) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_156).overflow = false
    rw [c2p156_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_156) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_156).overflow = false
    rw [c2p156_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_156) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_156).overflow = false
    rw [c2p156_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 157. -/
def start_2_157 : Level := canon clock2 157

checkpoints c2p157 := sched2 from start_2_157

theorem period_2_157 : Period clock2 157 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_157 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p157_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_157) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_157).overflow = false
    rw [c2p157_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_157) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_157).overflow = false
    rw [c2p157_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_157) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_157).overflow = false
    rw [c2p157_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_157) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_157).overflow = false
    rw [c2p157_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_157) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_157).overflow = false
    rw [c2p157_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_157) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_157).overflow = false
    rw [c2p157_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_157) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_157).overflow = false
    rw [c2p157_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_157) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_157).overflow = false
    rw [c2p157_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_157) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_157).overflow = false
    rw [c2p157_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_157) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_157).overflow = false
    rw [c2p157_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_157) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_157).overflow = false
    rw [c2p157_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_157) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_157).overflow = false
    rw [c2p157_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_157) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_157).overflow = false
    rw [c2p157_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_157) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_157).overflow = false
    rw [c2p157_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_157) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_157).overflow = false
    rw [c2p157_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_157) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_157).overflow = false
    rw [c2p157_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_157) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_157).overflow = false
    rw [c2p157_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_157) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_157).overflow = false
    rw [c2p157_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_157) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_157).overflow = false
    rw [c2p157_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 158. -/
def start_2_158 : Level := canon clock2 158

checkpoints c2p158 := sched2 from start_2_158

theorem period_2_158 : Period clock2 158 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_158 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p158_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_158) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_158).overflow = false
    rw [c2p158_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_158) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_158).overflow = false
    rw [c2p158_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_158) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_158).overflow = false
    rw [c2p158_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_158) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_158).overflow = false
    rw [c2p158_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_158) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_158).overflow = false
    rw [c2p158_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_158) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_158).overflow = false
    rw [c2p158_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_158) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_158).overflow = false
    rw [c2p158_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_158) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_158).overflow = false
    rw [c2p158_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_158) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_158).overflow = false
    rw [c2p158_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_158) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_158).overflow = false
    rw [c2p158_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_158) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_158).overflow = false
    rw [c2p158_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_158) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_158).overflow = false
    rw [c2p158_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_158) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_158).overflow = false
    rw [c2p158_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_158) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_158).overflow = false
    rw [c2p158_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_158) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_158).overflow = false
    rw [c2p158_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_158) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_158).overflow = false
    rw [c2p158_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_158) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_158).overflow = false
    rw [c2p158_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_158) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_158).overflow = false
    rw [c2p158_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_158) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_158).overflow = false
    rw [c2p158_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 159. -/
def start_2_159 : Level := canon clock2 159

checkpoints c2p159 := sched2 from start_2_159

theorem period_2_159 : Period clock2 159 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_159 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p159_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_159) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_159).overflow = false
    rw [c2p159_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_159) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_159).overflow = false
    rw [c2p159_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_159) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_159).overflow = false
    rw [c2p159_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_159) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_159).overflow = false
    rw [c2p159_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_159) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_159).overflow = false
    rw [c2p159_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_159) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_159).overflow = false
    rw [c2p159_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_159) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_159).overflow = false
    rw [c2p159_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_159) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_159).overflow = false
    rw [c2p159_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_159) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_159).overflow = false
    rw [c2p159_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_159) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_159).overflow = false
    rw [c2p159_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_159) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_159).overflow = false
    rw [c2p159_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_159) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_159).overflow = false
    rw [c2p159_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_159) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_159).overflow = false
    rw [c2p159_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_159) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_159).overflow = false
    rw [c2p159_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_159) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_159).overflow = false
    rw [c2p159_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_159) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_159).overflow = false
    rw [c2p159_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_159) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_159).overflow = false
    rw [c2p159_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_159) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_159).overflow = false
    rw [c2p159_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_159) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_159).overflow = false
    rw [c2p159_run_19]
    circuit_decide

theorem periods_2_140 (j : ℕ) (h1 : 140 ≤ j) (h2 : j < 160) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_140, period_2_141, period_2_142, period_2_143, period_2_144, period_2_145,
    period_2_146, period_2_147, period_2_148, period_2_149, period_2_150, period_2_151,
    period_2_152, period_2_153, period_2_154, period_2_155, period_2_156, period_2_157,
    period_2_158, period_2_159]

assert_standard_axioms periods_2_140

end Redstone.Exhaustive.HopperClock
