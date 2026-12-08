import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `150 ≤ j < 180` (`periods_1_150`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 150. -/
def start_1_150 : Level := canon clock1 150

checkpoints c1p150 := sched1 from start_1_150

theorem period_1_150 : Period clock1 150 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_150 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p150_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_150) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_150).overflow = false
    rw [c1p150_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_150) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_150).overflow = false
    rw [c1p150_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_150) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_150).overflow = false
    rw [c1p150_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_150) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_150).overflow = false
    rw [c1p150_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_150) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_150).overflow = false
    rw [c1p150_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_150) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_150).overflow = false
    rw [c1p150_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_150) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_150).overflow = false
    rw [c1p150_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_150) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_150).overflow = false
    rw [c1p150_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_150) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_150).overflow = false
    rw [c1p150_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_150) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_150).overflow = false
    rw [c1p150_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_150) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_150).overflow = false
    rw [c1p150_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_150) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_150).overflow = false
    rw [c1p150_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_150) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_150).overflow = false
    rw [c1p150_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 151. -/
def start_1_151 : Level := canon clock1 151

checkpoints c1p151 := sched1 from start_1_151

theorem period_1_151 : Period clock1 151 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_151 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p151_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_151) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_151).overflow = false
    rw [c1p151_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_151) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_151).overflow = false
    rw [c1p151_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_151) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_151).overflow = false
    rw [c1p151_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_151) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_151).overflow = false
    rw [c1p151_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_151) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_151).overflow = false
    rw [c1p151_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_151) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_151).overflow = false
    rw [c1p151_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_151) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_151).overflow = false
    rw [c1p151_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_151) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_151).overflow = false
    rw [c1p151_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_151) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_151).overflow = false
    rw [c1p151_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_151) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_151).overflow = false
    rw [c1p151_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_151) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_151).overflow = false
    rw [c1p151_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_151) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_151).overflow = false
    rw [c1p151_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_151) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_151).overflow = false
    rw [c1p151_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 152. -/
def start_1_152 : Level := canon clock1 152

checkpoints c1p152 := sched1 from start_1_152

theorem period_1_152 : Period clock1 152 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_152 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p152_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_152) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_152).overflow = false
    rw [c1p152_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_152) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_152).overflow = false
    rw [c1p152_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_152) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_152).overflow = false
    rw [c1p152_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_152) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_152).overflow = false
    rw [c1p152_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_152) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_152).overflow = false
    rw [c1p152_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_152) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_152).overflow = false
    rw [c1p152_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_152) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_152).overflow = false
    rw [c1p152_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_152) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_152).overflow = false
    rw [c1p152_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_152) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_152).overflow = false
    rw [c1p152_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_152) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_152).overflow = false
    rw [c1p152_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_152) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_152).overflow = false
    rw [c1p152_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_152) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_152).overflow = false
    rw [c1p152_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_152) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_152).overflow = false
    rw [c1p152_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 153. -/
def start_1_153 : Level := canon clock1 153

checkpoints c1p153 := sched1 from start_1_153

theorem period_1_153 : Period clock1 153 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_153 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p153_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_153) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_153).overflow = false
    rw [c1p153_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_153) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_153).overflow = false
    rw [c1p153_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_153) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_153).overflow = false
    rw [c1p153_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_153) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_153).overflow = false
    rw [c1p153_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_153) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_153).overflow = false
    rw [c1p153_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_153) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_153).overflow = false
    rw [c1p153_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_153) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_153).overflow = false
    rw [c1p153_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_153) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_153).overflow = false
    rw [c1p153_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_153) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_153).overflow = false
    rw [c1p153_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_153) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_153).overflow = false
    rw [c1p153_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_153) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_153).overflow = false
    rw [c1p153_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_153) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_153).overflow = false
    rw [c1p153_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_153) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_153).overflow = false
    rw [c1p153_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 154. -/
def start_1_154 : Level := canon clock1 154

checkpoints c1p154 := sched1 from start_1_154

theorem period_1_154 : Period clock1 154 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_154 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p154_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_154) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_154).overflow = false
    rw [c1p154_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_154) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_154).overflow = false
    rw [c1p154_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_154) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_154).overflow = false
    rw [c1p154_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_154) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_154).overflow = false
    rw [c1p154_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_154) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_154).overflow = false
    rw [c1p154_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_154) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_154).overflow = false
    rw [c1p154_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_154) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_154).overflow = false
    rw [c1p154_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_154) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_154).overflow = false
    rw [c1p154_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_154) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_154).overflow = false
    rw [c1p154_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_154) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_154).overflow = false
    rw [c1p154_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_154) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_154).overflow = false
    rw [c1p154_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_154) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_154).overflow = false
    rw [c1p154_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_154) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_154).overflow = false
    rw [c1p154_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 155. -/
def start_1_155 : Level := canon clock1 155

checkpoints c1p155 := sched1 from start_1_155

theorem period_1_155 : Period clock1 155 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_155 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p155_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_155) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_155).overflow = false
    rw [c1p155_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_155) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_155).overflow = false
    rw [c1p155_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_155) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_155).overflow = false
    rw [c1p155_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_155) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_155).overflow = false
    rw [c1p155_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_155) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_155).overflow = false
    rw [c1p155_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_155) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_155).overflow = false
    rw [c1p155_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_155) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_155).overflow = false
    rw [c1p155_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_155) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_155).overflow = false
    rw [c1p155_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_155) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_155).overflow = false
    rw [c1p155_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_155) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_155).overflow = false
    rw [c1p155_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_155) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_155).overflow = false
    rw [c1p155_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_155) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_155).overflow = false
    rw [c1p155_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_155) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_155).overflow = false
    rw [c1p155_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 156. -/
def start_1_156 : Level := canon clock1 156

checkpoints c1p156 := sched1 from start_1_156

theorem period_1_156 : Period clock1 156 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_156 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p156_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_156) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_156).overflow = false
    rw [c1p156_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_156) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_156).overflow = false
    rw [c1p156_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_156) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_156).overflow = false
    rw [c1p156_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_156) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_156).overflow = false
    rw [c1p156_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_156) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_156).overflow = false
    rw [c1p156_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_156) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_156).overflow = false
    rw [c1p156_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_156) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_156).overflow = false
    rw [c1p156_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_156) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_156).overflow = false
    rw [c1p156_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_156) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_156).overflow = false
    rw [c1p156_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_156) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_156).overflow = false
    rw [c1p156_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_156) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_156).overflow = false
    rw [c1p156_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_156) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_156).overflow = false
    rw [c1p156_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_156) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_156).overflow = false
    rw [c1p156_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 157. -/
def start_1_157 : Level := canon clock1 157

checkpoints c1p157 := sched1 from start_1_157

theorem period_1_157 : Period clock1 157 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_157 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p157_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_157) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_157).overflow = false
    rw [c1p157_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_157) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_157).overflow = false
    rw [c1p157_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_157) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_157).overflow = false
    rw [c1p157_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_157) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_157).overflow = false
    rw [c1p157_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_157) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_157).overflow = false
    rw [c1p157_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_157) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_157).overflow = false
    rw [c1p157_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_157) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_157).overflow = false
    rw [c1p157_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_157) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_157).overflow = false
    rw [c1p157_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_157) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_157).overflow = false
    rw [c1p157_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_157) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_157).overflow = false
    rw [c1p157_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_157) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_157).overflow = false
    rw [c1p157_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_157) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_157).overflow = false
    rw [c1p157_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_157) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_157).overflow = false
    rw [c1p157_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 158. -/
def start_1_158 : Level := canon clock1 158

checkpoints c1p158 := sched1 from start_1_158

theorem period_1_158 : Period clock1 158 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_158 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p158_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_158) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_158).overflow = false
    rw [c1p158_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_158) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_158).overflow = false
    rw [c1p158_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_158) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_158).overflow = false
    rw [c1p158_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_158) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_158).overflow = false
    rw [c1p158_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_158) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_158).overflow = false
    rw [c1p158_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_158) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_158).overflow = false
    rw [c1p158_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_158) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_158).overflow = false
    rw [c1p158_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_158) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_158).overflow = false
    rw [c1p158_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_158) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_158).overflow = false
    rw [c1p158_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_158) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_158).overflow = false
    rw [c1p158_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_158) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_158).overflow = false
    rw [c1p158_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_158) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_158).overflow = false
    rw [c1p158_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_158) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_158).overflow = false
    rw [c1p158_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 159. -/
def start_1_159 : Level := canon clock1 159

checkpoints c1p159 := sched1 from start_1_159

theorem period_1_159 : Period clock1 159 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_159 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p159_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_159) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_159).overflow = false
    rw [c1p159_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_159) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_159).overflow = false
    rw [c1p159_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_159) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_159).overflow = false
    rw [c1p159_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_159) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_159).overflow = false
    rw [c1p159_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_159) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_159).overflow = false
    rw [c1p159_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_159) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_159).overflow = false
    rw [c1p159_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_159) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_159).overflow = false
    rw [c1p159_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_159) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_159).overflow = false
    rw [c1p159_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_159) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_159).overflow = false
    rw [c1p159_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_159) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_159).overflow = false
    rw [c1p159_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_159) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_159).overflow = false
    rw [c1p159_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_159) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_159).overflow = false
    rw [c1p159_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_159) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_159).overflow = false
    rw [c1p159_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 160. -/
def start_1_160 : Level := canon clock1 160

checkpoints c1p160 := sched1 from start_1_160

theorem period_1_160 : Period clock1 160 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_160 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p160_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_160) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_160).overflow = false
    rw [c1p160_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_160) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_160).overflow = false
    rw [c1p160_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_160) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_160).overflow = false
    rw [c1p160_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_160) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_160).overflow = false
    rw [c1p160_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_160) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_160).overflow = false
    rw [c1p160_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_160) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_160).overflow = false
    rw [c1p160_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_160) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_160).overflow = false
    rw [c1p160_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_160) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_160).overflow = false
    rw [c1p160_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_160) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_160).overflow = false
    rw [c1p160_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_160) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_160).overflow = false
    rw [c1p160_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_160) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_160).overflow = false
    rw [c1p160_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_160) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_160).overflow = false
    rw [c1p160_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_160) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_160).overflow = false
    rw [c1p160_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 161. -/
def start_1_161 : Level := canon clock1 161

checkpoints c1p161 := sched1 from start_1_161

theorem period_1_161 : Period clock1 161 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_161 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p161_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_161) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_161).overflow = false
    rw [c1p161_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_161) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_161).overflow = false
    rw [c1p161_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_161) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_161).overflow = false
    rw [c1p161_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_161) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_161).overflow = false
    rw [c1p161_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_161) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_161).overflow = false
    rw [c1p161_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_161) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_161).overflow = false
    rw [c1p161_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_161) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_161).overflow = false
    rw [c1p161_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_161) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_161).overflow = false
    rw [c1p161_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_161) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_161).overflow = false
    rw [c1p161_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_161) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_161).overflow = false
    rw [c1p161_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_161) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_161).overflow = false
    rw [c1p161_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_161) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_161).overflow = false
    rw [c1p161_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_161) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_161).overflow = false
    rw [c1p161_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 162. -/
def start_1_162 : Level := canon clock1 162

checkpoints c1p162 := sched1 from start_1_162

theorem period_1_162 : Period clock1 162 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_162 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p162_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_162) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_162).overflow = false
    rw [c1p162_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_162) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_162).overflow = false
    rw [c1p162_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_162) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_162).overflow = false
    rw [c1p162_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_162) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_162).overflow = false
    rw [c1p162_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_162) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_162).overflow = false
    rw [c1p162_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_162) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_162).overflow = false
    rw [c1p162_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_162) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_162).overflow = false
    rw [c1p162_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_162) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_162).overflow = false
    rw [c1p162_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_162) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_162).overflow = false
    rw [c1p162_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_162) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_162).overflow = false
    rw [c1p162_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_162) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_162).overflow = false
    rw [c1p162_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_162) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_162).overflow = false
    rw [c1p162_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_162) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_162).overflow = false
    rw [c1p162_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 163. -/
def start_1_163 : Level := canon clock1 163

checkpoints c1p163 := sched1 from start_1_163

theorem period_1_163 : Period clock1 163 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_163 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p163_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_163) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_163).overflow = false
    rw [c1p163_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_163) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_163).overflow = false
    rw [c1p163_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_163) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_163).overflow = false
    rw [c1p163_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_163) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_163).overflow = false
    rw [c1p163_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_163) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_163).overflow = false
    rw [c1p163_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_163) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_163).overflow = false
    rw [c1p163_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_163) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_163).overflow = false
    rw [c1p163_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_163) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_163).overflow = false
    rw [c1p163_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_163) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_163).overflow = false
    rw [c1p163_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_163) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_163).overflow = false
    rw [c1p163_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_163) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_163).overflow = false
    rw [c1p163_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_163) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_163).overflow = false
    rw [c1p163_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_163) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_163).overflow = false
    rw [c1p163_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 164. -/
def start_1_164 : Level := canon clock1 164

checkpoints c1p164 := sched1 from start_1_164

theorem period_1_164 : Period clock1 164 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_164 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p164_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_164) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_164).overflow = false
    rw [c1p164_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_164) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_164).overflow = false
    rw [c1p164_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_164) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_164).overflow = false
    rw [c1p164_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_164) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_164).overflow = false
    rw [c1p164_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_164) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_164).overflow = false
    rw [c1p164_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_164) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_164).overflow = false
    rw [c1p164_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_164) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_164).overflow = false
    rw [c1p164_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_164) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_164).overflow = false
    rw [c1p164_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_164) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_164).overflow = false
    rw [c1p164_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_164) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_164).overflow = false
    rw [c1p164_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_164) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_164).overflow = false
    rw [c1p164_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_164) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_164).overflow = false
    rw [c1p164_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_164) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_164).overflow = false
    rw [c1p164_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 165. -/
def start_1_165 : Level := canon clock1 165

checkpoints c1p165 := sched1 from start_1_165

theorem period_1_165 : Period clock1 165 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_165 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p165_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_165) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_165).overflow = false
    rw [c1p165_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_165) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_165).overflow = false
    rw [c1p165_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_165) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_165).overflow = false
    rw [c1p165_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_165) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_165).overflow = false
    rw [c1p165_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_165) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_165).overflow = false
    rw [c1p165_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_165) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_165).overflow = false
    rw [c1p165_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_165) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_165).overflow = false
    rw [c1p165_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_165) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_165).overflow = false
    rw [c1p165_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_165) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_165).overflow = false
    rw [c1p165_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_165) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_165).overflow = false
    rw [c1p165_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_165) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_165).overflow = false
    rw [c1p165_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_165) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_165).overflow = false
    rw [c1p165_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_165) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_165).overflow = false
    rw [c1p165_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 166. -/
def start_1_166 : Level := canon clock1 166

checkpoints c1p166 := sched1 from start_1_166

theorem period_1_166 : Period clock1 166 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_166 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p166_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_166) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_166).overflow = false
    rw [c1p166_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_166) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_166).overflow = false
    rw [c1p166_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_166) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_166).overflow = false
    rw [c1p166_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_166) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_166).overflow = false
    rw [c1p166_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_166) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_166).overflow = false
    rw [c1p166_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_166) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_166).overflow = false
    rw [c1p166_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_166) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_166).overflow = false
    rw [c1p166_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_166) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_166).overflow = false
    rw [c1p166_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_166) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_166).overflow = false
    rw [c1p166_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_166) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_166).overflow = false
    rw [c1p166_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_166) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_166).overflow = false
    rw [c1p166_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_166) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_166).overflow = false
    rw [c1p166_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_166) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_166).overflow = false
    rw [c1p166_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 167. -/
def start_1_167 : Level := canon clock1 167

checkpoints c1p167 := sched1 from start_1_167

theorem period_1_167 : Period clock1 167 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_167 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p167_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_167) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_167).overflow = false
    rw [c1p167_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_167) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_167).overflow = false
    rw [c1p167_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_167) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_167).overflow = false
    rw [c1p167_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_167) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_167).overflow = false
    rw [c1p167_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_167) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_167).overflow = false
    rw [c1p167_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_167) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_167).overflow = false
    rw [c1p167_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_167) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_167).overflow = false
    rw [c1p167_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_167) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_167).overflow = false
    rw [c1p167_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_167) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_167).overflow = false
    rw [c1p167_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_167) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_167).overflow = false
    rw [c1p167_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_167) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_167).overflow = false
    rw [c1p167_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_167) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_167).overflow = false
    rw [c1p167_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_167) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_167).overflow = false
    rw [c1p167_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 168. -/
def start_1_168 : Level := canon clock1 168

checkpoints c1p168 := sched1 from start_1_168

theorem period_1_168 : Period clock1 168 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_168 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p168_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_168) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_168).overflow = false
    rw [c1p168_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_168) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_168).overflow = false
    rw [c1p168_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_168) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_168).overflow = false
    rw [c1p168_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_168) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_168).overflow = false
    rw [c1p168_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_168) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_168).overflow = false
    rw [c1p168_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_168) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_168).overflow = false
    rw [c1p168_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_168) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_168).overflow = false
    rw [c1p168_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_168) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_168).overflow = false
    rw [c1p168_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_168) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_168).overflow = false
    rw [c1p168_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_168) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_168).overflow = false
    rw [c1p168_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_168) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_168).overflow = false
    rw [c1p168_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_168) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_168).overflow = false
    rw [c1p168_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_168) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_168).overflow = false
    rw [c1p168_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 169. -/
def start_1_169 : Level := canon clock1 169

checkpoints c1p169 := sched1 from start_1_169

theorem period_1_169 : Period clock1 169 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_169 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p169_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_169) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_169).overflow = false
    rw [c1p169_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_169) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_169).overflow = false
    rw [c1p169_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_169) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_169).overflow = false
    rw [c1p169_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_169) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_169).overflow = false
    rw [c1p169_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_169) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_169).overflow = false
    rw [c1p169_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_169) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_169).overflow = false
    rw [c1p169_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_169) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_169).overflow = false
    rw [c1p169_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_169) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_169).overflow = false
    rw [c1p169_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_169) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_169).overflow = false
    rw [c1p169_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_169) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_169).overflow = false
    rw [c1p169_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_169) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_169).overflow = false
    rw [c1p169_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_169) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_169).overflow = false
    rw [c1p169_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_169) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_169).overflow = false
    rw [c1p169_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 170. -/
def start_1_170 : Level := canon clock1 170

checkpoints c1p170 := sched1 from start_1_170

theorem period_1_170 : Period clock1 170 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_170 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p170_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_170) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_170).overflow = false
    rw [c1p170_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_170) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_170).overflow = false
    rw [c1p170_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_170) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_170).overflow = false
    rw [c1p170_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_170) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_170).overflow = false
    rw [c1p170_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_170) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_170).overflow = false
    rw [c1p170_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_170) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_170).overflow = false
    rw [c1p170_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_170) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_170).overflow = false
    rw [c1p170_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_170) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_170).overflow = false
    rw [c1p170_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_170) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_170).overflow = false
    rw [c1p170_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_170) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_170).overflow = false
    rw [c1p170_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_170) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_170).overflow = false
    rw [c1p170_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_170) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_170).overflow = false
    rw [c1p170_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_170) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_170).overflow = false
    rw [c1p170_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 171. -/
def start_1_171 : Level := canon clock1 171

checkpoints c1p171 := sched1 from start_1_171

theorem period_1_171 : Period clock1 171 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_171 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p171_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_171) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_171).overflow = false
    rw [c1p171_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_171) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_171).overflow = false
    rw [c1p171_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_171) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_171).overflow = false
    rw [c1p171_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_171) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_171).overflow = false
    rw [c1p171_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_171) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_171).overflow = false
    rw [c1p171_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_171) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_171).overflow = false
    rw [c1p171_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_171) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_171).overflow = false
    rw [c1p171_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_171) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_171).overflow = false
    rw [c1p171_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_171) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_171).overflow = false
    rw [c1p171_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_171) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_171).overflow = false
    rw [c1p171_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_171) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_171).overflow = false
    rw [c1p171_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_171) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_171).overflow = false
    rw [c1p171_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_171) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_171).overflow = false
    rw [c1p171_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 172. -/
def start_1_172 : Level := canon clock1 172

checkpoints c1p172 := sched1 from start_1_172

theorem period_1_172 : Period clock1 172 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_172 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p172_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_172) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_172).overflow = false
    rw [c1p172_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_172) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_172).overflow = false
    rw [c1p172_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_172) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_172).overflow = false
    rw [c1p172_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_172) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_172).overflow = false
    rw [c1p172_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_172) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_172).overflow = false
    rw [c1p172_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_172) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_172).overflow = false
    rw [c1p172_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_172) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_172).overflow = false
    rw [c1p172_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_172) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_172).overflow = false
    rw [c1p172_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_172) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_172).overflow = false
    rw [c1p172_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_172) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_172).overflow = false
    rw [c1p172_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_172) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_172).overflow = false
    rw [c1p172_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_172) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_172).overflow = false
    rw [c1p172_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_172) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_172).overflow = false
    rw [c1p172_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 173. -/
def start_1_173 : Level := canon clock1 173

checkpoints c1p173 := sched1 from start_1_173

theorem period_1_173 : Period clock1 173 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_173 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p173_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_173) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_173).overflow = false
    rw [c1p173_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_173) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_173).overflow = false
    rw [c1p173_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_173) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_173).overflow = false
    rw [c1p173_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_173) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_173).overflow = false
    rw [c1p173_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_173) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_173).overflow = false
    rw [c1p173_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_173) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_173).overflow = false
    rw [c1p173_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_173) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_173).overflow = false
    rw [c1p173_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_173) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_173).overflow = false
    rw [c1p173_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_173) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_173).overflow = false
    rw [c1p173_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_173) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_173).overflow = false
    rw [c1p173_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_173) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_173).overflow = false
    rw [c1p173_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_173) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_173).overflow = false
    rw [c1p173_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_173) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_173).overflow = false
    rw [c1p173_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 174. -/
def start_1_174 : Level := canon clock1 174

checkpoints c1p174 := sched1 from start_1_174

theorem period_1_174 : Period clock1 174 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_174 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p174_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_174) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_174).overflow = false
    rw [c1p174_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_174) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_174).overflow = false
    rw [c1p174_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_174) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_174).overflow = false
    rw [c1p174_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_174) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_174).overflow = false
    rw [c1p174_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_174) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_174).overflow = false
    rw [c1p174_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_174) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_174).overflow = false
    rw [c1p174_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_174) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_174).overflow = false
    rw [c1p174_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_174) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_174).overflow = false
    rw [c1p174_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_174) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_174).overflow = false
    rw [c1p174_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_174) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_174).overflow = false
    rw [c1p174_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_174) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_174).overflow = false
    rw [c1p174_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_174) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_174).overflow = false
    rw [c1p174_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_174) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_174).overflow = false
    rw [c1p174_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 175. -/
def start_1_175 : Level := canon clock1 175

checkpoints c1p175 := sched1 from start_1_175

theorem period_1_175 : Period clock1 175 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_175 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p175_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_175) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_175).overflow = false
    rw [c1p175_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_175) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_175).overflow = false
    rw [c1p175_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_175) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_175).overflow = false
    rw [c1p175_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_175) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_175).overflow = false
    rw [c1p175_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_175) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_175).overflow = false
    rw [c1p175_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_175) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_175).overflow = false
    rw [c1p175_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_175) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_175).overflow = false
    rw [c1p175_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_175) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_175).overflow = false
    rw [c1p175_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_175) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_175).overflow = false
    rw [c1p175_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_175) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_175).overflow = false
    rw [c1p175_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_175) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_175).overflow = false
    rw [c1p175_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_175) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_175).overflow = false
    rw [c1p175_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_175) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_175).overflow = false
    rw [c1p175_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 176. -/
def start_1_176 : Level := canon clock1 176

checkpoints c1p176 := sched1 from start_1_176

theorem period_1_176 : Period clock1 176 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_176 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p176_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_176) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_176).overflow = false
    rw [c1p176_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_176) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_176).overflow = false
    rw [c1p176_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_176) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_176).overflow = false
    rw [c1p176_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_176) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_176).overflow = false
    rw [c1p176_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_176) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_176).overflow = false
    rw [c1p176_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_176) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_176).overflow = false
    rw [c1p176_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_176) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_176).overflow = false
    rw [c1p176_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_176) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_176).overflow = false
    rw [c1p176_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_176) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_176).overflow = false
    rw [c1p176_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_176) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_176).overflow = false
    rw [c1p176_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_176) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_176).overflow = false
    rw [c1p176_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_176) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_176).overflow = false
    rw [c1p176_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_176) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_176).overflow = false
    rw [c1p176_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 177. -/
def start_1_177 : Level := canon clock1 177

checkpoints c1p177 := sched1 from start_1_177

theorem period_1_177 : Period clock1 177 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_177 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p177_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_177) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_177).overflow = false
    rw [c1p177_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_177) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_177).overflow = false
    rw [c1p177_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_177) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_177).overflow = false
    rw [c1p177_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_177) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_177).overflow = false
    rw [c1p177_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_177) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_177).overflow = false
    rw [c1p177_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_177) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_177).overflow = false
    rw [c1p177_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_177) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_177).overflow = false
    rw [c1p177_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_177) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_177).overflow = false
    rw [c1p177_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_177) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_177).overflow = false
    rw [c1p177_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_177) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_177).overflow = false
    rw [c1p177_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_177) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_177).overflow = false
    rw [c1p177_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_177) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_177).overflow = false
    rw [c1p177_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_177) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_177).overflow = false
    rw [c1p177_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 178. -/
def start_1_178 : Level := canon clock1 178

checkpoints c1p178 := sched1 from start_1_178

theorem period_1_178 : Period clock1 178 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_178 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p178_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_178) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_178).overflow = false
    rw [c1p178_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_178) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_178).overflow = false
    rw [c1p178_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_178) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_178).overflow = false
    rw [c1p178_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_178) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_178).overflow = false
    rw [c1p178_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_178) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_178).overflow = false
    rw [c1p178_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_178) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_178).overflow = false
    rw [c1p178_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_178) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_178).overflow = false
    rw [c1p178_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_178) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_178).overflow = false
    rw [c1p178_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_178) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_178).overflow = false
    rw [c1p178_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_178) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_178).overflow = false
    rw [c1p178_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_178) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_178).overflow = false
    rw [c1p178_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_178) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_178).overflow = false
    rw [c1p178_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_178) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_178).overflow = false
    rw [c1p178_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 179. -/
def start_1_179 : Level := canon clock1 179

checkpoints c1p179 := sched1 from start_1_179

theorem period_1_179 : Period clock1 179 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_179 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p179_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_179) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_179).overflow = false
    rw [c1p179_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_179) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_179).overflow = false
    rw [c1p179_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_179) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_179).overflow = false
    rw [c1p179_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_179) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_179).overflow = false
    rw [c1p179_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_179) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_179).overflow = false
    rw [c1p179_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_179) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_179).overflow = false
    rw [c1p179_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_179) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_179).overflow = false
    rw [c1p179_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_179) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_179).overflow = false
    rw [c1p179_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_179) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_179).overflow = false
    rw [c1p179_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_179) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_179).overflow = false
    rw [c1p179_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_179) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_179).overflow = false
    rw [c1p179_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_179) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_179).overflow = false
    rw [c1p179_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_179) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_179).overflow = false
    rw [c1p179_run_13]
    circuit_decide

theorem periods_1_150 (j : ℕ) (h1 : 150 ≤ j) (h2 : j < 180) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_150, period_1_151, period_1_152, period_1_153, period_1_154, period_1_155,
    period_1_156, period_1_157, period_1_158, period_1_159, period_1_160, period_1_161,
    period_1_162, period_1_163, period_1_164, period_1_165, period_1_166, period_1_167,
    period_1_168, period_1_169, period_1_170, period_1_171, period_1_172, period_1_173,
    period_1_174, period_1_175, period_1_176, period_1_177, period_1_178, period_1_179]

assert_standard_axioms periods_1_150

end Redstone.Exhaustive.HopperClock
