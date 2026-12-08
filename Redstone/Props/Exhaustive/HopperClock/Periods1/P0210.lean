import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `210 ≤ j < 240` (`periods_1_210`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 210. -/
def start_1_210 : Level := canon clock1 210

checkpoints c1p210 := sched1 from start_1_210

theorem period_1_210 : Period clock1 210 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_210 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p210_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_210) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_210).overflow = false
    rw [c1p210_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_210) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_210).overflow = false
    rw [c1p210_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_210) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_210).overflow = false
    rw [c1p210_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_210) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_210).overflow = false
    rw [c1p210_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_210) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_210).overflow = false
    rw [c1p210_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_210) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_210).overflow = false
    rw [c1p210_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_210) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_210).overflow = false
    rw [c1p210_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_210) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_210).overflow = false
    rw [c1p210_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_210) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_210).overflow = false
    rw [c1p210_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_210) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_210).overflow = false
    rw [c1p210_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_210) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_210).overflow = false
    rw [c1p210_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_210) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_210).overflow = false
    rw [c1p210_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_210) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_210).overflow = false
    rw [c1p210_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 211. -/
def start_1_211 : Level := canon clock1 211

checkpoints c1p211 := sched1 from start_1_211

theorem period_1_211 : Period clock1 211 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_211 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p211_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_211) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_211).overflow = false
    rw [c1p211_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_211) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_211).overflow = false
    rw [c1p211_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_211) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_211).overflow = false
    rw [c1p211_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_211) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_211).overflow = false
    rw [c1p211_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_211) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_211).overflow = false
    rw [c1p211_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_211) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_211).overflow = false
    rw [c1p211_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_211) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_211).overflow = false
    rw [c1p211_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_211) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_211).overflow = false
    rw [c1p211_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_211) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_211).overflow = false
    rw [c1p211_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_211) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_211).overflow = false
    rw [c1p211_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_211) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_211).overflow = false
    rw [c1p211_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_211) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_211).overflow = false
    rw [c1p211_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_211) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_211).overflow = false
    rw [c1p211_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 212. -/
def start_1_212 : Level := canon clock1 212

checkpoints c1p212 := sched1 from start_1_212

theorem period_1_212 : Period clock1 212 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_212 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p212_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_212) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_212).overflow = false
    rw [c1p212_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_212) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_212).overflow = false
    rw [c1p212_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_212) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_212).overflow = false
    rw [c1p212_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_212) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_212).overflow = false
    rw [c1p212_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_212) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_212).overflow = false
    rw [c1p212_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_212) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_212).overflow = false
    rw [c1p212_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_212) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_212).overflow = false
    rw [c1p212_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_212) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_212).overflow = false
    rw [c1p212_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_212) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_212).overflow = false
    rw [c1p212_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_212) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_212).overflow = false
    rw [c1p212_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_212) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_212).overflow = false
    rw [c1p212_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_212) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_212).overflow = false
    rw [c1p212_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_212) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_212).overflow = false
    rw [c1p212_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 213. -/
def start_1_213 : Level := canon clock1 213

checkpoints c1p213 := sched1 from start_1_213

theorem period_1_213 : Period clock1 213 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_213 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p213_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_213) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_213).overflow = false
    rw [c1p213_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_213) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_213).overflow = false
    rw [c1p213_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_213) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_213).overflow = false
    rw [c1p213_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_213) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_213).overflow = false
    rw [c1p213_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_213) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_213).overflow = false
    rw [c1p213_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_213) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_213).overflow = false
    rw [c1p213_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_213) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_213).overflow = false
    rw [c1p213_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_213) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_213).overflow = false
    rw [c1p213_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_213) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_213).overflow = false
    rw [c1p213_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_213) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_213).overflow = false
    rw [c1p213_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_213) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_213).overflow = false
    rw [c1p213_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_213) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_213).overflow = false
    rw [c1p213_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_213) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_213).overflow = false
    rw [c1p213_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 214. -/
def start_1_214 : Level := canon clock1 214

checkpoints c1p214 := sched1 from start_1_214

theorem period_1_214 : Period clock1 214 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_214 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p214_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_214) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_214).overflow = false
    rw [c1p214_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_214) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_214).overflow = false
    rw [c1p214_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_214) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_214).overflow = false
    rw [c1p214_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_214) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_214).overflow = false
    rw [c1p214_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_214) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_214).overflow = false
    rw [c1p214_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_214) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_214).overflow = false
    rw [c1p214_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_214) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_214).overflow = false
    rw [c1p214_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_214) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_214).overflow = false
    rw [c1p214_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_214) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_214).overflow = false
    rw [c1p214_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_214) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_214).overflow = false
    rw [c1p214_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_214) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_214).overflow = false
    rw [c1p214_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_214) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_214).overflow = false
    rw [c1p214_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_214) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_214).overflow = false
    rw [c1p214_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 215. -/
def start_1_215 : Level := canon clock1 215

checkpoints c1p215 := sched1 from start_1_215

theorem period_1_215 : Period clock1 215 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_215 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p215_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_215) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_215).overflow = false
    rw [c1p215_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_215) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_215).overflow = false
    rw [c1p215_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_215) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_215).overflow = false
    rw [c1p215_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_215) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_215).overflow = false
    rw [c1p215_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_215) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_215).overflow = false
    rw [c1p215_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_215) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_215).overflow = false
    rw [c1p215_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_215) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_215).overflow = false
    rw [c1p215_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_215) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_215).overflow = false
    rw [c1p215_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_215) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_215).overflow = false
    rw [c1p215_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_215) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_215).overflow = false
    rw [c1p215_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_215) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_215).overflow = false
    rw [c1p215_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_215) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_215).overflow = false
    rw [c1p215_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_215) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_215).overflow = false
    rw [c1p215_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 216. -/
def start_1_216 : Level := canon clock1 216

checkpoints c1p216 := sched1 from start_1_216

theorem period_1_216 : Period clock1 216 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_216 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p216_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_216) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_216).overflow = false
    rw [c1p216_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_216) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_216).overflow = false
    rw [c1p216_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_216) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_216).overflow = false
    rw [c1p216_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_216) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_216).overflow = false
    rw [c1p216_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_216) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_216).overflow = false
    rw [c1p216_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_216) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_216).overflow = false
    rw [c1p216_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_216) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_216).overflow = false
    rw [c1p216_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_216) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_216).overflow = false
    rw [c1p216_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_216) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_216).overflow = false
    rw [c1p216_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_216) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_216).overflow = false
    rw [c1p216_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_216) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_216).overflow = false
    rw [c1p216_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_216) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_216).overflow = false
    rw [c1p216_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_216) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_216).overflow = false
    rw [c1p216_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 217. -/
def start_1_217 : Level := canon clock1 217

checkpoints c1p217 := sched1 from start_1_217

theorem period_1_217 : Period clock1 217 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_217 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p217_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_217) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_217).overflow = false
    rw [c1p217_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_217) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_217).overflow = false
    rw [c1p217_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_217) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_217).overflow = false
    rw [c1p217_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_217) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_217).overflow = false
    rw [c1p217_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_217) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_217).overflow = false
    rw [c1p217_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_217) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_217).overflow = false
    rw [c1p217_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_217) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_217).overflow = false
    rw [c1p217_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_217) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_217).overflow = false
    rw [c1p217_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_217) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_217).overflow = false
    rw [c1p217_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_217) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_217).overflow = false
    rw [c1p217_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_217) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_217).overflow = false
    rw [c1p217_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_217) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_217).overflow = false
    rw [c1p217_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_217) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_217).overflow = false
    rw [c1p217_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 218. -/
def start_1_218 : Level := canon clock1 218

checkpoints c1p218 := sched1 from start_1_218

theorem period_1_218 : Period clock1 218 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_218 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p218_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_218) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_218).overflow = false
    rw [c1p218_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_218) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_218).overflow = false
    rw [c1p218_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_218) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_218).overflow = false
    rw [c1p218_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_218) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_218).overflow = false
    rw [c1p218_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_218) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_218).overflow = false
    rw [c1p218_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_218) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_218).overflow = false
    rw [c1p218_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_218) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_218).overflow = false
    rw [c1p218_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_218) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_218).overflow = false
    rw [c1p218_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_218) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_218).overflow = false
    rw [c1p218_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_218) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_218).overflow = false
    rw [c1p218_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_218) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_218).overflow = false
    rw [c1p218_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_218) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_218).overflow = false
    rw [c1p218_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_218) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_218).overflow = false
    rw [c1p218_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 219. -/
def start_1_219 : Level := canon clock1 219

checkpoints c1p219 := sched1 from start_1_219

theorem period_1_219 : Period clock1 219 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_219 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p219_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_219) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_219).overflow = false
    rw [c1p219_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_219) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_219).overflow = false
    rw [c1p219_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_219) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_219).overflow = false
    rw [c1p219_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_219) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_219).overflow = false
    rw [c1p219_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_219) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_219).overflow = false
    rw [c1p219_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_219) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_219).overflow = false
    rw [c1p219_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_219) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_219).overflow = false
    rw [c1p219_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_219) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_219).overflow = false
    rw [c1p219_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_219) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_219).overflow = false
    rw [c1p219_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_219) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_219).overflow = false
    rw [c1p219_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_219) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_219).overflow = false
    rw [c1p219_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_219) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_219).overflow = false
    rw [c1p219_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_219) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_219).overflow = false
    rw [c1p219_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 220. -/
def start_1_220 : Level := canon clock1 220

checkpoints c1p220 := sched1 from start_1_220

theorem period_1_220 : Period clock1 220 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_220 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p220_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_220) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_220).overflow = false
    rw [c1p220_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_220) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_220).overflow = false
    rw [c1p220_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_220) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_220).overflow = false
    rw [c1p220_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_220) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_220).overflow = false
    rw [c1p220_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_220) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_220).overflow = false
    rw [c1p220_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_220) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_220).overflow = false
    rw [c1p220_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_220) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_220).overflow = false
    rw [c1p220_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_220) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_220).overflow = false
    rw [c1p220_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_220) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_220).overflow = false
    rw [c1p220_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_220) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_220).overflow = false
    rw [c1p220_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_220) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_220).overflow = false
    rw [c1p220_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_220) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_220).overflow = false
    rw [c1p220_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_220) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_220).overflow = false
    rw [c1p220_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 221. -/
def start_1_221 : Level := canon clock1 221

checkpoints c1p221 := sched1 from start_1_221

theorem period_1_221 : Period clock1 221 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_221 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p221_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_221) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_221).overflow = false
    rw [c1p221_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_221) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_221).overflow = false
    rw [c1p221_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_221) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_221).overflow = false
    rw [c1p221_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_221) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_221).overflow = false
    rw [c1p221_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_221) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_221).overflow = false
    rw [c1p221_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_221) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_221).overflow = false
    rw [c1p221_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_221) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_221).overflow = false
    rw [c1p221_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_221) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_221).overflow = false
    rw [c1p221_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_221) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_221).overflow = false
    rw [c1p221_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_221) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_221).overflow = false
    rw [c1p221_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_221) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_221).overflow = false
    rw [c1p221_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_221) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_221).overflow = false
    rw [c1p221_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_221) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_221).overflow = false
    rw [c1p221_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 222. -/
def start_1_222 : Level := canon clock1 222

checkpoints c1p222 := sched1 from start_1_222

theorem period_1_222 : Period clock1 222 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_222 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p222_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_222) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_222).overflow = false
    rw [c1p222_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_222) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_222).overflow = false
    rw [c1p222_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_222) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_222).overflow = false
    rw [c1p222_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_222) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_222).overflow = false
    rw [c1p222_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_222) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_222).overflow = false
    rw [c1p222_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_222) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_222).overflow = false
    rw [c1p222_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_222) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_222).overflow = false
    rw [c1p222_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_222) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_222).overflow = false
    rw [c1p222_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_222) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_222).overflow = false
    rw [c1p222_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_222) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_222).overflow = false
    rw [c1p222_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_222) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_222).overflow = false
    rw [c1p222_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_222) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_222).overflow = false
    rw [c1p222_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_222) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_222).overflow = false
    rw [c1p222_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 223. -/
def start_1_223 : Level := canon clock1 223

checkpoints c1p223 := sched1 from start_1_223

theorem period_1_223 : Period clock1 223 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_223 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p223_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_223) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_223).overflow = false
    rw [c1p223_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_223) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_223).overflow = false
    rw [c1p223_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_223) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_223).overflow = false
    rw [c1p223_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_223) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_223).overflow = false
    rw [c1p223_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_223) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_223).overflow = false
    rw [c1p223_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_223) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_223).overflow = false
    rw [c1p223_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_223) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_223).overflow = false
    rw [c1p223_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_223) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_223).overflow = false
    rw [c1p223_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_223) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_223).overflow = false
    rw [c1p223_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_223) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_223).overflow = false
    rw [c1p223_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_223) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_223).overflow = false
    rw [c1p223_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_223) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_223).overflow = false
    rw [c1p223_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_223) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_223).overflow = false
    rw [c1p223_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 224. -/
def start_1_224 : Level := canon clock1 224

checkpoints c1p224 := sched1 from start_1_224

theorem period_1_224 : Period clock1 224 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_224 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p224_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_224) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_224).overflow = false
    rw [c1p224_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_224) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_224).overflow = false
    rw [c1p224_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_224) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_224).overflow = false
    rw [c1p224_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_224) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_224).overflow = false
    rw [c1p224_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_224) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_224).overflow = false
    rw [c1p224_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_224) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_224).overflow = false
    rw [c1p224_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_224) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_224).overflow = false
    rw [c1p224_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_224) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_224).overflow = false
    rw [c1p224_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_224) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_224).overflow = false
    rw [c1p224_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_224) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_224).overflow = false
    rw [c1p224_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_224) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_224).overflow = false
    rw [c1p224_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_224) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_224).overflow = false
    rw [c1p224_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_224) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_224).overflow = false
    rw [c1p224_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 225. -/
def start_1_225 : Level := canon clock1 225

checkpoints c1p225 := sched1 from start_1_225

theorem period_1_225 : Period clock1 225 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_225 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p225_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_225) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_225).overflow = false
    rw [c1p225_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_225) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_225).overflow = false
    rw [c1p225_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_225) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_225).overflow = false
    rw [c1p225_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_225) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_225).overflow = false
    rw [c1p225_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_225) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_225).overflow = false
    rw [c1p225_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_225) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_225).overflow = false
    rw [c1p225_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_225) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_225).overflow = false
    rw [c1p225_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_225) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_225).overflow = false
    rw [c1p225_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_225) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_225).overflow = false
    rw [c1p225_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_225) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_225).overflow = false
    rw [c1p225_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_225) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_225).overflow = false
    rw [c1p225_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_225) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_225).overflow = false
    rw [c1p225_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_225) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_225).overflow = false
    rw [c1p225_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 226. -/
def start_1_226 : Level := canon clock1 226

checkpoints c1p226 := sched1 from start_1_226

theorem period_1_226 : Period clock1 226 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_226 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p226_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_226) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_226).overflow = false
    rw [c1p226_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_226) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_226).overflow = false
    rw [c1p226_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_226) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_226).overflow = false
    rw [c1p226_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_226) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_226).overflow = false
    rw [c1p226_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_226) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_226).overflow = false
    rw [c1p226_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_226) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_226).overflow = false
    rw [c1p226_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_226) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_226).overflow = false
    rw [c1p226_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_226) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_226).overflow = false
    rw [c1p226_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_226) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_226).overflow = false
    rw [c1p226_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_226) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_226).overflow = false
    rw [c1p226_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_226) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_226).overflow = false
    rw [c1p226_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_226) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_226).overflow = false
    rw [c1p226_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_226) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_226).overflow = false
    rw [c1p226_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 227. -/
def start_1_227 : Level := canon clock1 227

checkpoints c1p227 := sched1 from start_1_227

theorem period_1_227 : Period clock1 227 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_227 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p227_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_227) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_227).overflow = false
    rw [c1p227_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_227) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_227).overflow = false
    rw [c1p227_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_227) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_227).overflow = false
    rw [c1p227_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_227) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_227).overflow = false
    rw [c1p227_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_227) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_227).overflow = false
    rw [c1p227_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_227) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_227).overflow = false
    rw [c1p227_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_227) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_227).overflow = false
    rw [c1p227_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_227) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_227).overflow = false
    rw [c1p227_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_227) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_227).overflow = false
    rw [c1p227_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_227) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_227).overflow = false
    rw [c1p227_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_227) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_227).overflow = false
    rw [c1p227_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_227) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_227).overflow = false
    rw [c1p227_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_227) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_227).overflow = false
    rw [c1p227_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 228. -/
def start_1_228 : Level := canon clock1 228

checkpoints c1p228 := sched1 from start_1_228

theorem period_1_228 : Period clock1 228 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_228 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p228_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_228) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_228).overflow = false
    rw [c1p228_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_228) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_228).overflow = false
    rw [c1p228_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_228) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_228).overflow = false
    rw [c1p228_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_228) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_228).overflow = false
    rw [c1p228_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_228) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_228).overflow = false
    rw [c1p228_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_228) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_228).overflow = false
    rw [c1p228_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_228) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_228).overflow = false
    rw [c1p228_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_228) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_228).overflow = false
    rw [c1p228_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_228) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_228).overflow = false
    rw [c1p228_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_228) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_228).overflow = false
    rw [c1p228_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_228) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_228).overflow = false
    rw [c1p228_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_228) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_228).overflow = false
    rw [c1p228_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_228) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_228).overflow = false
    rw [c1p228_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 229. -/
def start_1_229 : Level := canon clock1 229

checkpoints c1p229 := sched1 from start_1_229

theorem period_1_229 : Period clock1 229 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_229 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p229_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_229) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_229).overflow = false
    rw [c1p229_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_229) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_229).overflow = false
    rw [c1p229_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_229) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_229).overflow = false
    rw [c1p229_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_229) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_229).overflow = false
    rw [c1p229_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_229) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_229).overflow = false
    rw [c1p229_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_229) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_229).overflow = false
    rw [c1p229_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_229) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_229).overflow = false
    rw [c1p229_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_229) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_229).overflow = false
    rw [c1p229_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_229) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_229).overflow = false
    rw [c1p229_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_229) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_229).overflow = false
    rw [c1p229_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_229) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_229).overflow = false
    rw [c1p229_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_229) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_229).overflow = false
    rw [c1p229_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_229) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_229).overflow = false
    rw [c1p229_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 230. -/
def start_1_230 : Level := canon clock1 230

checkpoints c1p230 := sched1 from start_1_230

theorem period_1_230 : Period clock1 230 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_230 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p230_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_230) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_230).overflow = false
    rw [c1p230_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_230) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_230).overflow = false
    rw [c1p230_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_230) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_230).overflow = false
    rw [c1p230_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_230) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_230).overflow = false
    rw [c1p230_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_230) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_230).overflow = false
    rw [c1p230_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_230) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_230).overflow = false
    rw [c1p230_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_230) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_230).overflow = false
    rw [c1p230_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_230) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_230).overflow = false
    rw [c1p230_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_230) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_230).overflow = false
    rw [c1p230_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_230) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_230).overflow = false
    rw [c1p230_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_230) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_230).overflow = false
    rw [c1p230_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_230) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_230).overflow = false
    rw [c1p230_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_230) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_230).overflow = false
    rw [c1p230_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 231. -/
def start_1_231 : Level := canon clock1 231

checkpoints c1p231 := sched1 from start_1_231

theorem period_1_231 : Period clock1 231 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_231 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p231_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_231) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_231).overflow = false
    rw [c1p231_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_231) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_231).overflow = false
    rw [c1p231_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_231) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_231).overflow = false
    rw [c1p231_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_231) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_231).overflow = false
    rw [c1p231_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_231) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_231).overflow = false
    rw [c1p231_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_231) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_231).overflow = false
    rw [c1p231_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_231) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_231).overflow = false
    rw [c1p231_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_231) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_231).overflow = false
    rw [c1p231_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_231) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_231).overflow = false
    rw [c1p231_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_231) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_231).overflow = false
    rw [c1p231_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_231) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_231).overflow = false
    rw [c1p231_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_231) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_231).overflow = false
    rw [c1p231_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_231) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_231).overflow = false
    rw [c1p231_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 232. -/
def start_1_232 : Level := canon clock1 232

checkpoints c1p232 := sched1 from start_1_232

theorem period_1_232 : Period clock1 232 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_232 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p232_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_232) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_232).overflow = false
    rw [c1p232_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_232) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_232).overflow = false
    rw [c1p232_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_232) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_232).overflow = false
    rw [c1p232_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_232) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_232).overflow = false
    rw [c1p232_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_232) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_232).overflow = false
    rw [c1p232_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_232) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_232).overflow = false
    rw [c1p232_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_232) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_232).overflow = false
    rw [c1p232_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_232) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_232).overflow = false
    rw [c1p232_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_232) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_232).overflow = false
    rw [c1p232_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_232) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_232).overflow = false
    rw [c1p232_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_232) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_232).overflow = false
    rw [c1p232_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_232) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_232).overflow = false
    rw [c1p232_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_232) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_232).overflow = false
    rw [c1p232_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 233. -/
def start_1_233 : Level := canon clock1 233

checkpoints c1p233 := sched1 from start_1_233

theorem period_1_233 : Period clock1 233 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_233 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p233_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_233) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_233).overflow = false
    rw [c1p233_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_233) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_233).overflow = false
    rw [c1p233_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_233) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_233).overflow = false
    rw [c1p233_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_233) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_233).overflow = false
    rw [c1p233_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_233) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_233).overflow = false
    rw [c1p233_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_233) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_233).overflow = false
    rw [c1p233_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_233) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_233).overflow = false
    rw [c1p233_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_233) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_233).overflow = false
    rw [c1p233_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_233) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_233).overflow = false
    rw [c1p233_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_233) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_233).overflow = false
    rw [c1p233_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_233) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_233).overflow = false
    rw [c1p233_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_233) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_233).overflow = false
    rw [c1p233_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_233) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_233).overflow = false
    rw [c1p233_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 234. -/
def start_1_234 : Level := canon clock1 234

checkpoints c1p234 := sched1 from start_1_234

theorem period_1_234 : Period clock1 234 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_234 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p234_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_234) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_234).overflow = false
    rw [c1p234_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_234) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_234).overflow = false
    rw [c1p234_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_234) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_234).overflow = false
    rw [c1p234_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_234) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_234).overflow = false
    rw [c1p234_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_234) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_234).overflow = false
    rw [c1p234_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_234) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_234).overflow = false
    rw [c1p234_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_234) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_234).overflow = false
    rw [c1p234_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_234) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_234).overflow = false
    rw [c1p234_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_234) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_234).overflow = false
    rw [c1p234_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_234) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_234).overflow = false
    rw [c1p234_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_234) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_234).overflow = false
    rw [c1p234_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_234) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_234).overflow = false
    rw [c1p234_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_234) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_234).overflow = false
    rw [c1p234_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 235. -/
def start_1_235 : Level := canon clock1 235

checkpoints c1p235 := sched1 from start_1_235

theorem period_1_235 : Period clock1 235 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_235 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p235_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_235) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_235).overflow = false
    rw [c1p235_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_235) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_235).overflow = false
    rw [c1p235_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_235) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_235).overflow = false
    rw [c1p235_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_235) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_235).overflow = false
    rw [c1p235_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_235) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_235).overflow = false
    rw [c1p235_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_235) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_235).overflow = false
    rw [c1p235_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_235) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_235).overflow = false
    rw [c1p235_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_235) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_235).overflow = false
    rw [c1p235_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_235) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_235).overflow = false
    rw [c1p235_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_235) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_235).overflow = false
    rw [c1p235_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_235) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_235).overflow = false
    rw [c1p235_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_235) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_235).overflow = false
    rw [c1p235_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_235) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_235).overflow = false
    rw [c1p235_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 236. -/
def start_1_236 : Level := canon clock1 236

checkpoints c1p236 := sched1 from start_1_236

theorem period_1_236 : Period clock1 236 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_236 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p236_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_236) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_236).overflow = false
    rw [c1p236_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_236) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_236).overflow = false
    rw [c1p236_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_236) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_236).overflow = false
    rw [c1p236_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_236) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_236).overflow = false
    rw [c1p236_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_236) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_236).overflow = false
    rw [c1p236_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_236) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_236).overflow = false
    rw [c1p236_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_236) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_236).overflow = false
    rw [c1p236_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_236) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_236).overflow = false
    rw [c1p236_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_236) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_236).overflow = false
    rw [c1p236_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_236) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_236).overflow = false
    rw [c1p236_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_236) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_236).overflow = false
    rw [c1p236_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_236) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_236).overflow = false
    rw [c1p236_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_236) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_236).overflow = false
    rw [c1p236_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 237. -/
def start_1_237 : Level := canon clock1 237

checkpoints c1p237 := sched1 from start_1_237

theorem period_1_237 : Period clock1 237 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_237 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p237_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_237) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_237).overflow = false
    rw [c1p237_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_237) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_237).overflow = false
    rw [c1p237_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_237) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_237).overflow = false
    rw [c1p237_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_237) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_237).overflow = false
    rw [c1p237_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_237) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_237).overflow = false
    rw [c1p237_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_237) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_237).overflow = false
    rw [c1p237_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_237) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_237).overflow = false
    rw [c1p237_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_237) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_237).overflow = false
    rw [c1p237_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_237) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_237).overflow = false
    rw [c1p237_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_237) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_237).overflow = false
    rw [c1p237_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_237) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_237).overflow = false
    rw [c1p237_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_237) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_237).overflow = false
    rw [c1p237_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_237) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_237).overflow = false
    rw [c1p237_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 238. -/
def start_1_238 : Level := canon clock1 238

checkpoints c1p238 := sched1 from start_1_238

theorem period_1_238 : Period clock1 238 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_238 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p238_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_238) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_238).overflow = false
    rw [c1p238_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_238) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_238).overflow = false
    rw [c1p238_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_238) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_238).overflow = false
    rw [c1p238_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_238) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_238).overflow = false
    rw [c1p238_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_238) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_238).overflow = false
    rw [c1p238_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_238) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_238).overflow = false
    rw [c1p238_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_238) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_238).overflow = false
    rw [c1p238_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_238) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_238).overflow = false
    rw [c1p238_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_238) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_238).overflow = false
    rw [c1p238_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_238) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_238).overflow = false
    rw [c1p238_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_238) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_238).overflow = false
    rw [c1p238_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_238) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_238).overflow = false
    rw [c1p238_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_238) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_238).overflow = false
    rw [c1p238_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 239. -/
def start_1_239 : Level := canon clock1 239

checkpoints c1p239 := sched1 from start_1_239

theorem period_1_239 : Period clock1 239 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_239 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p239_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_239) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_239).overflow = false
    rw [c1p239_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_239) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_239).overflow = false
    rw [c1p239_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_239) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_239).overflow = false
    rw [c1p239_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_239) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_239).overflow = false
    rw [c1p239_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_239) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_239).overflow = false
    rw [c1p239_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_239) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_239).overflow = false
    rw [c1p239_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_239) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_239).overflow = false
    rw [c1p239_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_239) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_239).overflow = false
    rw [c1p239_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_239) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_239).overflow = false
    rw [c1p239_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_239) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_239).overflow = false
    rw [c1p239_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_239) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_239).overflow = false
    rw [c1p239_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_239) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_239).overflow = false
    rw [c1p239_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_239) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_239).overflow = false
    rw [c1p239_run_13]
    circuit_decide

theorem periods_1_210 (j : ℕ) (h1 : 210 ≤ j) (h2 : j < 240) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_210, period_1_211, period_1_212, period_1_213, period_1_214, period_1_215,
    period_1_216, period_1_217, period_1_218, period_1_219, period_1_220, period_1_221,
    period_1_222, period_1_223, period_1_224, period_1_225, period_1_226, period_1_227,
    period_1_228, period_1_229, period_1_230, period_1_231, period_1_232, period_1_233,
    period_1_234, period_1_235, period_1_236, period_1_237, period_1_238, period_1_239]

assert_standard_axioms periods_1_210

end Redstone.Exhaustive.HopperClock
