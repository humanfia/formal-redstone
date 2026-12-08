import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `260 ≤ j < 280` (`periods_2_260`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 260. -/
def start_2_260 : Level := canon clock2 260

checkpoints c2p260 := sched2 from start_2_260

theorem period_2_260 : Period clock2 260 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_260 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p260_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_260) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_260).overflow = false
    rw [c2p260_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_260) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_260).overflow = false
    rw [c2p260_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_260) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_260).overflow = false
    rw [c2p260_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_260) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_260).overflow = false
    rw [c2p260_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_260) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_260).overflow = false
    rw [c2p260_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_260) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_260).overflow = false
    rw [c2p260_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_260) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_260).overflow = false
    rw [c2p260_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_260) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_260).overflow = false
    rw [c2p260_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_260) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_260).overflow = false
    rw [c2p260_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_260) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_260).overflow = false
    rw [c2p260_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_260) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_260).overflow = false
    rw [c2p260_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_260) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_260).overflow = false
    rw [c2p260_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_260) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_260).overflow = false
    rw [c2p260_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_260) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_260).overflow = false
    rw [c2p260_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_260) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_260).overflow = false
    rw [c2p260_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_260) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_260).overflow = false
    rw [c2p260_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_260) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_260).overflow = false
    rw [c2p260_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_260) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_260).overflow = false
    rw [c2p260_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_260) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_260).overflow = false
    rw [c2p260_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 261. -/
def start_2_261 : Level := canon clock2 261

checkpoints c2p261 := sched2 from start_2_261

theorem period_2_261 : Period clock2 261 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_261 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p261_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_261) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_261).overflow = false
    rw [c2p261_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_261) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_261).overflow = false
    rw [c2p261_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_261) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_261).overflow = false
    rw [c2p261_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_261) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_261).overflow = false
    rw [c2p261_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_261) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_261).overflow = false
    rw [c2p261_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_261) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_261).overflow = false
    rw [c2p261_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_261) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_261).overflow = false
    rw [c2p261_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_261) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_261).overflow = false
    rw [c2p261_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_261) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_261).overflow = false
    rw [c2p261_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_261) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_261).overflow = false
    rw [c2p261_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_261) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_261).overflow = false
    rw [c2p261_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_261) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_261).overflow = false
    rw [c2p261_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_261) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_261).overflow = false
    rw [c2p261_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_261) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_261).overflow = false
    rw [c2p261_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_261) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_261).overflow = false
    rw [c2p261_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_261) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_261).overflow = false
    rw [c2p261_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_261) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_261).overflow = false
    rw [c2p261_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_261) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_261).overflow = false
    rw [c2p261_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_261) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_261).overflow = false
    rw [c2p261_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 262. -/
def start_2_262 : Level := canon clock2 262

checkpoints c2p262 := sched2 from start_2_262

theorem period_2_262 : Period clock2 262 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_262 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p262_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_262) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_262).overflow = false
    rw [c2p262_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_262) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_262).overflow = false
    rw [c2p262_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_262) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_262).overflow = false
    rw [c2p262_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_262) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_262).overflow = false
    rw [c2p262_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_262) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_262).overflow = false
    rw [c2p262_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_262) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_262).overflow = false
    rw [c2p262_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_262) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_262).overflow = false
    rw [c2p262_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_262) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_262).overflow = false
    rw [c2p262_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_262) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_262).overflow = false
    rw [c2p262_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_262) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_262).overflow = false
    rw [c2p262_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_262) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_262).overflow = false
    rw [c2p262_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_262) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_262).overflow = false
    rw [c2p262_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_262) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_262).overflow = false
    rw [c2p262_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_262) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_262).overflow = false
    rw [c2p262_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_262) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_262).overflow = false
    rw [c2p262_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_262) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_262).overflow = false
    rw [c2p262_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_262) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_262).overflow = false
    rw [c2p262_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_262) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_262).overflow = false
    rw [c2p262_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_262) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_262).overflow = false
    rw [c2p262_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 263. -/
def start_2_263 : Level := canon clock2 263

checkpoints c2p263 := sched2 from start_2_263

theorem period_2_263 : Period clock2 263 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_263 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p263_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_263) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_263).overflow = false
    rw [c2p263_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_263) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_263).overflow = false
    rw [c2p263_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_263) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_263).overflow = false
    rw [c2p263_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_263) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_263).overflow = false
    rw [c2p263_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_263) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_263).overflow = false
    rw [c2p263_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_263) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_263).overflow = false
    rw [c2p263_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_263) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_263).overflow = false
    rw [c2p263_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_263) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_263).overflow = false
    rw [c2p263_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_263) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_263).overflow = false
    rw [c2p263_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_263) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_263).overflow = false
    rw [c2p263_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_263) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_263).overflow = false
    rw [c2p263_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_263) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_263).overflow = false
    rw [c2p263_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_263) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_263).overflow = false
    rw [c2p263_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_263) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_263).overflow = false
    rw [c2p263_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_263) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_263).overflow = false
    rw [c2p263_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_263) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_263).overflow = false
    rw [c2p263_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_263) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_263).overflow = false
    rw [c2p263_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_263) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_263).overflow = false
    rw [c2p263_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_263) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_263).overflow = false
    rw [c2p263_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 264. -/
def start_2_264 : Level := canon clock2 264

checkpoints c2p264 := sched2 from start_2_264

theorem period_2_264 : Period clock2 264 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_264 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p264_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_264) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_264).overflow = false
    rw [c2p264_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_264) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_264).overflow = false
    rw [c2p264_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_264) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_264).overflow = false
    rw [c2p264_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_264) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_264).overflow = false
    rw [c2p264_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_264) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_264).overflow = false
    rw [c2p264_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_264) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_264).overflow = false
    rw [c2p264_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_264) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_264).overflow = false
    rw [c2p264_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_264) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_264).overflow = false
    rw [c2p264_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_264) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_264).overflow = false
    rw [c2p264_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_264) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_264).overflow = false
    rw [c2p264_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_264) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_264).overflow = false
    rw [c2p264_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_264) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_264).overflow = false
    rw [c2p264_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_264) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_264).overflow = false
    rw [c2p264_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_264) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_264).overflow = false
    rw [c2p264_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_264) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_264).overflow = false
    rw [c2p264_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_264) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_264).overflow = false
    rw [c2p264_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_264) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_264).overflow = false
    rw [c2p264_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_264) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_264).overflow = false
    rw [c2p264_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_264) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_264).overflow = false
    rw [c2p264_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 265. -/
def start_2_265 : Level := canon clock2 265

checkpoints c2p265 := sched2 from start_2_265

theorem period_2_265 : Period clock2 265 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_265 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p265_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_265) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_265).overflow = false
    rw [c2p265_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_265) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_265).overflow = false
    rw [c2p265_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_265) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_265).overflow = false
    rw [c2p265_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_265) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_265).overflow = false
    rw [c2p265_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_265) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_265).overflow = false
    rw [c2p265_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_265) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_265).overflow = false
    rw [c2p265_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_265) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_265).overflow = false
    rw [c2p265_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_265) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_265).overflow = false
    rw [c2p265_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_265) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_265).overflow = false
    rw [c2p265_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_265) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_265).overflow = false
    rw [c2p265_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_265) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_265).overflow = false
    rw [c2p265_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_265) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_265).overflow = false
    rw [c2p265_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_265) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_265).overflow = false
    rw [c2p265_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_265) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_265).overflow = false
    rw [c2p265_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_265) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_265).overflow = false
    rw [c2p265_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_265) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_265).overflow = false
    rw [c2p265_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_265) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_265).overflow = false
    rw [c2p265_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_265) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_265).overflow = false
    rw [c2p265_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_265) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_265).overflow = false
    rw [c2p265_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 266. -/
def start_2_266 : Level := canon clock2 266

checkpoints c2p266 := sched2 from start_2_266

theorem period_2_266 : Period clock2 266 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_266 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p266_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_266) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_266).overflow = false
    rw [c2p266_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_266) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_266).overflow = false
    rw [c2p266_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_266) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_266).overflow = false
    rw [c2p266_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_266) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_266).overflow = false
    rw [c2p266_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_266) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_266).overflow = false
    rw [c2p266_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_266) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_266).overflow = false
    rw [c2p266_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_266) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_266).overflow = false
    rw [c2p266_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_266) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_266).overflow = false
    rw [c2p266_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_266) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_266).overflow = false
    rw [c2p266_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_266) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_266).overflow = false
    rw [c2p266_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_266) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_266).overflow = false
    rw [c2p266_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_266) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_266).overflow = false
    rw [c2p266_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_266) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_266).overflow = false
    rw [c2p266_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_266) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_266).overflow = false
    rw [c2p266_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_266) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_266).overflow = false
    rw [c2p266_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_266) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_266).overflow = false
    rw [c2p266_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_266) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_266).overflow = false
    rw [c2p266_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_266) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_266).overflow = false
    rw [c2p266_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_266) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_266).overflow = false
    rw [c2p266_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 267. -/
def start_2_267 : Level := canon clock2 267

checkpoints c2p267 := sched2 from start_2_267

theorem period_2_267 : Period clock2 267 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_267 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p267_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_267) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_267).overflow = false
    rw [c2p267_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_267) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_267).overflow = false
    rw [c2p267_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_267) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_267).overflow = false
    rw [c2p267_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_267) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_267).overflow = false
    rw [c2p267_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_267) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_267).overflow = false
    rw [c2p267_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_267) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_267).overflow = false
    rw [c2p267_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_267) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_267).overflow = false
    rw [c2p267_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_267) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_267).overflow = false
    rw [c2p267_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_267) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_267).overflow = false
    rw [c2p267_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_267) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_267).overflow = false
    rw [c2p267_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_267) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_267).overflow = false
    rw [c2p267_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_267) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_267).overflow = false
    rw [c2p267_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_267) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_267).overflow = false
    rw [c2p267_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_267) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_267).overflow = false
    rw [c2p267_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_267) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_267).overflow = false
    rw [c2p267_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_267) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_267).overflow = false
    rw [c2p267_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_267) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_267).overflow = false
    rw [c2p267_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_267) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_267).overflow = false
    rw [c2p267_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_267) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_267).overflow = false
    rw [c2p267_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 268. -/
def start_2_268 : Level := canon clock2 268

checkpoints c2p268 := sched2 from start_2_268

theorem period_2_268 : Period clock2 268 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_268 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p268_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_268) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_268).overflow = false
    rw [c2p268_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_268) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_268).overflow = false
    rw [c2p268_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_268) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_268).overflow = false
    rw [c2p268_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_268) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_268).overflow = false
    rw [c2p268_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_268) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_268).overflow = false
    rw [c2p268_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_268) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_268).overflow = false
    rw [c2p268_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_268) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_268).overflow = false
    rw [c2p268_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_268) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_268).overflow = false
    rw [c2p268_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_268) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_268).overflow = false
    rw [c2p268_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_268) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_268).overflow = false
    rw [c2p268_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_268) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_268).overflow = false
    rw [c2p268_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_268) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_268).overflow = false
    rw [c2p268_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_268) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_268).overflow = false
    rw [c2p268_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_268) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_268).overflow = false
    rw [c2p268_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_268) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_268).overflow = false
    rw [c2p268_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_268) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_268).overflow = false
    rw [c2p268_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_268) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_268).overflow = false
    rw [c2p268_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_268) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_268).overflow = false
    rw [c2p268_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_268) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_268).overflow = false
    rw [c2p268_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 269. -/
def start_2_269 : Level := canon clock2 269

checkpoints c2p269 := sched2 from start_2_269

theorem period_2_269 : Period clock2 269 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_269 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p269_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_269) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_269).overflow = false
    rw [c2p269_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_269) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_269).overflow = false
    rw [c2p269_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_269) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_269).overflow = false
    rw [c2p269_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_269) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_269).overflow = false
    rw [c2p269_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_269) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_269).overflow = false
    rw [c2p269_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_269) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_269).overflow = false
    rw [c2p269_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_269) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_269).overflow = false
    rw [c2p269_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_269) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_269).overflow = false
    rw [c2p269_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_269) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_269).overflow = false
    rw [c2p269_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_269) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_269).overflow = false
    rw [c2p269_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_269) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_269).overflow = false
    rw [c2p269_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_269) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_269).overflow = false
    rw [c2p269_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_269) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_269).overflow = false
    rw [c2p269_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_269) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_269).overflow = false
    rw [c2p269_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_269) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_269).overflow = false
    rw [c2p269_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_269) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_269).overflow = false
    rw [c2p269_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_269) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_269).overflow = false
    rw [c2p269_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_269) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_269).overflow = false
    rw [c2p269_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_269) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_269).overflow = false
    rw [c2p269_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 270. -/
def start_2_270 : Level := canon clock2 270

checkpoints c2p270 := sched2 from start_2_270

theorem period_2_270 : Period clock2 270 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_270 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p270_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_270) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_270).overflow = false
    rw [c2p270_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_270) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_270).overflow = false
    rw [c2p270_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_270) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_270).overflow = false
    rw [c2p270_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_270) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_270).overflow = false
    rw [c2p270_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_270) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_270).overflow = false
    rw [c2p270_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_270) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_270).overflow = false
    rw [c2p270_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_270) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_270).overflow = false
    rw [c2p270_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_270) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_270).overflow = false
    rw [c2p270_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_270) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_270).overflow = false
    rw [c2p270_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_270) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_270).overflow = false
    rw [c2p270_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_270) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_270).overflow = false
    rw [c2p270_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_270) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_270).overflow = false
    rw [c2p270_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_270) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_270).overflow = false
    rw [c2p270_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_270) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_270).overflow = false
    rw [c2p270_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_270) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_270).overflow = false
    rw [c2p270_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_270) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_270).overflow = false
    rw [c2p270_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_270) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_270).overflow = false
    rw [c2p270_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_270) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_270).overflow = false
    rw [c2p270_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_270) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_270).overflow = false
    rw [c2p270_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 271. -/
def start_2_271 : Level := canon clock2 271

checkpoints c2p271 := sched2 from start_2_271

theorem period_2_271 : Period clock2 271 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_271 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p271_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_271) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_271).overflow = false
    rw [c2p271_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_271) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_271).overflow = false
    rw [c2p271_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_271) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_271).overflow = false
    rw [c2p271_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_271) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_271).overflow = false
    rw [c2p271_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_271) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_271).overflow = false
    rw [c2p271_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_271) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_271).overflow = false
    rw [c2p271_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_271) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_271).overflow = false
    rw [c2p271_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_271) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_271).overflow = false
    rw [c2p271_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_271) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_271).overflow = false
    rw [c2p271_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_271) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_271).overflow = false
    rw [c2p271_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_271) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_271).overflow = false
    rw [c2p271_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_271) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_271).overflow = false
    rw [c2p271_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_271) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_271).overflow = false
    rw [c2p271_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_271) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_271).overflow = false
    rw [c2p271_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_271) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_271).overflow = false
    rw [c2p271_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_271) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_271).overflow = false
    rw [c2p271_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_271) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_271).overflow = false
    rw [c2p271_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_271) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_271).overflow = false
    rw [c2p271_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_271) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_271).overflow = false
    rw [c2p271_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 272. -/
def start_2_272 : Level := canon clock2 272

checkpoints c2p272 := sched2 from start_2_272

theorem period_2_272 : Period clock2 272 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_272 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p272_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_272) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_272).overflow = false
    rw [c2p272_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_272) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_272).overflow = false
    rw [c2p272_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_272) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_272).overflow = false
    rw [c2p272_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_272) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_272).overflow = false
    rw [c2p272_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_272) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_272).overflow = false
    rw [c2p272_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_272) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_272).overflow = false
    rw [c2p272_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_272) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_272).overflow = false
    rw [c2p272_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_272) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_272).overflow = false
    rw [c2p272_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_272) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_272).overflow = false
    rw [c2p272_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_272) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_272).overflow = false
    rw [c2p272_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_272) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_272).overflow = false
    rw [c2p272_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_272) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_272).overflow = false
    rw [c2p272_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_272) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_272).overflow = false
    rw [c2p272_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_272) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_272).overflow = false
    rw [c2p272_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_272) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_272).overflow = false
    rw [c2p272_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_272) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_272).overflow = false
    rw [c2p272_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_272) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_272).overflow = false
    rw [c2p272_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_272) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_272).overflow = false
    rw [c2p272_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_272) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_272).overflow = false
    rw [c2p272_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 273. -/
def start_2_273 : Level := canon clock2 273

checkpoints c2p273 := sched2 from start_2_273

theorem period_2_273 : Period clock2 273 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_273 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p273_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_273) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_273).overflow = false
    rw [c2p273_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_273) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_273).overflow = false
    rw [c2p273_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_273) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_273).overflow = false
    rw [c2p273_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_273) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_273).overflow = false
    rw [c2p273_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_273) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_273).overflow = false
    rw [c2p273_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_273) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_273).overflow = false
    rw [c2p273_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_273) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_273).overflow = false
    rw [c2p273_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_273) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_273).overflow = false
    rw [c2p273_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_273) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_273).overflow = false
    rw [c2p273_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_273) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_273).overflow = false
    rw [c2p273_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_273) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_273).overflow = false
    rw [c2p273_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_273) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_273).overflow = false
    rw [c2p273_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_273) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_273).overflow = false
    rw [c2p273_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_273) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_273).overflow = false
    rw [c2p273_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_273) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_273).overflow = false
    rw [c2p273_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_273) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_273).overflow = false
    rw [c2p273_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_273) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_273).overflow = false
    rw [c2p273_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_273) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_273).overflow = false
    rw [c2p273_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_273) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_273).overflow = false
    rw [c2p273_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 274. -/
def start_2_274 : Level := canon clock2 274

checkpoints c2p274 := sched2 from start_2_274

theorem period_2_274 : Period clock2 274 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_274 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p274_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_274) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_274).overflow = false
    rw [c2p274_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_274) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_274).overflow = false
    rw [c2p274_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_274) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_274).overflow = false
    rw [c2p274_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_274) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_274).overflow = false
    rw [c2p274_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_274) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_274).overflow = false
    rw [c2p274_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_274) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_274).overflow = false
    rw [c2p274_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_274) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_274).overflow = false
    rw [c2p274_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_274) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_274).overflow = false
    rw [c2p274_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_274) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_274).overflow = false
    rw [c2p274_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_274) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_274).overflow = false
    rw [c2p274_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_274) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_274).overflow = false
    rw [c2p274_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_274) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_274).overflow = false
    rw [c2p274_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_274) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_274).overflow = false
    rw [c2p274_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_274) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_274).overflow = false
    rw [c2p274_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_274) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_274).overflow = false
    rw [c2p274_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_274) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_274).overflow = false
    rw [c2p274_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_274) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_274).overflow = false
    rw [c2p274_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_274) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_274).overflow = false
    rw [c2p274_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_274) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_274).overflow = false
    rw [c2p274_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 275. -/
def start_2_275 : Level := canon clock2 275

checkpoints c2p275 := sched2 from start_2_275

theorem period_2_275 : Period clock2 275 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_275 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p275_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_275) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_275).overflow = false
    rw [c2p275_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_275) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_275).overflow = false
    rw [c2p275_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_275) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_275).overflow = false
    rw [c2p275_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_275) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_275).overflow = false
    rw [c2p275_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_275) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_275).overflow = false
    rw [c2p275_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_275) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_275).overflow = false
    rw [c2p275_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_275) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_275).overflow = false
    rw [c2p275_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_275) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_275).overflow = false
    rw [c2p275_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_275) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_275).overflow = false
    rw [c2p275_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_275) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_275).overflow = false
    rw [c2p275_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_275) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_275).overflow = false
    rw [c2p275_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_275) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_275).overflow = false
    rw [c2p275_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_275) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_275).overflow = false
    rw [c2p275_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_275) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_275).overflow = false
    rw [c2p275_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_275) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_275).overflow = false
    rw [c2p275_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_275) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_275).overflow = false
    rw [c2p275_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_275) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_275).overflow = false
    rw [c2p275_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_275) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_275).overflow = false
    rw [c2p275_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_275) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_275).overflow = false
    rw [c2p275_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 276. -/
def start_2_276 : Level := canon clock2 276

checkpoints c2p276 := sched2 from start_2_276

theorem period_2_276 : Period clock2 276 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_276 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p276_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_276) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_276).overflow = false
    rw [c2p276_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_276) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_276).overflow = false
    rw [c2p276_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_276) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_276).overflow = false
    rw [c2p276_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_276) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_276).overflow = false
    rw [c2p276_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_276) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_276).overflow = false
    rw [c2p276_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_276) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_276).overflow = false
    rw [c2p276_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_276) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_276).overflow = false
    rw [c2p276_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_276) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_276).overflow = false
    rw [c2p276_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_276) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_276).overflow = false
    rw [c2p276_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_276) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_276).overflow = false
    rw [c2p276_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_276) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_276).overflow = false
    rw [c2p276_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_276) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_276).overflow = false
    rw [c2p276_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_276) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_276).overflow = false
    rw [c2p276_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_276) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_276).overflow = false
    rw [c2p276_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_276) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_276).overflow = false
    rw [c2p276_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_276) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_276).overflow = false
    rw [c2p276_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_276) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_276).overflow = false
    rw [c2p276_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_276) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_276).overflow = false
    rw [c2p276_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_276) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_276).overflow = false
    rw [c2p276_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 277. -/
def start_2_277 : Level := canon clock2 277

checkpoints c2p277 := sched2 from start_2_277

theorem period_2_277 : Period clock2 277 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_277 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p277_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_277) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_277).overflow = false
    rw [c2p277_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_277) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_277).overflow = false
    rw [c2p277_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_277) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_277).overflow = false
    rw [c2p277_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_277) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_277).overflow = false
    rw [c2p277_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_277) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_277).overflow = false
    rw [c2p277_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_277) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_277).overflow = false
    rw [c2p277_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_277) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_277).overflow = false
    rw [c2p277_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_277) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_277).overflow = false
    rw [c2p277_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_277) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_277).overflow = false
    rw [c2p277_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_277) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_277).overflow = false
    rw [c2p277_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_277) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_277).overflow = false
    rw [c2p277_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_277) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_277).overflow = false
    rw [c2p277_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_277) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_277).overflow = false
    rw [c2p277_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_277) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_277).overflow = false
    rw [c2p277_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_277) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_277).overflow = false
    rw [c2p277_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_277) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_277).overflow = false
    rw [c2p277_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_277) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_277).overflow = false
    rw [c2p277_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_277) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_277).overflow = false
    rw [c2p277_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_277) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_277).overflow = false
    rw [c2p277_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 278. -/
def start_2_278 : Level := canon clock2 278

checkpoints c2p278 := sched2 from start_2_278

theorem period_2_278 : Period clock2 278 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_278 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p278_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_278) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_278).overflow = false
    rw [c2p278_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_278) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_278).overflow = false
    rw [c2p278_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_278) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_278).overflow = false
    rw [c2p278_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_278) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_278).overflow = false
    rw [c2p278_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_278) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_278).overflow = false
    rw [c2p278_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_278) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_278).overflow = false
    rw [c2p278_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_278) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_278).overflow = false
    rw [c2p278_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_278) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_278).overflow = false
    rw [c2p278_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_278) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_278).overflow = false
    rw [c2p278_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_278) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_278).overflow = false
    rw [c2p278_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_278) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_278).overflow = false
    rw [c2p278_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_278) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_278).overflow = false
    rw [c2p278_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_278) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_278).overflow = false
    rw [c2p278_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_278) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_278).overflow = false
    rw [c2p278_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_278) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_278).overflow = false
    rw [c2p278_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_278) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_278).overflow = false
    rw [c2p278_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_278) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_278).overflow = false
    rw [c2p278_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_278) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_278).overflow = false
    rw [c2p278_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_278) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_278).overflow = false
    rw [c2p278_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 279. -/
def start_2_279 : Level := canon clock2 279

checkpoints c2p279 := sched2 from start_2_279

theorem period_2_279 : Period clock2 279 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_279 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p279_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_279) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_279).overflow = false
    rw [c2p279_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_279) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_279).overflow = false
    rw [c2p279_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_279) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_279).overflow = false
    rw [c2p279_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_279) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_279).overflow = false
    rw [c2p279_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_279) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_279).overflow = false
    rw [c2p279_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_279) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_279).overflow = false
    rw [c2p279_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_279) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_279).overflow = false
    rw [c2p279_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_279) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_279).overflow = false
    rw [c2p279_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_279) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_279).overflow = false
    rw [c2p279_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_279) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_279).overflow = false
    rw [c2p279_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_279) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_279).overflow = false
    rw [c2p279_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_279) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_279).overflow = false
    rw [c2p279_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_279) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_279).overflow = false
    rw [c2p279_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_279) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_279).overflow = false
    rw [c2p279_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_279) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_279).overflow = false
    rw [c2p279_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_279) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_279).overflow = false
    rw [c2p279_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_279) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_279).overflow = false
    rw [c2p279_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_279) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_279).overflow = false
    rw [c2p279_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_279) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_279).overflow = false
    rw [c2p279_run_19]
    circuit_decide

theorem periods_2_260 (j : ℕ) (h1 : 260 ≤ j) (h2 : j < 280) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_260, period_2_261, period_2_262, period_2_263, period_2_264, period_2_265,
    period_2_266, period_2_267, period_2_268, period_2_269, period_2_270, period_2_271,
    period_2_272, period_2_273, period_2_274, period_2_275, period_2_276, period_2_277,
    period_2_278, period_2_279]

assert_standard_axioms periods_2_260

end Redstone.Exhaustive.HopperClock
