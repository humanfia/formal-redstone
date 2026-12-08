import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `300 ≤ j < 320` (`periods_2_300`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 300. -/
def start_2_300 : Level := canon clock2 300

checkpoints c2p300 := sched2 from start_2_300

theorem period_2_300 : Period clock2 300 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_300 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p300_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_300) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_300).overflow = false
    rw [c2p300_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_300) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_300).overflow = false
    rw [c2p300_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_300) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_300).overflow = false
    rw [c2p300_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_300) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_300).overflow = false
    rw [c2p300_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_300) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_300).overflow = false
    rw [c2p300_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_300) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_300).overflow = false
    rw [c2p300_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_300) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_300).overflow = false
    rw [c2p300_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_300) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_300).overflow = false
    rw [c2p300_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_300) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_300).overflow = false
    rw [c2p300_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_300) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_300).overflow = false
    rw [c2p300_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_300) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_300).overflow = false
    rw [c2p300_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_300) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_300).overflow = false
    rw [c2p300_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_300) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_300).overflow = false
    rw [c2p300_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_300) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_300).overflow = false
    rw [c2p300_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_300) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_300).overflow = false
    rw [c2p300_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_300) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_300).overflow = false
    rw [c2p300_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_300) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_300).overflow = false
    rw [c2p300_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_300) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_300).overflow = false
    rw [c2p300_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_300) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_300).overflow = false
    rw [c2p300_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 301. -/
def start_2_301 : Level := canon clock2 301

checkpoints c2p301 := sched2 from start_2_301

theorem period_2_301 : Period clock2 301 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_301 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p301_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_301) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_301).overflow = false
    rw [c2p301_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_301) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_301).overflow = false
    rw [c2p301_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_301) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_301).overflow = false
    rw [c2p301_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_301) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_301).overflow = false
    rw [c2p301_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_301) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_301).overflow = false
    rw [c2p301_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_301) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_301).overflow = false
    rw [c2p301_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_301) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_301).overflow = false
    rw [c2p301_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_301) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_301).overflow = false
    rw [c2p301_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_301) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_301).overflow = false
    rw [c2p301_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_301) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_301).overflow = false
    rw [c2p301_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_301) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_301).overflow = false
    rw [c2p301_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_301) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_301).overflow = false
    rw [c2p301_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_301) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_301).overflow = false
    rw [c2p301_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_301) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_301).overflow = false
    rw [c2p301_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_301) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_301).overflow = false
    rw [c2p301_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_301) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_301).overflow = false
    rw [c2p301_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_301) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_301).overflow = false
    rw [c2p301_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_301) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_301).overflow = false
    rw [c2p301_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_301) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_301).overflow = false
    rw [c2p301_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 302. -/
def start_2_302 : Level := canon clock2 302

checkpoints c2p302 := sched2 from start_2_302

theorem period_2_302 : Period clock2 302 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_302 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p302_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_302) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_302).overflow = false
    rw [c2p302_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_302) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_302).overflow = false
    rw [c2p302_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_302) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_302).overflow = false
    rw [c2p302_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_302) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_302).overflow = false
    rw [c2p302_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_302) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_302).overflow = false
    rw [c2p302_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_302) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_302).overflow = false
    rw [c2p302_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_302) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_302).overflow = false
    rw [c2p302_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_302) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_302).overflow = false
    rw [c2p302_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_302) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_302).overflow = false
    rw [c2p302_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_302) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_302).overflow = false
    rw [c2p302_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_302) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_302).overflow = false
    rw [c2p302_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_302) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_302).overflow = false
    rw [c2p302_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_302) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_302).overflow = false
    rw [c2p302_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_302) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_302).overflow = false
    rw [c2p302_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_302) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_302).overflow = false
    rw [c2p302_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_302) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_302).overflow = false
    rw [c2p302_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_302) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_302).overflow = false
    rw [c2p302_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_302) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_302).overflow = false
    rw [c2p302_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_302) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_302).overflow = false
    rw [c2p302_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 303. -/
def start_2_303 : Level := canon clock2 303

checkpoints c2p303 := sched2 from start_2_303

theorem period_2_303 : Period clock2 303 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_303 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p303_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_303) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_303).overflow = false
    rw [c2p303_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_303) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_303).overflow = false
    rw [c2p303_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_303) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_303).overflow = false
    rw [c2p303_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_303) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_303).overflow = false
    rw [c2p303_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_303) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_303).overflow = false
    rw [c2p303_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_303) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_303).overflow = false
    rw [c2p303_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_303) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_303).overflow = false
    rw [c2p303_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_303) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_303).overflow = false
    rw [c2p303_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_303) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_303).overflow = false
    rw [c2p303_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_303) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_303).overflow = false
    rw [c2p303_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_303) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_303).overflow = false
    rw [c2p303_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_303) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_303).overflow = false
    rw [c2p303_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_303) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_303).overflow = false
    rw [c2p303_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_303) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_303).overflow = false
    rw [c2p303_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_303) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_303).overflow = false
    rw [c2p303_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_303) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_303).overflow = false
    rw [c2p303_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_303) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_303).overflow = false
    rw [c2p303_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_303) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_303).overflow = false
    rw [c2p303_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_303) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_303).overflow = false
    rw [c2p303_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 304. -/
def start_2_304 : Level := canon clock2 304

checkpoints c2p304 := sched2 from start_2_304

theorem period_2_304 : Period clock2 304 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_304 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p304_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_304) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_304).overflow = false
    rw [c2p304_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_304) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_304).overflow = false
    rw [c2p304_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_304) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_304).overflow = false
    rw [c2p304_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_304) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_304).overflow = false
    rw [c2p304_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_304) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_304).overflow = false
    rw [c2p304_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_304) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_304).overflow = false
    rw [c2p304_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_304) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_304).overflow = false
    rw [c2p304_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_304) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_304).overflow = false
    rw [c2p304_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_304) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_304).overflow = false
    rw [c2p304_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_304) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_304).overflow = false
    rw [c2p304_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_304) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_304).overflow = false
    rw [c2p304_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_304) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_304).overflow = false
    rw [c2p304_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_304) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_304).overflow = false
    rw [c2p304_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_304) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_304).overflow = false
    rw [c2p304_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_304) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_304).overflow = false
    rw [c2p304_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_304) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_304).overflow = false
    rw [c2p304_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_304) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_304).overflow = false
    rw [c2p304_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_304) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_304).overflow = false
    rw [c2p304_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_304) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_304).overflow = false
    rw [c2p304_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 305. -/
def start_2_305 : Level := canon clock2 305

checkpoints c2p305 := sched2 from start_2_305

theorem period_2_305 : Period clock2 305 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_305 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p305_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_305) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_305).overflow = false
    rw [c2p305_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_305) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_305).overflow = false
    rw [c2p305_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_305) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_305).overflow = false
    rw [c2p305_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_305) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_305).overflow = false
    rw [c2p305_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_305) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_305).overflow = false
    rw [c2p305_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_305) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_305).overflow = false
    rw [c2p305_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_305) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_305).overflow = false
    rw [c2p305_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_305) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_305).overflow = false
    rw [c2p305_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_305) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_305).overflow = false
    rw [c2p305_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_305) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_305).overflow = false
    rw [c2p305_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_305) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_305).overflow = false
    rw [c2p305_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_305) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_305).overflow = false
    rw [c2p305_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_305) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_305).overflow = false
    rw [c2p305_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_305) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_305).overflow = false
    rw [c2p305_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_305) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_305).overflow = false
    rw [c2p305_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_305) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_305).overflow = false
    rw [c2p305_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_305) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_305).overflow = false
    rw [c2p305_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_305) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_305).overflow = false
    rw [c2p305_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_305) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_305).overflow = false
    rw [c2p305_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 306. -/
def start_2_306 : Level := canon clock2 306

checkpoints c2p306 := sched2 from start_2_306

theorem period_2_306 : Period clock2 306 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_306 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p306_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_306) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_306).overflow = false
    rw [c2p306_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_306) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_306).overflow = false
    rw [c2p306_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_306) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_306).overflow = false
    rw [c2p306_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_306) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_306).overflow = false
    rw [c2p306_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_306) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_306).overflow = false
    rw [c2p306_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_306) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_306).overflow = false
    rw [c2p306_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_306) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_306).overflow = false
    rw [c2p306_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_306) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_306).overflow = false
    rw [c2p306_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_306) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_306).overflow = false
    rw [c2p306_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_306) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_306).overflow = false
    rw [c2p306_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_306) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_306).overflow = false
    rw [c2p306_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_306) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_306).overflow = false
    rw [c2p306_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_306) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_306).overflow = false
    rw [c2p306_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_306) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_306).overflow = false
    rw [c2p306_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_306) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_306).overflow = false
    rw [c2p306_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_306) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_306).overflow = false
    rw [c2p306_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_306) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_306).overflow = false
    rw [c2p306_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_306) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_306).overflow = false
    rw [c2p306_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_306) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_306).overflow = false
    rw [c2p306_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 307. -/
def start_2_307 : Level := canon clock2 307

checkpoints c2p307 := sched2 from start_2_307

theorem period_2_307 : Period clock2 307 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_307 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p307_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_307) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_307).overflow = false
    rw [c2p307_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_307) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_307).overflow = false
    rw [c2p307_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_307) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_307).overflow = false
    rw [c2p307_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_307) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_307).overflow = false
    rw [c2p307_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_307) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_307).overflow = false
    rw [c2p307_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_307) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_307).overflow = false
    rw [c2p307_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_307) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_307).overflow = false
    rw [c2p307_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_307) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_307).overflow = false
    rw [c2p307_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_307) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_307).overflow = false
    rw [c2p307_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_307) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_307).overflow = false
    rw [c2p307_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_307) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_307).overflow = false
    rw [c2p307_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_307) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_307).overflow = false
    rw [c2p307_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_307) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_307).overflow = false
    rw [c2p307_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_307) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_307).overflow = false
    rw [c2p307_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_307) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_307).overflow = false
    rw [c2p307_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_307) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_307).overflow = false
    rw [c2p307_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_307) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_307).overflow = false
    rw [c2p307_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_307) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_307).overflow = false
    rw [c2p307_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_307) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_307).overflow = false
    rw [c2p307_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 308. -/
def start_2_308 : Level := canon clock2 308

checkpoints c2p308 := sched2 from start_2_308

theorem period_2_308 : Period clock2 308 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_308 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p308_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_308) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_308).overflow = false
    rw [c2p308_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_308) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_308).overflow = false
    rw [c2p308_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_308) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_308).overflow = false
    rw [c2p308_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_308) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_308).overflow = false
    rw [c2p308_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_308) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_308).overflow = false
    rw [c2p308_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_308) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_308).overflow = false
    rw [c2p308_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_308) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_308).overflow = false
    rw [c2p308_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_308) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_308).overflow = false
    rw [c2p308_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_308) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_308).overflow = false
    rw [c2p308_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_308) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_308).overflow = false
    rw [c2p308_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_308) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_308).overflow = false
    rw [c2p308_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_308) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_308).overflow = false
    rw [c2p308_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_308) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_308).overflow = false
    rw [c2p308_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_308) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_308).overflow = false
    rw [c2p308_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_308) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_308).overflow = false
    rw [c2p308_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_308) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_308).overflow = false
    rw [c2p308_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_308) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_308).overflow = false
    rw [c2p308_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_308) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_308).overflow = false
    rw [c2p308_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_308) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_308).overflow = false
    rw [c2p308_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 309. -/
def start_2_309 : Level := canon clock2 309

checkpoints c2p309 := sched2 from start_2_309

theorem period_2_309 : Period clock2 309 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_309 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p309_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_309) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_309).overflow = false
    rw [c2p309_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_309) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_309).overflow = false
    rw [c2p309_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_309) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_309).overflow = false
    rw [c2p309_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_309) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_309).overflow = false
    rw [c2p309_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_309) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_309).overflow = false
    rw [c2p309_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_309) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_309).overflow = false
    rw [c2p309_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_309) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_309).overflow = false
    rw [c2p309_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_309) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_309).overflow = false
    rw [c2p309_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_309) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_309).overflow = false
    rw [c2p309_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_309) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_309).overflow = false
    rw [c2p309_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_309) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_309).overflow = false
    rw [c2p309_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_309) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_309).overflow = false
    rw [c2p309_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_309) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_309).overflow = false
    rw [c2p309_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_309) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_309).overflow = false
    rw [c2p309_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_309) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_309).overflow = false
    rw [c2p309_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_309) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_309).overflow = false
    rw [c2p309_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_309) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_309).overflow = false
    rw [c2p309_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_309) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_309).overflow = false
    rw [c2p309_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_309) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_309).overflow = false
    rw [c2p309_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 310. -/
def start_2_310 : Level := canon clock2 310

checkpoints c2p310 := sched2 from start_2_310

theorem period_2_310 : Period clock2 310 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_310 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p310_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_310) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_310).overflow = false
    rw [c2p310_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_310) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_310).overflow = false
    rw [c2p310_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_310) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_310).overflow = false
    rw [c2p310_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_310) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_310).overflow = false
    rw [c2p310_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_310) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_310).overflow = false
    rw [c2p310_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_310) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_310).overflow = false
    rw [c2p310_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_310) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_310).overflow = false
    rw [c2p310_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_310) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_310).overflow = false
    rw [c2p310_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_310) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_310).overflow = false
    rw [c2p310_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_310) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_310).overflow = false
    rw [c2p310_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_310) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_310).overflow = false
    rw [c2p310_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_310) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_310).overflow = false
    rw [c2p310_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_310) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_310).overflow = false
    rw [c2p310_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_310) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_310).overflow = false
    rw [c2p310_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_310) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_310).overflow = false
    rw [c2p310_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_310) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_310).overflow = false
    rw [c2p310_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_310) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_310).overflow = false
    rw [c2p310_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_310) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_310).overflow = false
    rw [c2p310_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_310) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_310).overflow = false
    rw [c2p310_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 311. -/
def start_2_311 : Level := canon clock2 311

checkpoints c2p311 := sched2 from start_2_311

theorem period_2_311 : Period clock2 311 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_311 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p311_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_311) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_311).overflow = false
    rw [c2p311_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_311) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_311).overflow = false
    rw [c2p311_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_311) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_311).overflow = false
    rw [c2p311_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_311) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_311).overflow = false
    rw [c2p311_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_311) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_311).overflow = false
    rw [c2p311_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_311) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_311).overflow = false
    rw [c2p311_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_311) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_311).overflow = false
    rw [c2p311_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_311) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_311).overflow = false
    rw [c2p311_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_311) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_311).overflow = false
    rw [c2p311_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_311) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_311).overflow = false
    rw [c2p311_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_311) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_311).overflow = false
    rw [c2p311_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_311) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_311).overflow = false
    rw [c2p311_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_311) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_311).overflow = false
    rw [c2p311_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_311) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_311).overflow = false
    rw [c2p311_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_311) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_311).overflow = false
    rw [c2p311_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_311) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_311).overflow = false
    rw [c2p311_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_311) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_311).overflow = false
    rw [c2p311_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_311) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_311).overflow = false
    rw [c2p311_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_311) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_311).overflow = false
    rw [c2p311_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 312. -/
def start_2_312 : Level := canon clock2 312

checkpoints c2p312 := sched2 from start_2_312

theorem period_2_312 : Period clock2 312 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_312 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p312_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_312) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_312).overflow = false
    rw [c2p312_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_312) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_312).overflow = false
    rw [c2p312_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_312) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_312).overflow = false
    rw [c2p312_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_312) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_312).overflow = false
    rw [c2p312_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_312) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_312).overflow = false
    rw [c2p312_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_312) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_312).overflow = false
    rw [c2p312_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_312) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_312).overflow = false
    rw [c2p312_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_312) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_312).overflow = false
    rw [c2p312_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_312) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_312).overflow = false
    rw [c2p312_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_312) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_312).overflow = false
    rw [c2p312_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_312) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_312).overflow = false
    rw [c2p312_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_312) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_312).overflow = false
    rw [c2p312_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_312) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_312).overflow = false
    rw [c2p312_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_312) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_312).overflow = false
    rw [c2p312_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_312) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_312).overflow = false
    rw [c2p312_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_312) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_312).overflow = false
    rw [c2p312_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_312) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_312).overflow = false
    rw [c2p312_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_312) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_312).overflow = false
    rw [c2p312_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_312) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_312).overflow = false
    rw [c2p312_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 313. -/
def start_2_313 : Level := canon clock2 313

checkpoints c2p313 := sched2 from start_2_313

theorem period_2_313 : Period clock2 313 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_313 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p313_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_313) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_313).overflow = false
    rw [c2p313_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_313) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_313).overflow = false
    rw [c2p313_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_313) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_313).overflow = false
    rw [c2p313_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_313) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_313).overflow = false
    rw [c2p313_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_313) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_313).overflow = false
    rw [c2p313_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_313) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_313).overflow = false
    rw [c2p313_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_313) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_313).overflow = false
    rw [c2p313_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_313) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_313).overflow = false
    rw [c2p313_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_313) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_313).overflow = false
    rw [c2p313_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_313) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_313).overflow = false
    rw [c2p313_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_313) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_313).overflow = false
    rw [c2p313_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_313) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_313).overflow = false
    rw [c2p313_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_313) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_313).overflow = false
    rw [c2p313_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_313) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_313).overflow = false
    rw [c2p313_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_313) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_313).overflow = false
    rw [c2p313_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_313) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_313).overflow = false
    rw [c2p313_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_313) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_313).overflow = false
    rw [c2p313_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_313) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_313).overflow = false
    rw [c2p313_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_313) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_313).overflow = false
    rw [c2p313_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 314. -/
def start_2_314 : Level := canon clock2 314

checkpoints c2p314 := sched2 from start_2_314

theorem period_2_314 : Period clock2 314 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_314 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p314_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_314) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_314).overflow = false
    rw [c2p314_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_314) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_314).overflow = false
    rw [c2p314_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_314) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_314).overflow = false
    rw [c2p314_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_314) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_314).overflow = false
    rw [c2p314_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_314) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_314).overflow = false
    rw [c2p314_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_314) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_314).overflow = false
    rw [c2p314_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_314) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_314).overflow = false
    rw [c2p314_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_314) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_314).overflow = false
    rw [c2p314_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_314) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_314).overflow = false
    rw [c2p314_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_314) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_314).overflow = false
    rw [c2p314_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_314) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_314).overflow = false
    rw [c2p314_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_314) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_314).overflow = false
    rw [c2p314_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_314) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_314).overflow = false
    rw [c2p314_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_314) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_314).overflow = false
    rw [c2p314_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_314) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_314).overflow = false
    rw [c2p314_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_314) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_314).overflow = false
    rw [c2p314_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_314) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_314).overflow = false
    rw [c2p314_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_314) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_314).overflow = false
    rw [c2p314_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_314) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_314).overflow = false
    rw [c2p314_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 315. -/
def start_2_315 : Level := canon clock2 315

checkpoints c2p315 := sched2 from start_2_315

theorem period_2_315 : Period clock2 315 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_315 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p315_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_315) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_315).overflow = false
    rw [c2p315_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_315) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_315).overflow = false
    rw [c2p315_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_315) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_315).overflow = false
    rw [c2p315_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_315) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_315).overflow = false
    rw [c2p315_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_315) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_315).overflow = false
    rw [c2p315_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_315) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_315).overflow = false
    rw [c2p315_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_315) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_315).overflow = false
    rw [c2p315_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_315) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_315).overflow = false
    rw [c2p315_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_315) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_315).overflow = false
    rw [c2p315_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_315) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_315).overflow = false
    rw [c2p315_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_315) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_315).overflow = false
    rw [c2p315_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_315) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_315).overflow = false
    rw [c2p315_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_315) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_315).overflow = false
    rw [c2p315_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_315) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_315).overflow = false
    rw [c2p315_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_315) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_315).overflow = false
    rw [c2p315_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_315) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_315).overflow = false
    rw [c2p315_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_315) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_315).overflow = false
    rw [c2p315_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_315) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_315).overflow = false
    rw [c2p315_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_315) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_315).overflow = false
    rw [c2p315_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 316. -/
def start_2_316 : Level := canon clock2 316

checkpoints c2p316 := sched2 from start_2_316

theorem period_2_316 : Period clock2 316 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_316 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p316_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_316) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_316).overflow = false
    rw [c2p316_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_316) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_316).overflow = false
    rw [c2p316_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_316) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_316).overflow = false
    rw [c2p316_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_316) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_316).overflow = false
    rw [c2p316_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_316) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_316).overflow = false
    rw [c2p316_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_316) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_316).overflow = false
    rw [c2p316_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_316) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_316).overflow = false
    rw [c2p316_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_316) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_316).overflow = false
    rw [c2p316_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_316) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_316).overflow = false
    rw [c2p316_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_316) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_316).overflow = false
    rw [c2p316_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_316) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_316).overflow = false
    rw [c2p316_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_316) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_316).overflow = false
    rw [c2p316_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_316) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_316).overflow = false
    rw [c2p316_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_316) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_316).overflow = false
    rw [c2p316_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_316) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_316).overflow = false
    rw [c2p316_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_316) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_316).overflow = false
    rw [c2p316_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_316) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_316).overflow = false
    rw [c2p316_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_316) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_316).overflow = false
    rw [c2p316_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_316) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_316).overflow = false
    rw [c2p316_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 317. -/
def start_2_317 : Level := canon clock2 317

checkpoints c2p317 := sched2 from start_2_317

theorem period_2_317 : Period clock2 317 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_317 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p317_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_317) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_317).overflow = false
    rw [c2p317_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_317) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_317).overflow = false
    rw [c2p317_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_317) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_317).overflow = false
    rw [c2p317_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_317) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_317).overflow = false
    rw [c2p317_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_317) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_317).overflow = false
    rw [c2p317_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_317) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_317).overflow = false
    rw [c2p317_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_317) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_317).overflow = false
    rw [c2p317_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_317) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_317).overflow = false
    rw [c2p317_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_317) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_317).overflow = false
    rw [c2p317_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_317) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_317).overflow = false
    rw [c2p317_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_317) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_317).overflow = false
    rw [c2p317_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_317) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_317).overflow = false
    rw [c2p317_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_317) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_317).overflow = false
    rw [c2p317_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_317) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_317).overflow = false
    rw [c2p317_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_317) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_317).overflow = false
    rw [c2p317_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_317) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_317).overflow = false
    rw [c2p317_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_317) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_317).overflow = false
    rw [c2p317_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_317) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_317).overflow = false
    rw [c2p317_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_317) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_317).overflow = false
    rw [c2p317_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 318. -/
def start_2_318 : Level := canon clock2 318

checkpoints c2p318 := sched2 from start_2_318

theorem period_2_318 : Period clock2 318 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_318 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p318_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_318) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_318).overflow = false
    rw [c2p318_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_318) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_318).overflow = false
    rw [c2p318_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_318) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_318).overflow = false
    rw [c2p318_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_318) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_318).overflow = false
    rw [c2p318_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_318) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_318).overflow = false
    rw [c2p318_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_318) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_318).overflow = false
    rw [c2p318_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_318) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_318).overflow = false
    rw [c2p318_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_318) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_318).overflow = false
    rw [c2p318_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_318) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_318).overflow = false
    rw [c2p318_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_318) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_318).overflow = false
    rw [c2p318_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_318) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_318).overflow = false
    rw [c2p318_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_318) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_318).overflow = false
    rw [c2p318_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_318) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_318).overflow = false
    rw [c2p318_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_318) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_318).overflow = false
    rw [c2p318_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_318) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_318).overflow = false
    rw [c2p318_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_318) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_318).overflow = false
    rw [c2p318_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_318) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_318).overflow = false
    rw [c2p318_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_318) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_318).overflow = false
    rw [c2p318_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_318) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_318).overflow = false
    rw [c2p318_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 319. -/
def start_2_319 : Level := canon clock2 319

checkpoints c2p319 := sched2 from start_2_319

theorem period_2_319 : Period clock2 319 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_319 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p319_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_319) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_319).overflow = false
    rw [c2p319_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_319) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_319).overflow = false
    rw [c2p319_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_319) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_319).overflow = false
    rw [c2p319_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_319) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_319).overflow = false
    rw [c2p319_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_319) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_319).overflow = false
    rw [c2p319_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_319) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_319).overflow = false
    rw [c2p319_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_319) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_319).overflow = false
    rw [c2p319_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_319) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_319).overflow = false
    rw [c2p319_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_319) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_319).overflow = false
    rw [c2p319_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_319) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_319).overflow = false
    rw [c2p319_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_319) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_319).overflow = false
    rw [c2p319_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_319) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_319).overflow = false
    rw [c2p319_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_319) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_319).overflow = false
    rw [c2p319_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_319) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_319).overflow = false
    rw [c2p319_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_319) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_319).overflow = false
    rw [c2p319_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_319) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_319).overflow = false
    rw [c2p319_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_319) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_319).overflow = false
    rw [c2p319_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_319) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_319).overflow = false
    rw [c2p319_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_319) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_319).overflow = false
    rw [c2p319_run_19]
    circuit_decide

theorem periods_2_300 (j : ℕ) (h1 : 300 ≤ j) (h2 : j < 320) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_300, period_2_301, period_2_302, period_2_303, period_2_304, period_2_305,
    period_2_306, period_2_307, period_2_308, period_2_309, period_2_310, period_2_311,
    period_2_312, period_2_313, period_2_314, period_2_315, period_2_316, period_2_317,
    period_2_318, period_2_319]

assert_standard_axioms periods_2_300

end Redstone.Exhaustive.HopperClock
