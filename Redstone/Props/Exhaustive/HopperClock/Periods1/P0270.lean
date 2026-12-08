import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `270 ≤ j < 300` (`periods_1_270`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 270. -/
def start_1_270 : Level := canon clock1 270

checkpoints c1p270 := sched1 from start_1_270

theorem period_1_270 : Period clock1 270 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_270 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p270_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_270) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_270).overflow = false
    rw [c1p270_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_270) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_270).overflow = false
    rw [c1p270_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_270) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_270).overflow = false
    rw [c1p270_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_270) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_270).overflow = false
    rw [c1p270_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_270) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_270).overflow = false
    rw [c1p270_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_270) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_270).overflow = false
    rw [c1p270_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_270) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_270).overflow = false
    rw [c1p270_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_270) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_270).overflow = false
    rw [c1p270_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_270) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_270).overflow = false
    rw [c1p270_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_270) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_270).overflow = false
    rw [c1p270_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_270) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_270).overflow = false
    rw [c1p270_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_270) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_270).overflow = false
    rw [c1p270_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_270) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_270).overflow = false
    rw [c1p270_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 271. -/
def start_1_271 : Level := canon clock1 271

checkpoints c1p271 := sched1 from start_1_271

theorem period_1_271 : Period clock1 271 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_271 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p271_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_271) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_271).overflow = false
    rw [c1p271_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_271) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_271).overflow = false
    rw [c1p271_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_271) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_271).overflow = false
    rw [c1p271_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_271) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_271).overflow = false
    rw [c1p271_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_271) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_271).overflow = false
    rw [c1p271_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_271) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_271).overflow = false
    rw [c1p271_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_271) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_271).overflow = false
    rw [c1p271_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_271) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_271).overflow = false
    rw [c1p271_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_271) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_271).overflow = false
    rw [c1p271_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_271) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_271).overflow = false
    rw [c1p271_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_271) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_271).overflow = false
    rw [c1p271_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_271) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_271).overflow = false
    rw [c1p271_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_271) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_271).overflow = false
    rw [c1p271_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 272. -/
def start_1_272 : Level := canon clock1 272

checkpoints c1p272 := sched1 from start_1_272

theorem period_1_272 : Period clock1 272 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_272 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p272_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_272) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_272).overflow = false
    rw [c1p272_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_272) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_272).overflow = false
    rw [c1p272_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_272) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_272).overflow = false
    rw [c1p272_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_272) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_272).overflow = false
    rw [c1p272_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_272) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_272).overflow = false
    rw [c1p272_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_272) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_272).overflow = false
    rw [c1p272_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_272) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_272).overflow = false
    rw [c1p272_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_272) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_272).overflow = false
    rw [c1p272_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_272) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_272).overflow = false
    rw [c1p272_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_272) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_272).overflow = false
    rw [c1p272_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_272) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_272).overflow = false
    rw [c1p272_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_272) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_272).overflow = false
    rw [c1p272_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_272) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_272).overflow = false
    rw [c1p272_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 273. -/
def start_1_273 : Level := canon clock1 273

checkpoints c1p273 := sched1 from start_1_273

theorem period_1_273 : Period clock1 273 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_273 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p273_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_273) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_273).overflow = false
    rw [c1p273_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_273) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_273).overflow = false
    rw [c1p273_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_273) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_273).overflow = false
    rw [c1p273_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_273) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_273).overflow = false
    rw [c1p273_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_273) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_273).overflow = false
    rw [c1p273_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_273) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_273).overflow = false
    rw [c1p273_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_273) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_273).overflow = false
    rw [c1p273_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_273) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_273).overflow = false
    rw [c1p273_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_273) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_273).overflow = false
    rw [c1p273_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_273) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_273).overflow = false
    rw [c1p273_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_273) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_273).overflow = false
    rw [c1p273_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_273) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_273).overflow = false
    rw [c1p273_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_273) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_273).overflow = false
    rw [c1p273_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 274. -/
def start_1_274 : Level := canon clock1 274

checkpoints c1p274 := sched1 from start_1_274

theorem period_1_274 : Period clock1 274 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_274 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p274_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_274) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_274).overflow = false
    rw [c1p274_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_274) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_274).overflow = false
    rw [c1p274_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_274) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_274).overflow = false
    rw [c1p274_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_274) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_274).overflow = false
    rw [c1p274_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_274) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_274).overflow = false
    rw [c1p274_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_274) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_274).overflow = false
    rw [c1p274_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_274) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_274).overflow = false
    rw [c1p274_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_274) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_274).overflow = false
    rw [c1p274_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_274) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_274).overflow = false
    rw [c1p274_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_274) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_274).overflow = false
    rw [c1p274_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_274) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_274).overflow = false
    rw [c1p274_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_274) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_274).overflow = false
    rw [c1p274_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_274) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_274).overflow = false
    rw [c1p274_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 275. -/
def start_1_275 : Level := canon clock1 275

checkpoints c1p275 := sched1 from start_1_275

theorem period_1_275 : Period clock1 275 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_275 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p275_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_275) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_275).overflow = false
    rw [c1p275_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_275) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_275).overflow = false
    rw [c1p275_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_275) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_275).overflow = false
    rw [c1p275_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_275) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_275).overflow = false
    rw [c1p275_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_275) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_275).overflow = false
    rw [c1p275_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_275) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_275).overflow = false
    rw [c1p275_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_275) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_275).overflow = false
    rw [c1p275_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_275) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_275).overflow = false
    rw [c1p275_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_275) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_275).overflow = false
    rw [c1p275_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_275) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_275).overflow = false
    rw [c1p275_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_275) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_275).overflow = false
    rw [c1p275_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_275) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_275).overflow = false
    rw [c1p275_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_275) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_275).overflow = false
    rw [c1p275_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 276. -/
def start_1_276 : Level := canon clock1 276

checkpoints c1p276 := sched1 from start_1_276

theorem period_1_276 : Period clock1 276 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_276 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p276_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_276) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_276).overflow = false
    rw [c1p276_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_276) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_276).overflow = false
    rw [c1p276_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_276) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_276).overflow = false
    rw [c1p276_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_276) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_276).overflow = false
    rw [c1p276_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_276) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_276).overflow = false
    rw [c1p276_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_276) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_276).overflow = false
    rw [c1p276_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_276) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_276).overflow = false
    rw [c1p276_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_276) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_276).overflow = false
    rw [c1p276_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_276) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_276).overflow = false
    rw [c1p276_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_276) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_276).overflow = false
    rw [c1p276_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_276) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_276).overflow = false
    rw [c1p276_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_276) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_276).overflow = false
    rw [c1p276_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_276) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_276).overflow = false
    rw [c1p276_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 277. -/
def start_1_277 : Level := canon clock1 277

checkpoints c1p277 := sched1 from start_1_277

theorem period_1_277 : Period clock1 277 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_277 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p277_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_277) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_277).overflow = false
    rw [c1p277_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_277) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_277).overflow = false
    rw [c1p277_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_277) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_277).overflow = false
    rw [c1p277_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_277) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_277).overflow = false
    rw [c1p277_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_277) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_277).overflow = false
    rw [c1p277_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_277) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_277).overflow = false
    rw [c1p277_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_277) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_277).overflow = false
    rw [c1p277_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_277) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_277).overflow = false
    rw [c1p277_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_277) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_277).overflow = false
    rw [c1p277_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_277) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_277).overflow = false
    rw [c1p277_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_277) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_277).overflow = false
    rw [c1p277_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_277) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_277).overflow = false
    rw [c1p277_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_277) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_277).overflow = false
    rw [c1p277_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 278. -/
def start_1_278 : Level := canon clock1 278

checkpoints c1p278 := sched1 from start_1_278

theorem period_1_278 : Period clock1 278 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_278 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p278_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_278) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_278).overflow = false
    rw [c1p278_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_278) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_278).overflow = false
    rw [c1p278_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_278) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_278).overflow = false
    rw [c1p278_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_278) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_278).overflow = false
    rw [c1p278_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_278) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_278).overflow = false
    rw [c1p278_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_278) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_278).overflow = false
    rw [c1p278_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_278) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_278).overflow = false
    rw [c1p278_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_278) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_278).overflow = false
    rw [c1p278_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_278) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_278).overflow = false
    rw [c1p278_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_278) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_278).overflow = false
    rw [c1p278_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_278) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_278).overflow = false
    rw [c1p278_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_278) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_278).overflow = false
    rw [c1p278_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_278) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_278).overflow = false
    rw [c1p278_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 279. -/
def start_1_279 : Level := canon clock1 279

checkpoints c1p279 := sched1 from start_1_279

theorem period_1_279 : Period clock1 279 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_279 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p279_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_279) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_279).overflow = false
    rw [c1p279_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_279) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_279).overflow = false
    rw [c1p279_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_279) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_279).overflow = false
    rw [c1p279_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_279) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_279).overflow = false
    rw [c1p279_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_279) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_279).overflow = false
    rw [c1p279_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_279) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_279).overflow = false
    rw [c1p279_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_279) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_279).overflow = false
    rw [c1p279_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_279) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_279).overflow = false
    rw [c1p279_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_279) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_279).overflow = false
    rw [c1p279_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_279) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_279).overflow = false
    rw [c1p279_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_279) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_279).overflow = false
    rw [c1p279_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_279) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_279).overflow = false
    rw [c1p279_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_279) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_279).overflow = false
    rw [c1p279_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 280. -/
def start_1_280 : Level := canon clock1 280

checkpoints c1p280 := sched1 from start_1_280

theorem period_1_280 : Period clock1 280 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_280 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p280_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_280) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_280).overflow = false
    rw [c1p280_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_280) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_280).overflow = false
    rw [c1p280_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_280) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_280).overflow = false
    rw [c1p280_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_280) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_280).overflow = false
    rw [c1p280_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_280) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_280).overflow = false
    rw [c1p280_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_280) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_280).overflow = false
    rw [c1p280_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_280) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_280).overflow = false
    rw [c1p280_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_280) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_280).overflow = false
    rw [c1p280_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_280) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_280).overflow = false
    rw [c1p280_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_280) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_280).overflow = false
    rw [c1p280_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_280) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_280).overflow = false
    rw [c1p280_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_280) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_280).overflow = false
    rw [c1p280_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_280) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_280).overflow = false
    rw [c1p280_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 281. -/
def start_1_281 : Level := canon clock1 281

checkpoints c1p281 := sched1 from start_1_281

theorem period_1_281 : Period clock1 281 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_281 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p281_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_281) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_281).overflow = false
    rw [c1p281_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_281) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_281).overflow = false
    rw [c1p281_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_281) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_281).overflow = false
    rw [c1p281_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_281) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_281).overflow = false
    rw [c1p281_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_281) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_281).overflow = false
    rw [c1p281_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_281) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_281).overflow = false
    rw [c1p281_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_281) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_281).overflow = false
    rw [c1p281_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_281) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_281).overflow = false
    rw [c1p281_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_281) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_281).overflow = false
    rw [c1p281_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_281) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_281).overflow = false
    rw [c1p281_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_281) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_281).overflow = false
    rw [c1p281_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_281) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_281).overflow = false
    rw [c1p281_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_281) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_281).overflow = false
    rw [c1p281_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 282. -/
def start_1_282 : Level := canon clock1 282

checkpoints c1p282 := sched1 from start_1_282

theorem period_1_282 : Period clock1 282 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_282 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p282_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_282) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_282).overflow = false
    rw [c1p282_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_282) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_282).overflow = false
    rw [c1p282_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_282) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_282).overflow = false
    rw [c1p282_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_282) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_282).overflow = false
    rw [c1p282_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_282) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_282).overflow = false
    rw [c1p282_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_282) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_282).overflow = false
    rw [c1p282_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_282) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_282).overflow = false
    rw [c1p282_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_282) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_282).overflow = false
    rw [c1p282_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_282) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_282).overflow = false
    rw [c1p282_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_282) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_282).overflow = false
    rw [c1p282_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_282) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_282).overflow = false
    rw [c1p282_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_282) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_282).overflow = false
    rw [c1p282_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_282) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_282).overflow = false
    rw [c1p282_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 283. -/
def start_1_283 : Level := canon clock1 283

checkpoints c1p283 := sched1 from start_1_283

theorem period_1_283 : Period clock1 283 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_283 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p283_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_283) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_283).overflow = false
    rw [c1p283_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_283) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_283).overflow = false
    rw [c1p283_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_283) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_283).overflow = false
    rw [c1p283_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_283) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_283).overflow = false
    rw [c1p283_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_283) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_283).overflow = false
    rw [c1p283_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_283) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_283).overflow = false
    rw [c1p283_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_283) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_283).overflow = false
    rw [c1p283_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_283) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_283).overflow = false
    rw [c1p283_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_283) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_283).overflow = false
    rw [c1p283_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_283) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_283).overflow = false
    rw [c1p283_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_283) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_283).overflow = false
    rw [c1p283_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_283) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_283).overflow = false
    rw [c1p283_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_283) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_283).overflow = false
    rw [c1p283_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 284. -/
def start_1_284 : Level := canon clock1 284

checkpoints c1p284 := sched1 from start_1_284

theorem period_1_284 : Period clock1 284 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_284 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p284_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_284) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_284).overflow = false
    rw [c1p284_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_284) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_284).overflow = false
    rw [c1p284_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_284) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_284).overflow = false
    rw [c1p284_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_284) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_284).overflow = false
    rw [c1p284_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_284) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_284).overflow = false
    rw [c1p284_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_284) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_284).overflow = false
    rw [c1p284_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_284) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_284).overflow = false
    rw [c1p284_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_284) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_284).overflow = false
    rw [c1p284_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_284) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_284).overflow = false
    rw [c1p284_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_284) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_284).overflow = false
    rw [c1p284_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_284) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_284).overflow = false
    rw [c1p284_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_284) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_284).overflow = false
    rw [c1p284_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_284) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_284).overflow = false
    rw [c1p284_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 285. -/
def start_1_285 : Level := canon clock1 285

checkpoints c1p285 := sched1 from start_1_285

theorem period_1_285 : Period clock1 285 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_285 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p285_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_285) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_285).overflow = false
    rw [c1p285_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_285) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_285).overflow = false
    rw [c1p285_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_285) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_285).overflow = false
    rw [c1p285_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_285) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_285).overflow = false
    rw [c1p285_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_285) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_285).overflow = false
    rw [c1p285_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_285) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_285).overflow = false
    rw [c1p285_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_285) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_285).overflow = false
    rw [c1p285_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_285) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_285).overflow = false
    rw [c1p285_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_285) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_285).overflow = false
    rw [c1p285_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_285) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_285).overflow = false
    rw [c1p285_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_285) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_285).overflow = false
    rw [c1p285_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_285) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_285).overflow = false
    rw [c1p285_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_285) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_285).overflow = false
    rw [c1p285_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 286. -/
def start_1_286 : Level := canon clock1 286

checkpoints c1p286 := sched1 from start_1_286

theorem period_1_286 : Period clock1 286 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_286 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p286_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_286) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_286).overflow = false
    rw [c1p286_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_286) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_286).overflow = false
    rw [c1p286_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_286) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_286).overflow = false
    rw [c1p286_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_286) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_286).overflow = false
    rw [c1p286_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_286) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_286).overflow = false
    rw [c1p286_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_286) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_286).overflow = false
    rw [c1p286_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_286) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_286).overflow = false
    rw [c1p286_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_286) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_286).overflow = false
    rw [c1p286_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_286) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_286).overflow = false
    rw [c1p286_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_286) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_286).overflow = false
    rw [c1p286_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_286) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_286).overflow = false
    rw [c1p286_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_286) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_286).overflow = false
    rw [c1p286_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_286) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_286).overflow = false
    rw [c1p286_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 287. -/
def start_1_287 : Level := canon clock1 287

checkpoints c1p287 := sched1 from start_1_287

theorem period_1_287 : Period clock1 287 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_287 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p287_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_287) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_287).overflow = false
    rw [c1p287_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_287) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_287).overflow = false
    rw [c1p287_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_287) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_287).overflow = false
    rw [c1p287_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_287) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_287).overflow = false
    rw [c1p287_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_287) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_287).overflow = false
    rw [c1p287_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_287) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_287).overflow = false
    rw [c1p287_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_287) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_287).overflow = false
    rw [c1p287_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_287) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_287).overflow = false
    rw [c1p287_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_287) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_287).overflow = false
    rw [c1p287_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_287) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_287).overflow = false
    rw [c1p287_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_287) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_287).overflow = false
    rw [c1p287_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_287) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_287).overflow = false
    rw [c1p287_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_287) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_287).overflow = false
    rw [c1p287_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 288. -/
def start_1_288 : Level := canon clock1 288

checkpoints c1p288 := sched1 from start_1_288

theorem period_1_288 : Period clock1 288 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_288 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p288_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_288) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_288).overflow = false
    rw [c1p288_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_288) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_288).overflow = false
    rw [c1p288_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_288) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_288).overflow = false
    rw [c1p288_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_288) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_288).overflow = false
    rw [c1p288_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_288) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_288).overflow = false
    rw [c1p288_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_288) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_288).overflow = false
    rw [c1p288_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_288) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_288).overflow = false
    rw [c1p288_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_288) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_288).overflow = false
    rw [c1p288_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_288) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_288).overflow = false
    rw [c1p288_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_288) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_288).overflow = false
    rw [c1p288_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_288) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_288).overflow = false
    rw [c1p288_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_288) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_288).overflow = false
    rw [c1p288_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_288) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_288).overflow = false
    rw [c1p288_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 289. -/
def start_1_289 : Level := canon clock1 289

checkpoints c1p289 := sched1 from start_1_289

theorem period_1_289 : Period clock1 289 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_289 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p289_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_289) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_289).overflow = false
    rw [c1p289_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_289) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_289).overflow = false
    rw [c1p289_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_289) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_289).overflow = false
    rw [c1p289_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_289) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_289).overflow = false
    rw [c1p289_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_289) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_289).overflow = false
    rw [c1p289_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_289) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_289).overflow = false
    rw [c1p289_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_289) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_289).overflow = false
    rw [c1p289_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_289) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_289).overflow = false
    rw [c1p289_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_289) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_289).overflow = false
    rw [c1p289_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_289) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_289).overflow = false
    rw [c1p289_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_289) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_289).overflow = false
    rw [c1p289_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_289) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_289).overflow = false
    rw [c1p289_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_289) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_289).overflow = false
    rw [c1p289_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 290. -/
def start_1_290 : Level := canon clock1 290

checkpoints c1p290 := sched1 from start_1_290

theorem period_1_290 : Period clock1 290 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_290 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p290_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_290) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_290).overflow = false
    rw [c1p290_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_290) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_290).overflow = false
    rw [c1p290_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_290) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_290).overflow = false
    rw [c1p290_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_290) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_290).overflow = false
    rw [c1p290_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_290) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_290).overflow = false
    rw [c1p290_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_290) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_290).overflow = false
    rw [c1p290_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_290) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_290).overflow = false
    rw [c1p290_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_290) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_290).overflow = false
    rw [c1p290_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_290) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_290).overflow = false
    rw [c1p290_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_290) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_290).overflow = false
    rw [c1p290_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_290) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_290).overflow = false
    rw [c1p290_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_290) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_290).overflow = false
    rw [c1p290_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_290) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_290).overflow = false
    rw [c1p290_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 291. -/
def start_1_291 : Level := canon clock1 291

checkpoints c1p291 := sched1 from start_1_291

theorem period_1_291 : Period clock1 291 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_291 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p291_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_291) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_291).overflow = false
    rw [c1p291_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_291) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_291).overflow = false
    rw [c1p291_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_291) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_291).overflow = false
    rw [c1p291_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_291) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_291).overflow = false
    rw [c1p291_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_291) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_291).overflow = false
    rw [c1p291_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_291) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_291).overflow = false
    rw [c1p291_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_291) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_291).overflow = false
    rw [c1p291_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_291) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_291).overflow = false
    rw [c1p291_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_291) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_291).overflow = false
    rw [c1p291_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_291) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_291).overflow = false
    rw [c1p291_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_291) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_291).overflow = false
    rw [c1p291_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_291) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_291).overflow = false
    rw [c1p291_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_291) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_291).overflow = false
    rw [c1p291_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 292. -/
def start_1_292 : Level := canon clock1 292

checkpoints c1p292 := sched1 from start_1_292

theorem period_1_292 : Period clock1 292 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_292 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p292_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_292) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_292).overflow = false
    rw [c1p292_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_292) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_292).overflow = false
    rw [c1p292_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_292) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_292).overflow = false
    rw [c1p292_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_292) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_292).overflow = false
    rw [c1p292_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_292) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_292).overflow = false
    rw [c1p292_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_292) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_292).overflow = false
    rw [c1p292_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_292) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_292).overflow = false
    rw [c1p292_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_292) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_292).overflow = false
    rw [c1p292_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_292) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_292).overflow = false
    rw [c1p292_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_292) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_292).overflow = false
    rw [c1p292_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_292) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_292).overflow = false
    rw [c1p292_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_292) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_292).overflow = false
    rw [c1p292_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_292) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_292).overflow = false
    rw [c1p292_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 293. -/
def start_1_293 : Level := canon clock1 293

checkpoints c1p293 := sched1 from start_1_293

theorem period_1_293 : Period clock1 293 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_293 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p293_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_293) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_293).overflow = false
    rw [c1p293_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_293) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_293).overflow = false
    rw [c1p293_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_293) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_293).overflow = false
    rw [c1p293_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_293) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_293).overflow = false
    rw [c1p293_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_293) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_293).overflow = false
    rw [c1p293_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_293) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_293).overflow = false
    rw [c1p293_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_293) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_293).overflow = false
    rw [c1p293_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_293) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_293).overflow = false
    rw [c1p293_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_293) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_293).overflow = false
    rw [c1p293_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_293) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_293).overflow = false
    rw [c1p293_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_293) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_293).overflow = false
    rw [c1p293_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_293) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_293).overflow = false
    rw [c1p293_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_293) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_293).overflow = false
    rw [c1p293_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 294. -/
def start_1_294 : Level := canon clock1 294

checkpoints c1p294 := sched1 from start_1_294

theorem period_1_294 : Period clock1 294 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_294 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p294_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_294) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_294).overflow = false
    rw [c1p294_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_294) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_294).overflow = false
    rw [c1p294_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_294) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_294).overflow = false
    rw [c1p294_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_294) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_294).overflow = false
    rw [c1p294_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_294) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_294).overflow = false
    rw [c1p294_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_294) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_294).overflow = false
    rw [c1p294_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_294) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_294).overflow = false
    rw [c1p294_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_294) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_294).overflow = false
    rw [c1p294_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_294) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_294).overflow = false
    rw [c1p294_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_294) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_294).overflow = false
    rw [c1p294_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_294) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_294).overflow = false
    rw [c1p294_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_294) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_294).overflow = false
    rw [c1p294_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_294) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_294).overflow = false
    rw [c1p294_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 295. -/
def start_1_295 : Level := canon clock1 295

checkpoints c1p295 := sched1 from start_1_295

theorem period_1_295 : Period clock1 295 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_295 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p295_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_295) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_295).overflow = false
    rw [c1p295_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_295) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_295).overflow = false
    rw [c1p295_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_295) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_295).overflow = false
    rw [c1p295_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_295) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_295).overflow = false
    rw [c1p295_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_295) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_295).overflow = false
    rw [c1p295_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_295) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_295).overflow = false
    rw [c1p295_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_295) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_295).overflow = false
    rw [c1p295_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_295) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_295).overflow = false
    rw [c1p295_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_295) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_295).overflow = false
    rw [c1p295_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_295) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_295).overflow = false
    rw [c1p295_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_295) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_295).overflow = false
    rw [c1p295_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_295) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_295).overflow = false
    rw [c1p295_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_295) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_295).overflow = false
    rw [c1p295_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 296. -/
def start_1_296 : Level := canon clock1 296

checkpoints c1p296 := sched1 from start_1_296

theorem period_1_296 : Period clock1 296 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_296 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p296_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_296) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_296).overflow = false
    rw [c1p296_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_296) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_296).overflow = false
    rw [c1p296_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_296) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_296).overflow = false
    rw [c1p296_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_296) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_296).overflow = false
    rw [c1p296_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_296) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_296).overflow = false
    rw [c1p296_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_296) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_296).overflow = false
    rw [c1p296_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_296) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_296).overflow = false
    rw [c1p296_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_296) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_296).overflow = false
    rw [c1p296_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_296) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_296).overflow = false
    rw [c1p296_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_296) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_296).overflow = false
    rw [c1p296_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_296) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_296).overflow = false
    rw [c1p296_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_296) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_296).overflow = false
    rw [c1p296_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_296) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_296).overflow = false
    rw [c1p296_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 297. -/
def start_1_297 : Level := canon clock1 297

checkpoints c1p297 := sched1 from start_1_297

theorem period_1_297 : Period clock1 297 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_297 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p297_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_297) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_297).overflow = false
    rw [c1p297_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_297) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_297).overflow = false
    rw [c1p297_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_297) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_297).overflow = false
    rw [c1p297_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_297) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_297).overflow = false
    rw [c1p297_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_297) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_297).overflow = false
    rw [c1p297_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_297) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_297).overflow = false
    rw [c1p297_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_297) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_297).overflow = false
    rw [c1p297_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_297) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_297).overflow = false
    rw [c1p297_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_297) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_297).overflow = false
    rw [c1p297_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_297) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_297).overflow = false
    rw [c1p297_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_297) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_297).overflow = false
    rw [c1p297_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_297) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_297).overflow = false
    rw [c1p297_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_297) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_297).overflow = false
    rw [c1p297_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 298. -/
def start_1_298 : Level := canon clock1 298

checkpoints c1p298 := sched1 from start_1_298

theorem period_1_298 : Period clock1 298 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_298 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p298_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_298) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_298).overflow = false
    rw [c1p298_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_298) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_298).overflow = false
    rw [c1p298_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_298) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_298).overflow = false
    rw [c1p298_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_298) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_298).overflow = false
    rw [c1p298_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_298) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_298).overflow = false
    rw [c1p298_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_298) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_298).overflow = false
    rw [c1p298_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_298) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_298).overflow = false
    rw [c1p298_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_298) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_298).overflow = false
    rw [c1p298_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_298) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_298).overflow = false
    rw [c1p298_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_298) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_298).overflow = false
    rw [c1p298_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_298) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_298).overflow = false
    rw [c1p298_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_298) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_298).overflow = false
    rw [c1p298_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_298) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_298).overflow = false
    rw [c1p298_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 299. -/
def start_1_299 : Level := canon clock1 299

checkpoints c1p299 := sched1 from start_1_299

theorem period_1_299 : Period clock1 299 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_299 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p299_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_299) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_299).overflow = false
    rw [c1p299_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_299) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_299).overflow = false
    rw [c1p299_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_299) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_299).overflow = false
    rw [c1p299_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_299) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_299).overflow = false
    rw [c1p299_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_299) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_299).overflow = false
    rw [c1p299_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_299) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_299).overflow = false
    rw [c1p299_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_299) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_299).overflow = false
    rw [c1p299_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_299) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_299).overflow = false
    rw [c1p299_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_299) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_299).overflow = false
    rw [c1p299_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_299) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_299).overflow = false
    rw [c1p299_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_299) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_299).overflow = false
    rw [c1p299_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_299) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_299).overflow = false
    rw [c1p299_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_299) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_299).overflow = false
    rw [c1p299_run_13]
    circuit_decide

theorem periods_1_270 (j : ℕ) (h1 : 270 ≤ j) (h2 : j < 300) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_270, period_1_271, period_1_272, period_1_273, period_1_274, period_1_275,
    period_1_276, period_1_277, period_1_278, period_1_279, period_1_280, period_1_281,
    period_1_282, period_1_283, period_1_284, period_1_285, period_1_286, period_1_287,
    period_1_288, period_1_289, period_1_290, period_1_291, period_1_292, period_1_293,
    period_1_294, period_1_295, period_1_296, period_1_297, period_1_298, period_1_299]

assert_standard_axioms periods_1_270

end Redstone.Exhaustive.HopperClock
