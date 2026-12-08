import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 2 items: the periods `420 ≤ j < 440` (`periods_2_420`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 2 items at the start of period 420. -/
def start_2_420 : Level := canon clock2 420

checkpoints c2p420 := sched2 from start_2_420

theorem period_2_420 : Period clock2 420 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_420 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p420_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_420) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_420).overflow = false
    rw [c2p420_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_420) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_420).overflow = false
    rw [c2p420_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_420) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_420).overflow = false
    rw [c2p420_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_420) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_420).overflow = false
    rw [c2p420_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_420) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_420).overflow = false
    rw [c2p420_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_420) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_420).overflow = false
    rw [c2p420_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_420) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_420).overflow = false
    rw [c2p420_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_420) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_420).overflow = false
    rw [c2p420_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_420) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_420).overflow = false
    rw [c2p420_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_420) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_420).overflow = false
    rw [c2p420_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_420) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_420).overflow = false
    rw [c2p420_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_420) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_420).overflow = false
    rw [c2p420_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_420) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_420).overflow = false
    rw [c2p420_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_420) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_420).overflow = false
    rw [c2p420_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_420) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_420).overflow = false
    rw [c2p420_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_420) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_420).overflow = false
    rw [c2p420_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_420) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_420).overflow = false
    rw [c2p420_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_420) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_420).overflow = false
    rw [c2p420_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_420) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_420).overflow = false
    rw [c2p420_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 421. -/
def start_2_421 : Level := canon clock2 421

checkpoints c2p421 := sched2 from start_2_421

theorem period_2_421 : Period clock2 421 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_421 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p421_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_421) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_421).overflow = false
    rw [c2p421_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_421) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_421).overflow = false
    rw [c2p421_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_421) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_421).overflow = false
    rw [c2p421_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_421) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_421).overflow = false
    rw [c2p421_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_421) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_421).overflow = false
    rw [c2p421_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_421) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_421).overflow = false
    rw [c2p421_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_421) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_421).overflow = false
    rw [c2p421_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_421) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_421).overflow = false
    rw [c2p421_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_421) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_421).overflow = false
    rw [c2p421_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_421) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_421).overflow = false
    rw [c2p421_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_421) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_421).overflow = false
    rw [c2p421_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_421) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_421).overflow = false
    rw [c2p421_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_421) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_421).overflow = false
    rw [c2p421_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_421) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_421).overflow = false
    rw [c2p421_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_421) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_421).overflow = false
    rw [c2p421_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_421) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_421).overflow = false
    rw [c2p421_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_421) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_421).overflow = false
    rw [c2p421_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_421) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_421).overflow = false
    rw [c2p421_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_421) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_421).overflow = false
    rw [c2p421_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 422. -/
def start_2_422 : Level := canon clock2 422

checkpoints c2p422 := sched2 from start_2_422

theorem period_2_422 : Period clock2 422 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_422 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p422_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_422) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_422).overflow = false
    rw [c2p422_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_422) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_422).overflow = false
    rw [c2p422_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_422) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_422).overflow = false
    rw [c2p422_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_422) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_422).overflow = false
    rw [c2p422_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_422) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_422).overflow = false
    rw [c2p422_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_422) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_422).overflow = false
    rw [c2p422_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_422) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_422).overflow = false
    rw [c2p422_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_422) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_422).overflow = false
    rw [c2p422_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_422) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_422).overflow = false
    rw [c2p422_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_422) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_422).overflow = false
    rw [c2p422_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_422) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_422).overflow = false
    rw [c2p422_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_422) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_422).overflow = false
    rw [c2p422_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_422) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_422).overflow = false
    rw [c2p422_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_422) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_422).overflow = false
    rw [c2p422_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_422) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_422).overflow = false
    rw [c2p422_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_422) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_422).overflow = false
    rw [c2p422_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_422) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_422).overflow = false
    rw [c2p422_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_422) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_422).overflow = false
    rw [c2p422_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_422) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_422).overflow = false
    rw [c2p422_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 423. -/
def start_2_423 : Level := canon clock2 423

checkpoints c2p423 := sched2 from start_2_423

theorem period_2_423 : Period clock2 423 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_423 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p423_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_423) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_423).overflow = false
    rw [c2p423_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_423) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_423).overflow = false
    rw [c2p423_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_423) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_423).overflow = false
    rw [c2p423_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_423) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_423).overflow = false
    rw [c2p423_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_423) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_423).overflow = false
    rw [c2p423_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_423) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_423).overflow = false
    rw [c2p423_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_423) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_423).overflow = false
    rw [c2p423_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_423) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_423).overflow = false
    rw [c2p423_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_423) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_423).overflow = false
    rw [c2p423_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_423) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_423).overflow = false
    rw [c2p423_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_423) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_423).overflow = false
    rw [c2p423_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_423) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_423).overflow = false
    rw [c2p423_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_423) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_423).overflow = false
    rw [c2p423_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_423) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_423).overflow = false
    rw [c2p423_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_423) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_423).overflow = false
    rw [c2p423_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_423) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_423).overflow = false
    rw [c2p423_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_423) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_423).overflow = false
    rw [c2p423_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_423) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_423).overflow = false
    rw [c2p423_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_423) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_423).overflow = false
    rw [c2p423_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 424. -/
def start_2_424 : Level := canon clock2 424

checkpoints c2p424 := sched2 from start_2_424

theorem period_2_424 : Period clock2 424 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_424 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p424_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_424) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_424).overflow = false
    rw [c2p424_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_424) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_424).overflow = false
    rw [c2p424_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_424) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_424).overflow = false
    rw [c2p424_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_424) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_424).overflow = false
    rw [c2p424_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_424) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_424).overflow = false
    rw [c2p424_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_424) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_424).overflow = false
    rw [c2p424_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_424) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_424).overflow = false
    rw [c2p424_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_424) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_424).overflow = false
    rw [c2p424_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_424) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_424).overflow = false
    rw [c2p424_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_424) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_424).overflow = false
    rw [c2p424_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_424) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_424).overflow = false
    rw [c2p424_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_424) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_424).overflow = false
    rw [c2p424_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_424) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_424).overflow = false
    rw [c2p424_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_424) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_424).overflow = false
    rw [c2p424_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_424) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_424).overflow = false
    rw [c2p424_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_424) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_424).overflow = false
    rw [c2p424_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_424) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_424).overflow = false
    rw [c2p424_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_424) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_424).overflow = false
    rw [c2p424_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_424) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_424).overflow = false
    rw [c2p424_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 425. -/
def start_2_425 : Level := canon clock2 425

checkpoints c2p425 := sched2 from start_2_425

theorem period_2_425 : Period clock2 425 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_425 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p425_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_425) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_425).overflow = false
    rw [c2p425_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_425) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_425).overflow = false
    rw [c2p425_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_425) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_425).overflow = false
    rw [c2p425_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_425) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_425).overflow = false
    rw [c2p425_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_425) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_425).overflow = false
    rw [c2p425_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_425) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_425).overflow = false
    rw [c2p425_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_425) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_425).overflow = false
    rw [c2p425_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_425) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_425).overflow = false
    rw [c2p425_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_425) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_425).overflow = false
    rw [c2p425_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_425) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_425).overflow = false
    rw [c2p425_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_425) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_425).overflow = false
    rw [c2p425_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_425) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_425).overflow = false
    rw [c2p425_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_425) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_425).overflow = false
    rw [c2p425_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_425) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_425).overflow = false
    rw [c2p425_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_425) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_425).overflow = false
    rw [c2p425_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_425) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_425).overflow = false
    rw [c2p425_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_425) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_425).overflow = false
    rw [c2p425_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_425) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_425).overflow = false
    rw [c2p425_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_425) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_425).overflow = false
    rw [c2p425_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 426. -/
def start_2_426 : Level := canon clock2 426

checkpoints c2p426 := sched2 from start_2_426

theorem period_2_426 : Period clock2 426 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_426 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p426_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_426) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_426).overflow = false
    rw [c2p426_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_426) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_426).overflow = false
    rw [c2p426_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_426) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_426).overflow = false
    rw [c2p426_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_426) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_426).overflow = false
    rw [c2p426_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_426) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_426).overflow = false
    rw [c2p426_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_426) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_426).overflow = false
    rw [c2p426_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_426) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_426).overflow = false
    rw [c2p426_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_426) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_426).overflow = false
    rw [c2p426_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_426) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_426).overflow = false
    rw [c2p426_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_426) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_426).overflow = false
    rw [c2p426_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_426) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_426).overflow = false
    rw [c2p426_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_426) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_426).overflow = false
    rw [c2p426_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_426) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_426).overflow = false
    rw [c2p426_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_426) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_426).overflow = false
    rw [c2p426_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_426) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_426).overflow = false
    rw [c2p426_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_426) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_426).overflow = false
    rw [c2p426_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_426) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_426).overflow = false
    rw [c2p426_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_426) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_426).overflow = false
    rw [c2p426_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_426) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_426).overflow = false
    rw [c2p426_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 427. -/
def start_2_427 : Level := canon clock2 427

checkpoints c2p427 := sched2 from start_2_427

theorem period_2_427 : Period clock2 427 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_427 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p427_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_427) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_427).overflow = false
    rw [c2p427_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_427) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_427).overflow = false
    rw [c2p427_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_427) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_427).overflow = false
    rw [c2p427_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_427) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_427).overflow = false
    rw [c2p427_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_427) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_427).overflow = false
    rw [c2p427_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_427) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_427).overflow = false
    rw [c2p427_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_427) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_427).overflow = false
    rw [c2p427_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_427) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_427).overflow = false
    rw [c2p427_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_427) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_427).overflow = false
    rw [c2p427_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_427) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_427).overflow = false
    rw [c2p427_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_427) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_427).overflow = false
    rw [c2p427_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_427) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_427).overflow = false
    rw [c2p427_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_427) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_427).overflow = false
    rw [c2p427_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_427) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_427).overflow = false
    rw [c2p427_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_427) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_427).overflow = false
    rw [c2p427_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_427) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_427).overflow = false
    rw [c2p427_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_427) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_427).overflow = false
    rw [c2p427_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_427) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_427).overflow = false
    rw [c2p427_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_427) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_427).overflow = false
    rw [c2p427_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 428. -/
def start_2_428 : Level := canon clock2 428

checkpoints c2p428 := sched2 from start_2_428

theorem period_2_428 : Period clock2 428 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_428 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p428_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_428) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_428).overflow = false
    rw [c2p428_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_428) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_428).overflow = false
    rw [c2p428_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_428) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_428).overflow = false
    rw [c2p428_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_428) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_428).overflow = false
    rw [c2p428_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_428) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_428).overflow = false
    rw [c2p428_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_428) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_428).overflow = false
    rw [c2p428_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_428) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_428).overflow = false
    rw [c2p428_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_428) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_428).overflow = false
    rw [c2p428_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_428) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_428).overflow = false
    rw [c2p428_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_428) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_428).overflow = false
    rw [c2p428_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_428) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_428).overflow = false
    rw [c2p428_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_428) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_428).overflow = false
    rw [c2p428_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_428) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_428).overflow = false
    rw [c2p428_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_428) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_428).overflow = false
    rw [c2p428_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_428) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_428).overflow = false
    rw [c2p428_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_428) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_428).overflow = false
    rw [c2p428_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_428) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_428).overflow = false
    rw [c2p428_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_428) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_428).overflow = false
    rw [c2p428_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_428) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_428).overflow = false
    rw [c2p428_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 429. -/
def start_2_429 : Level := canon clock2 429

checkpoints c2p429 := sched2 from start_2_429

theorem period_2_429 : Period clock2 429 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_429 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p429_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_429) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_429).overflow = false
    rw [c2p429_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_429) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_429).overflow = false
    rw [c2p429_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_429) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_429).overflow = false
    rw [c2p429_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_429) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_429).overflow = false
    rw [c2p429_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_429) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_429).overflow = false
    rw [c2p429_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_429) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_429).overflow = false
    rw [c2p429_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_429) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_429).overflow = false
    rw [c2p429_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_429) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_429).overflow = false
    rw [c2p429_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_429) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_429).overflow = false
    rw [c2p429_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_429) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_429).overflow = false
    rw [c2p429_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_429) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_429).overflow = false
    rw [c2p429_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_429) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_429).overflow = false
    rw [c2p429_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_429) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_429).overflow = false
    rw [c2p429_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_429) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_429).overflow = false
    rw [c2p429_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_429) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_429).overflow = false
    rw [c2p429_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_429) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_429).overflow = false
    rw [c2p429_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_429) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_429).overflow = false
    rw [c2p429_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_429) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_429).overflow = false
    rw [c2p429_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_429) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_429).overflow = false
    rw [c2p429_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 430. -/
def start_2_430 : Level := canon clock2 430

checkpoints c2p430 := sched2 from start_2_430

theorem period_2_430 : Period clock2 430 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_430 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p430_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_430) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_430).overflow = false
    rw [c2p430_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_430) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_430).overflow = false
    rw [c2p430_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_430) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_430).overflow = false
    rw [c2p430_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_430) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_430).overflow = false
    rw [c2p430_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_430) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_430).overflow = false
    rw [c2p430_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_430) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_430).overflow = false
    rw [c2p430_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_430) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_430).overflow = false
    rw [c2p430_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_430) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_430).overflow = false
    rw [c2p430_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_430) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_430).overflow = false
    rw [c2p430_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_430) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_430).overflow = false
    rw [c2p430_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_430) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_430).overflow = false
    rw [c2p430_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_430) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_430).overflow = false
    rw [c2p430_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_430) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_430).overflow = false
    rw [c2p430_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_430) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_430).overflow = false
    rw [c2p430_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_430) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_430).overflow = false
    rw [c2p430_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_430) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_430).overflow = false
    rw [c2p430_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_430) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_430).overflow = false
    rw [c2p430_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_430) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_430).overflow = false
    rw [c2p430_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_430) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_430).overflow = false
    rw [c2p430_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 431. -/
def start_2_431 : Level := canon clock2 431

checkpoints c2p431 := sched2 from start_2_431

theorem period_2_431 : Period clock2 431 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_431 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p431_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_431) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_431).overflow = false
    rw [c2p431_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_431) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_431).overflow = false
    rw [c2p431_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_431) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_431).overflow = false
    rw [c2p431_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_431) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_431).overflow = false
    rw [c2p431_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_431) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_431).overflow = false
    rw [c2p431_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_431) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_431).overflow = false
    rw [c2p431_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_431) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_431).overflow = false
    rw [c2p431_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_431) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_431).overflow = false
    rw [c2p431_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_431) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_431).overflow = false
    rw [c2p431_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_431) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_431).overflow = false
    rw [c2p431_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_431) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_431).overflow = false
    rw [c2p431_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_431) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_431).overflow = false
    rw [c2p431_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_431) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_431).overflow = false
    rw [c2p431_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_431) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_431).overflow = false
    rw [c2p431_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_431) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_431).overflow = false
    rw [c2p431_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_431) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_431).overflow = false
    rw [c2p431_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_431) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_431).overflow = false
    rw [c2p431_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_431) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_431).overflow = false
    rw [c2p431_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_431) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_431).overflow = false
    rw [c2p431_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 432. -/
def start_2_432 : Level := canon clock2 432

checkpoints c2p432 := sched2 from start_2_432

theorem period_2_432 : Period clock2 432 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_432 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p432_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_432) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_432).overflow = false
    rw [c2p432_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_432) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_432).overflow = false
    rw [c2p432_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_432) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_432).overflow = false
    rw [c2p432_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_432) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_432).overflow = false
    rw [c2p432_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_432) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_432).overflow = false
    rw [c2p432_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_432) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_432).overflow = false
    rw [c2p432_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_432) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_432).overflow = false
    rw [c2p432_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_432) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_432).overflow = false
    rw [c2p432_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_432) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_432).overflow = false
    rw [c2p432_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_432) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_432).overflow = false
    rw [c2p432_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_432) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_432).overflow = false
    rw [c2p432_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_432) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_432).overflow = false
    rw [c2p432_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_432) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_432).overflow = false
    rw [c2p432_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_432) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_432).overflow = false
    rw [c2p432_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_432) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_432).overflow = false
    rw [c2p432_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_432) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_432).overflow = false
    rw [c2p432_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_432) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_432).overflow = false
    rw [c2p432_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_432) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_432).overflow = false
    rw [c2p432_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_432) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_432).overflow = false
    rw [c2p432_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 433. -/
def start_2_433 : Level := canon clock2 433

checkpoints c2p433 := sched2 from start_2_433

theorem period_2_433 : Period clock2 433 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_433 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p433_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_433) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_433).overflow = false
    rw [c2p433_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_433) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_433).overflow = false
    rw [c2p433_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_433) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_433).overflow = false
    rw [c2p433_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_433) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_433).overflow = false
    rw [c2p433_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_433) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_433).overflow = false
    rw [c2p433_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_433) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_433).overflow = false
    rw [c2p433_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_433) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_433).overflow = false
    rw [c2p433_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_433) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_433).overflow = false
    rw [c2p433_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_433) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_433).overflow = false
    rw [c2p433_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_433) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_433).overflow = false
    rw [c2p433_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_433) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_433).overflow = false
    rw [c2p433_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_433) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_433).overflow = false
    rw [c2p433_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_433) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_433).overflow = false
    rw [c2p433_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_433) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_433).overflow = false
    rw [c2p433_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_433) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_433).overflow = false
    rw [c2p433_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_433) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_433).overflow = false
    rw [c2p433_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_433) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_433).overflow = false
    rw [c2p433_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_433) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_433).overflow = false
    rw [c2p433_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_433) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_433).overflow = false
    rw [c2p433_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 434. -/
def start_2_434 : Level := canon clock2 434

checkpoints c2p434 := sched2 from start_2_434

theorem period_2_434 : Period clock2 434 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_434 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p434_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_434) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_434).overflow = false
    rw [c2p434_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_434) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_434).overflow = false
    rw [c2p434_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_434) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_434).overflow = false
    rw [c2p434_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_434) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_434).overflow = false
    rw [c2p434_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_434) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_434).overflow = false
    rw [c2p434_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_434) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_434).overflow = false
    rw [c2p434_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_434) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_434).overflow = false
    rw [c2p434_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_434) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_434).overflow = false
    rw [c2p434_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_434) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_434).overflow = false
    rw [c2p434_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_434) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_434).overflow = false
    rw [c2p434_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_434) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_434).overflow = false
    rw [c2p434_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_434) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_434).overflow = false
    rw [c2p434_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_434) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_434).overflow = false
    rw [c2p434_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_434) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_434).overflow = false
    rw [c2p434_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_434) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_434).overflow = false
    rw [c2p434_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_434) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_434).overflow = false
    rw [c2p434_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_434) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_434).overflow = false
    rw [c2p434_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_434) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_434).overflow = false
    rw [c2p434_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_434) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_434).overflow = false
    rw [c2p434_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 435. -/
def start_2_435 : Level := canon clock2 435

checkpoints c2p435 := sched2 from start_2_435

theorem period_2_435 : Period clock2 435 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_435 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p435_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_435) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_435).overflow = false
    rw [c2p435_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_435) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_435).overflow = false
    rw [c2p435_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_435) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_435).overflow = false
    rw [c2p435_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_435) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_435).overflow = false
    rw [c2p435_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_435) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_435).overflow = false
    rw [c2p435_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_435) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_435).overflow = false
    rw [c2p435_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_435) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_435).overflow = false
    rw [c2p435_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_435) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_435).overflow = false
    rw [c2p435_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_435) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_435).overflow = false
    rw [c2p435_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_435) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_435).overflow = false
    rw [c2p435_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_435) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_435).overflow = false
    rw [c2p435_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_435) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_435).overflow = false
    rw [c2p435_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_435) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_435).overflow = false
    rw [c2p435_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_435) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_435).overflow = false
    rw [c2p435_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_435) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_435).overflow = false
    rw [c2p435_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_435) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_435).overflow = false
    rw [c2p435_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_435) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_435).overflow = false
    rw [c2p435_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_435) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_435).overflow = false
    rw [c2p435_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_435) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_435).overflow = false
    rw [c2p435_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 436. -/
def start_2_436 : Level := canon clock2 436

checkpoints c2p436 := sched2 from start_2_436

theorem period_2_436 : Period clock2 436 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_436 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p436_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_436) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_436).overflow = false
    rw [c2p436_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_436) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_436).overflow = false
    rw [c2p436_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_436) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_436).overflow = false
    rw [c2p436_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_436) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_436).overflow = false
    rw [c2p436_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_436) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_436).overflow = false
    rw [c2p436_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_436) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_436).overflow = false
    rw [c2p436_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_436) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_436).overflow = false
    rw [c2p436_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_436) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_436).overflow = false
    rw [c2p436_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_436) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_436).overflow = false
    rw [c2p436_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_436) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_436).overflow = false
    rw [c2p436_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_436) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_436).overflow = false
    rw [c2p436_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_436) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_436).overflow = false
    rw [c2p436_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_436) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_436).overflow = false
    rw [c2p436_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_436) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_436).overflow = false
    rw [c2p436_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_436) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_436).overflow = false
    rw [c2p436_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_436) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_436).overflow = false
    rw [c2p436_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_436) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_436).overflow = false
    rw [c2p436_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_436) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_436).overflow = false
    rw [c2p436_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_436) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_436).overflow = false
    rw [c2p436_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 437. -/
def start_2_437 : Level := canon clock2 437

checkpoints c2p437 := sched2 from start_2_437

theorem period_2_437 : Period clock2 437 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_437 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p437_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_437) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_437).overflow = false
    rw [c2p437_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_437) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_437).overflow = false
    rw [c2p437_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_437) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_437).overflow = false
    rw [c2p437_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_437) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_437).overflow = false
    rw [c2p437_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_437) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_437).overflow = false
    rw [c2p437_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_437) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_437).overflow = false
    rw [c2p437_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_437) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_437).overflow = false
    rw [c2p437_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_437) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_437).overflow = false
    rw [c2p437_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_437) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_437).overflow = false
    rw [c2p437_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_437) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_437).overflow = false
    rw [c2p437_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_437) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_437).overflow = false
    rw [c2p437_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_437) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_437).overflow = false
    rw [c2p437_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_437) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_437).overflow = false
    rw [c2p437_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_437) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_437).overflow = false
    rw [c2p437_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_437) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_437).overflow = false
    rw [c2p437_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_437) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_437).overflow = false
    rw [c2p437_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_437) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_437).overflow = false
    rw [c2p437_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_437) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_437).overflow = false
    rw [c2p437_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_437) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_437).overflow = false
    rw [c2p437_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 438. -/
def start_2_438 : Level := canon clock2 438

checkpoints c2p438 := sched2 from start_2_438

theorem period_2_438 : Period clock2 438 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_438 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p438_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_438) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_438).overflow = false
    rw [c2p438_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_438) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_438).overflow = false
    rw [c2p438_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_438) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_438).overflow = false
    rw [c2p438_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_438) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_438).overflow = false
    rw [c2p438_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_438) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_438).overflow = false
    rw [c2p438_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_438) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_438).overflow = false
    rw [c2p438_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_438) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_438).overflow = false
    rw [c2p438_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_438) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_438).overflow = false
    rw [c2p438_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_438) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_438).overflow = false
    rw [c2p438_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_438) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_438).overflow = false
    rw [c2p438_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_438) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_438).overflow = false
    rw [c2p438_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_438) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_438).overflow = false
    rw [c2p438_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_438) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_438).overflow = false
    rw [c2p438_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_438) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_438).overflow = false
    rw [c2p438_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_438) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_438).overflow = false
    rw [c2p438_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_438) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_438).overflow = false
    rw [c2p438_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_438) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_438).overflow = false
    rw [c2p438_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_438) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_438).overflow = false
    rw [c2p438_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_438) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_438).overflow = false
    rw [c2p438_run_19]
    circuit_decide

/-- The clock with 2 items at the start of period 439. -/
def start_2_439 : Level := canon clock2 439

checkpoints c2p439 := sched2 from start_2_439

theorem period_2_439 : Period clock2 439 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 20 start_2_439 = _
    rw [← Rules.runSchedule_idle, ← show sched2 = .idle 20 from rfl, c2p439_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 20 at hi
  rw [steps_eq_take' (s := sched2) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched2) start_2_439) = _ ∧
      (rules.runSchedule (List.take 1 sched2) start_2_439).overflow = false
    rw [c2p439_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched2) start_2_439) = _ ∧
      (rules.runSchedule (List.take 2 sched2) start_2_439).overflow = false
    rw [c2p439_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched2) start_2_439) = _ ∧
      (rules.runSchedule (List.take 3 sched2) start_2_439).overflow = false
    rw [c2p439_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched2) start_2_439) = _ ∧
      (rules.runSchedule (List.take 4 sched2) start_2_439).overflow = false
    rw [c2p439_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched2) start_2_439) = _ ∧
      (rules.runSchedule (List.take 5 sched2) start_2_439).overflow = false
    rw [c2p439_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched2) start_2_439) = _ ∧
      (rules.runSchedule (List.take 6 sched2) start_2_439).overflow = false
    rw [c2p439_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched2) start_2_439) = _ ∧
      (rules.runSchedule (List.take 7 sched2) start_2_439).overflow = false
    rw [c2p439_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched2) start_2_439) = _ ∧
      (rules.runSchedule (List.take 8 sched2) start_2_439).overflow = false
    rw [c2p439_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched2) start_2_439) = _ ∧
      (rules.runSchedule (List.take 9 sched2) start_2_439).overflow = false
    rw [c2p439_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched2) start_2_439) = _ ∧
      (rules.runSchedule (List.take 10 sched2) start_2_439).overflow = false
    rw [c2p439_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched2) start_2_439) = _ ∧
      (rules.runSchedule (List.take 11 sched2) start_2_439).overflow = false
    rw [c2p439_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched2) start_2_439) = _ ∧
      (rules.runSchedule (List.take 12 sched2) start_2_439).overflow = false
    rw [c2p439_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched2) start_2_439) = _ ∧
      (rules.runSchedule (List.take 13 sched2) start_2_439).overflow = false
    rw [c2p439_run_13]
    circuit_decide
  · change observe (rules.runSchedule (List.take 14 sched2) start_2_439) = _ ∧
      (rules.runSchedule (List.take 14 sched2) start_2_439).overflow = false
    rw [c2p439_run_14]
    circuit_decide
  · change observe (rules.runSchedule (List.take 15 sched2) start_2_439) = _ ∧
      (rules.runSchedule (List.take 15 sched2) start_2_439).overflow = false
    rw [c2p439_run_15]
    circuit_decide
  · change observe (rules.runSchedule (List.take 16 sched2) start_2_439) = _ ∧
      (rules.runSchedule (List.take 16 sched2) start_2_439).overflow = false
    rw [c2p439_run_16]
    circuit_decide
  · change observe (rules.runSchedule (List.take 17 sched2) start_2_439) = _ ∧
      (rules.runSchedule (List.take 17 sched2) start_2_439).overflow = false
    rw [c2p439_run_17]
    circuit_decide
  · change observe (rules.runSchedule (List.take 18 sched2) start_2_439) = _ ∧
      (rules.runSchedule (List.take 18 sched2) start_2_439).overflow = false
    rw [c2p439_run_18]
    circuit_decide
  · change observe (rules.runSchedule (List.take 19 sched2) start_2_439) = _ ∧
      (rules.runSchedule (List.take 19 sched2) start_2_439).overflow = false
    rw [c2p439_run_19]
    circuit_decide

theorem periods_2_420 (j : ℕ) (h1 : 420 ≤ j) (h2 : j < 440) :
    Period clock2 j := by
  interval_cases j
  exacts [
    period_2_420, period_2_421, period_2_422, period_2_423, period_2_424, period_2_425,
    period_2_426, period_2_427, period_2_428, period_2_429, period_2_430, period_2_431,
    period_2_432, period_2_433, period_2_434, period_2_435, period_2_436, period_2_437,
    period_2_438, period_2_439]

assert_standard_axioms periods_2_420

end Redstone.Exhaustive.HopperClock
