import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `420 ≤ j < 450` (`periods_1_420`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 420. -/
def start_1_420 : Level := canon clock1 420

checkpoints c1p420 := sched1 from start_1_420

theorem period_1_420 : Period clock1 420 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_420 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p420_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_420) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_420).overflow = false
    rw [c1p420_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_420) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_420).overflow = false
    rw [c1p420_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_420) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_420).overflow = false
    rw [c1p420_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_420) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_420).overflow = false
    rw [c1p420_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_420) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_420).overflow = false
    rw [c1p420_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_420) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_420).overflow = false
    rw [c1p420_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_420) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_420).overflow = false
    rw [c1p420_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_420) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_420).overflow = false
    rw [c1p420_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_420) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_420).overflow = false
    rw [c1p420_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_420) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_420).overflow = false
    rw [c1p420_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_420) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_420).overflow = false
    rw [c1p420_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_420) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_420).overflow = false
    rw [c1p420_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_420) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_420).overflow = false
    rw [c1p420_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 421. -/
def start_1_421 : Level := canon clock1 421

checkpoints c1p421 := sched1 from start_1_421

theorem period_1_421 : Period clock1 421 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_421 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p421_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_421) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_421).overflow = false
    rw [c1p421_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_421) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_421).overflow = false
    rw [c1p421_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_421) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_421).overflow = false
    rw [c1p421_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_421) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_421).overflow = false
    rw [c1p421_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_421) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_421).overflow = false
    rw [c1p421_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_421) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_421).overflow = false
    rw [c1p421_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_421) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_421).overflow = false
    rw [c1p421_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_421) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_421).overflow = false
    rw [c1p421_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_421) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_421).overflow = false
    rw [c1p421_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_421) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_421).overflow = false
    rw [c1p421_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_421) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_421).overflow = false
    rw [c1p421_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_421) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_421).overflow = false
    rw [c1p421_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_421) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_421).overflow = false
    rw [c1p421_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 422. -/
def start_1_422 : Level := canon clock1 422

checkpoints c1p422 := sched1 from start_1_422

theorem period_1_422 : Period clock1 422 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_422 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p422_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_422) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_422).overflow = false
    rw [c1p422_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_422) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_422).overflow = false
    rw [c1p422_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_422) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_422).overflow = false
    rw [c1p422_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_422) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_422).overflow = false
    rw [c1p422_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_422) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_422).overflow = false
    rw [c1p422_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_422) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_422).overflow = false
    rw [c1p422_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_422) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_422).overflow = false
    rw [c1p422_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_422) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_422).overflow = false
    rw [c1p422_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_422) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_422).overflow = false
    rw [c1p422_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_422) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_422).overflow = false
    rw [c1p422_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_422) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_422).overflow = false
    rw [c1p422_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_422) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_422).overflow = false
    rw [c1p422_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_422) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_422).overflow = false
    rw [c1p422_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 423. -/
def start_1_423 : Level := canon clock1 423

checkpoints c1p423 := sched1 from start_1_423

theorem period_1_423 : Period clock1 423 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_423 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p423_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_423) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_423).overflow = false
    rw [c1p423_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_423) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_423).overflow = false
    rw [c1p423_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_423) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_423).overflow = false
    rw [c1p423_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_423) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_423).overflow = false
    rw [c1p423_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_423) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_423).overflow = false
    rw [c1p423_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_423) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_423).overflow = false
    rw [c1p423_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_423) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_423).overflow = false
    rw [c1p423_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_423) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_423).overflow = false
    rw [c1p423_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_423) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_423).overflow = false
    rw [c1p423_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_423) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_423).overflow = false
    rw [c1p423_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_423) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_423).overflow = false
    rw [c1p423_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_423) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_423).overflow = false
    rw [c1p423_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_423) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_423).overflow = false
    rw [c1p423_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 424. -/
def start_1_424 : Level := canon clock1 424

checkpoints c1p424 := sched1 from start_1_424

theorem period_1_424 : Period clock1 424 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_424 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p424_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_424) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_424).overflow = false
    rw [c1p424_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_424) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_424).overflow = false
    rw [c1p424_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_424) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_424).overflow = false
    rw [c1p424_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_424) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_424).overflow = false
    rw [c1p424_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_424) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_424).overflow = false
    rw [c1p424_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_424) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_424).overflow = false
    rw [c1p424_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_424) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_424).overflow = false
    rw [c1p424_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_424) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_424).overflow = false
    rw [c1p424_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_424) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_424).overflow = false
    rw [c1p424_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_424) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_424).overflow = false
    rw [c1p424_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_424) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_424).overflow = false
    rw [c1p424_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_424) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_424).overflow = false
    rw [c1p424_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_424) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_424).overflow = false
    rw [c1p424_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 425. -/
def start_1_425 : Level := canon clock1 425

checkpoints c1p425 := sched1 from start_1_425

theorem period_1_425 : Period clock1 425 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_425 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p425_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_425) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_425).overflow = false
    rw [c1p425_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_425) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_425).overflow = false
    rw [c1p425_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_425) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_425).overflow = false
    rw [c1p425_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_425) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_425).overflow = false
    rw [c1p425_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_425) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_425).overflow = false
    rw [c1p425_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_425) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_425).overflow = false
    rw [c1p425_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_425) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_425).overflow = false
    rw [c1p425_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_425) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_425).overflow = false
    rw [c1p425_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_425) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_425).overflow = false
    rw [c1p425_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_425) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_425).overflow = false
    rw [c1p425_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_425) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_425).overflow = false
    rw [c1p425_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_425) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_425).overflow = false
    rw [c1p425_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_425) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_425).overflow = false
    rw [c1p425_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 426. -/
def start_1_426 : Level := canon clock1 426

checkpoints c1p426 := sched1 from start_1_426

theorem period_1_426 : Period clock1 426 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_426 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p426_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_426) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_426).overflow = false
    rw [c1p426_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_426) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_426).overflow = false
    rw [c1p426_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_426) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_426).overflow = false
    rw [c1p426_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_426) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_426).overflow = false
    rw [c1p426_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_426) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_426).overflow = false
    rw [c1p426_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_426) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_426).overflow = false
    rw [c1p426_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_426) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_426).overflow = false
    rw [c1p426_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_426) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_426).overflow = false
    rw [c1p426_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_426) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_426).overflow = false
    rw [c1p426_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_426) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_426).overflow = false
    rw [c1p426_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_426) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_426).overflow = false
    rw [c1p426_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_426) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_426).overflow = false
    rw [c1p426_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_426) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_426).overflow = false
    rw [c1p426_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 427. -/
def start_1_427 : Level := canon clock1 427

checkpoints c1p427 := sched1 from start_1_427

theorem period_1_427 : Period clock1 427 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_427 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p427_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_427) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_427).overflow = false
    rw [c1p427_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_427) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_427).overflow = false
    rw [c1p427_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_427) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_427).overflow = false
    rw [c1p427_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_427) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_427).overflow = false
    rw [c1p427_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_427) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_427).overflow = false
    rw [c1p427_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_427) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_427).overflow = false
    rw [c1p427_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_427) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_427).overflow = false
    rw [c1p427_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_427) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_427).overflow = false
    rw [c1p427_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_427) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_427).overflow = false
    rw [c1p427_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_427) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_427).overflow = false
    rw [c1p427_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_427) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_427).overflow = false
    rw [c1p427_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_427) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_427).overflow = false
    rw [c1p427_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_427) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_427).overflow = false
    rw [c1p427_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 428. -/
def start_1_428 : Level := canon clock1 428

checkpoints c1p428 := sched1 from start_1_428

theorem period_1_428 : Period clock1 428 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_428 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p428_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_428) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_428).overflow = false
    rw [c1p428_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_428) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_428).overflow = false
    rw [c1p428_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_428) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_428).overflow = false
    rw [c1p428_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_428) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_428).overflow = false
    rw [c1p428_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_428) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_428).overflow = false
    rw [c1p428_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_428) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_428).overflow = false
    rw [c1p428_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_428) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_428).overflow = false
    rw [c1p428_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_428) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_428).overflow = false
    rw [c1p428_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_428) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_428).overflow = false
    rw [c1p428_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_428) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_428).overflow = false
    rw [c1p428_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_428) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_428).overflow = false
    rw [c1p428_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_428) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_428).overflow = false
    rw [c1p428_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_428) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_428).overflow = false
    rw [c1p428_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 429. -/
def start_1_429 : Level := canon clock1 429

checkpoints c1p429 := sched1 from start_1_429

theorem period_1_429 : Period clock1 429 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_429 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p429_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_429) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_429).overflow = false
    rw [c1p429_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_429) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_429).overflow = false
    rw [c1p429_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_429) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_429).overflow = false
    rw [c1p429_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_429) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_429).overflow = false
    rw [c1p429_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_429) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_429).overflow = false
    rw [c1p429_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_429) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_429).overflow = false
    rw [c1p429_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_429) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_429).overflow = false
    rw [c1p429_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_429) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_429).overflow = false
    rw [c1p429_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_429) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_429).overflow = false
    rw [c1p429_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_429) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_429).overflow = false
    rw [c1p429_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_429) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_429).overflow = false
    rw [c1p429_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_429) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_429).overflow = false
    rw [c1p429_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_429) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_429).overflow = false
    rw [c1p429_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 430. -/
def start_1_430 : Level := canon clock1 430

checkpoints c1p430 := sched1 from start_1_430

theorem period_1_430 : Period clock1 430 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_430 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p430_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_430) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_430).overflow = false
    rw [c1p430_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_430) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_430).overflow = false
    rw [c1p430_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_430) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_430).overflow = false
    rw [c1p430_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_430) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_430).overflow = false
    rw [c1p430_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_430) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_430).overflow = false
    rw [c1p430_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_430) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_430).overflow = false
    rw [c1p430_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_430) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_430).overflow = false
    rw [c1p430_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_430) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_430).overflow = false
    rw [c1p430_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_430) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_430).overflow = false
    rw [c1p430_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_430) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_430).overflow = false
    rw [c1p430_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_430) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_430).overflow = false
    rw [c1p430_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_430) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_430).overflow = false
    rw [c1p430_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_430) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_430).overflow = false
    rw [c1p430_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 431. -/
def start_1_431 : Level := canon clock1 431

checkpoints c1p431 := sched1 from start_1_431

theorem period_1_431 : Period clock1 431 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_431 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p431_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_431) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_431).overflow = false
    rw [c1p431_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_431) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_431).overflow = false
    rw [c1p431_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_431) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_431).overflow = false
    rw [c1p431_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_431) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_431).overflow = false
    rw [c1p431_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_431) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_431).overflow = false
    rw [c1p431_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_431) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_431).overflow = false
    rw [c1p431_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_431) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_431).overflow = false
    rw [c1p431_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_431) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_431).overflow = false
    rw [c1p431_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_431) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_431).overflow = false
    rw [c1p431_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_431) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_431).overflow = false
    rw [c1p431_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_431) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_431).overflow = false
    rw [c1p431_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_431) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_431).overflow = false
    rw [c1p431_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_431) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_431).overflow = false
    rw [c1p431_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 432. -/
def start_1_432 : Level := canon clock1 432

checkpoints c1p432 := sched1 from start_1_432

theorem period_1_432 : Period clock1 432 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_432 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p432_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_432) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_432).overflow = false
    rw [c1p432_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_432) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_432).overflow = false
    rw [c1p432_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_432) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_432).overflow = false
    rw [c1p432_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_432) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_432).overflow = false
    rw [c1p432_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_432) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_432).overflow = false
    rw [c1p432_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_432) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_432).overflow = false
    rw [c1p432_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_432) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_432).overflow = false
    rw [c1p432_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_432) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_432).overflow = false
    rw [c1p432_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_432) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_432).overflow = false
    rw [c1p432_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_432) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_432).overflow = false
    rw [c1p432_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_432) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_432).overflow = false
    rw [c1p432_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_432) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_432).overflow = false
    rw [c1p432_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_432) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_432).overflow = false
    rw [c1p432_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 433. -/
def start_1_433 : Level := canon clock1 433

checkpoints c1p433 := sched1 from start_1_433

theorem period_1_433 : Period clock1 433 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_433 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p433_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_433) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_433).overflow = false
    rw [c1p433_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_433) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_433).overflow = false
    rw [c1p433_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_433) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_433).overflow = false
    rw [c1p433_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_433) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_433).overflow = false
    rw [c1p433_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_433) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_433).overflow = false
    rw [c1p433_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_433) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_433).overflow = false
    rw [c1p433_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_433) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_433).overflow = false
    rw [c1p433_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_433) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_433).overflow = false
    rw [c1p433_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_433) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_433).overflow = false
    rw [c1p433_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_433) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_433).overflow = false
    rw [c1p433_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_433) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_433).overflow = false
    rw [c1p433_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_433) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_433).overflow = false
    rw [c1p433_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_433) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_433).overflow = false
    rw [c1p433_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 434. -/
def start_1_434 : Level := canon clock1 434

checkpoints c1p434 := sched1 from start_1_434

theorem period_1_434 : Period clock1 434 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_434 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p434_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_434) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_434).overflow = false
    rw [c1p434_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_434) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_434).overflow = false
    rw [c1p434_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_434) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_434).overflow = false
    rw [c1p434_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_434) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_434).overflow = false
    rw [c1p434_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_434) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_434).overflow = false
    rw [c1p434_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_434) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_434).overflow = false
    rw [c1p434_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_434) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_434).overflow = false
    rw [c1p434_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_434) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_434).overflow = false
    rw [c1p434_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_434) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_434).overflow = false
    rw [c1p434_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_434) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_434).overflow = false
    rw [c1p434_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_434) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_434).overflow = false
    rw [c1p434_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_434) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_434).overflow = false
    rw [c1p434_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_434) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_434).overflow = false
    rw [c1p434_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 435. -/
def start_1_435 : Level := canon clock1 435

checkpoints c1p435 := sched1 from start_1_435

theorem period_1_435 : Period clock1 435 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_435 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p435_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_435) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_435).overflow = false
    rw [c1p435_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_435) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_435).overflow = false
    rw [c1p435_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_435) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_435).overflow = false
    rw [c1p435_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_435) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_435).overflow = false
    rw [c1p435_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_435) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_435).overflow = false
    rw [c1p435_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_435) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_435).overflow = false
    rw [c1p435_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_435) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_435).overflow = false
    rw [c1p435_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_435) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_435).overflow = false
    rw [c1p435_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_435) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_435).overflow = false
    rw [c1p435_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_435) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_435).overflow = false
    rw [c1p435_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_435) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_435).overflow = false
    rw [c1p435_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_435) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_435).overflow = false
    rw [c1p435_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_435) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_435).overflow = false
    rw [c1p435_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 436. -/
def start_1_436 : Level := canon clock1 436

checkpoints c1p436 := sched1 from start_1_436

theorem period_1_436 : Period clock1 436 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_436 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p436_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_436) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_436).overflow = false
    rw [c1p436_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_436) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_436).overflow = false
    rw [c1p436_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_436) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_436).overflow = false
    rw [c1p436_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_436) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_436).overflow = false
    rw [c1p436_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_436) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_436).overflow = false
    rw [c1p436_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_436) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_436).overflow = false
    rw [c1p436_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_436) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_436).overflow = false
    rw [c1p436_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_436) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_436).overflow = false
    rw [c1p436_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_436) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_436).overflow = false
    rw [c1p436_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_436) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_436).overflow = false
    rw [c1p436_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_436) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_436).overflow = false
    rw [c1p436_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_436) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_436).overflow = false
    rw [c1p436_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_436) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_436).overflow = false
    rw [c1p436_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 437. -/
def start_1_437 : Level := canon clock1 437

checkpoints c1p437 := sched1 from start_1_437

theorem period_1_437 : Period clock1 437 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_437 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p437_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_437) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_437).overflow = false
    rw [c1p437_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_437) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_437).overflow = false
    rw [c1p437_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_437) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_437).overflow = false
    rw [c1p437_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_437) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_437).overflow = false
    rw [c1p437_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_437) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_437).overflow = false
    rw [c1p437_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_437) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_437).overflow = false
    rw [c1p437_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_437) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_437).overflow = false
    rw [c1p437_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_437) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_437).overflow = false
    rw [c1p437_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_437) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_437).overflow = false
    rw [c1p437_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_437) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_437).overflow = false
    rw [c1p437_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_437) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_437).overflow = false
    rw [c1p437_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_437) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_437).overflow = false
    rw [c1p437_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_437) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_437).overflow = false
    rw [c1p437_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 438. -/
def start_1_438 : Level := canon clock1 438

checkpoints c1p438 := sched1 from start_1_438

theorem period_1_438 : Period clock1 438 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_438 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p438_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_438) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_438).overflow = false
    rw [c1p438_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_438) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_438).overflow = false
    rw [c1p438_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_438) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_438).overflow = false
    rw [c1p438_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_438) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_438).overflow = false
    rw [c1p438_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_438) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_438).overflow = false
    rw [c1p438_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_438) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_438).overflow = false
    rw [c1p438_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_438) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_438).overflow = false
    rw [c1p438_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_438) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_438).overflow = false
    rw [c1p438_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_438) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_438).overflow = false
    rw [c1p438_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_438) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_438).overflow = false
    rw [c1p438_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_438) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_438).overflow = false
    rw [c1p438_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_438) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_438).overflow = false
    rw [c1p438_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_438) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_438).overflow = false
    rw [c1p438_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 439. -/
def start_1_439 : Level := canon clock1 439

checkpoints c1p439 := sched1 from start_1_439

theorem period_1_439 : Period clock1 439 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_439 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p439_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_439) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_439).overflow = false
    rw [c1p439_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_439) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_439).overflow = false
    rw [c1p439_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_439) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_439).overflow = false
    rw [c1p439_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_439) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_439).overflow = false
    rw [c1p439_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_439) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_439).overflow = false
    rw [c1p439_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_439) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_439).overflow = false
    rw [c1p439_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_439) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_439).overflow = false
    rw [c1p439_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_439) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_439).overflow = false
    rw [c1p439_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_439) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_439).overflow = false
    rw [c1p439_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_439) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_439).overflow = false
    rw [c1p439_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_439) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_439).overflow = false
    rw [c1p439_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_439) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_439).overflow = false
    rw [c1p439_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_439) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_439).overflow = false
    rw [c1p439_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 440. -/
def start_1_440 : Level := canon clock1 440

checkpoints c1p440 := sched1 from start_1_440

theorem period_1_440 : Period clock1 440 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_440 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p440_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_440) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_440).overflow = false
    rw [c1p440_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_440) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_440).overflow = false
    rw [c1p440_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_440) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_440).overflow = false
    rw [c1p440_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_440) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_440).overflow = false
    rw [c1p440_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_440) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_440).overflow = false
    rw [c1p440_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_440) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_440).overflow = false
    rw [c1p440_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_440) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_440).overflow = false
    rw [c1p440_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_440) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_440).overflow = false
    rw [c1p440_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_440) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_440).overflow = false
    rw [c1p440_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_440) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_440).overflow = false
    rw [c1p440_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_440) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_440).overflow = false
    rw [c1p440_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_440) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_440).overflow = false
    rw [c1p440_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_440) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_440).overflow = false
    rw [c1p440_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 441. -/
def start_1_441 : Level := canon clock1 441

checkpoints c1p441 := sched1 from start_1_441

theorem period_1_441 : Period clock1 441 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_441 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p441_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_441) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_441).overflow = false
    rw [c1p441_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_441) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_441).overflow = false
    rw [c1p441_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_441) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_441).overflow = false
    rw [c1p441_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_441) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_441).overflow = false
    rw [c1p441_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_441) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_441).overflow = false
    rw [c1p441_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_441) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_441).overflow = false
    rw [c1p441_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_441) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_441).overflow = false
    rw [c1p441_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_441) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_441).overflow = false
    rw [c1p441_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_441) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_441).overflow = false
    rw [c1p441_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_441) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_441).overflow = false
    rw [c1p441_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_441) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_441).overflow = false
    rw [c1p441_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_441) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_441).overflow = false
    rw [c1p441_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_441) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_441).overflow = false
    rw [c1p441_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 442. -/
def start_1_442 : Level := canon clock1 442

checkpoints c1p442 := sched1 from start_1_442

theorem period_1_442 : Period clock1 442 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_442 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p442_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_442) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_442).overflow = false
    rw [c1p442_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_442) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_442).overflow = false
    rw [c1p442_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_442) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_442).overflow = false
    rw [c1p442_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_442) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_442).overflow = false
    rw [c1p442_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_442) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_442).overflow = false
    rw [c1p442_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_442) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_442).overflow = false
    rw [c1p442_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_442) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_442).overflow = false
    rw [c1p442_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_442) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_442).overflow = false
    rw [c1p442_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_442) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_442).overflow = false
    rw [c1p442_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_442) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_442).overflow = false
    rw [c1p442_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_442) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_442).overflow = false
    rw [c1p442_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_442) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_442).overflow = false
    rw [c1p442_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_442) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_442).overflow = false
    rw [c1p442_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 443. -/
def start_1_443 : Level := canon clock1 443

checkpoints c1p443 := sched1 from start_1_443

theorem period_1_443 : Period clock1 443 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_443 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p443_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_443) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_443).overflow = false
    rw [c1p443_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_443) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_443).overflow = false
    rw [c1p443_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_443) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_443).overflow = false
    rw [c1p443_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_443) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_443).overflow = false
    rw [c1p443_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_443) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_443).overflow = false
    rw [c1p443_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_443) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_443).overflow = false
    rw [c1p443_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_443) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_443).overflow = false
    rw [c1p443_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_443) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_443).overflow = false
    rw [c1p443_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_443) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_443).overflow = false
    rw [c1p443_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_443) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_443).overflow = false
    rw [c1p443_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_443) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_443).overflow = false
    rw [c1p443_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_443) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_443).overflow = false
    rw [c1p443_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_443) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_443).overflow = false
    rw [c1p443_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 444. -/
def start_1_444 : Level := canon clock1 444

checkpoints c1p444 := sched1 from start_1_444

theorem period_1_444 : Period clock1 444 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_444 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p444_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_444) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_444).overflow = false
    rw [c1p444_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_444) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_444).overflow = false
    rw [c1p444_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_444) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_444).overflow = false
    rw [c1p444_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_444) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_444).overflow = false
    rw [c1p444_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_444) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_444).overflow = false
    rw [c1p444_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_444) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_444).overflow = false
    rw [c1p444_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_444) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_444).overflow = false
    rw [c1p444_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_444) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_444).overflow = false
    rw [c1p444_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_444) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_444).overflow = false
    rw [c1p444_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_444) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_444).overflow = false
    rw [c1p444_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_444) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_444).overflow = false
    rw [c1p444_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_444) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_444).overflow = false
    rw [c1p444_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_444) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_444).overflow = false
    rw [c1p444_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 445. -/
def start_1_445 : Level := canon clock1 445

checkpoints c1p445 := sched1 from start_1_445

theorem period_1_445 : Period clock1 445 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_445 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p445_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_445) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_445).overflow = false
    rw [c1p445_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_445) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_445).overflow = false
    rw [c1p445_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_445) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_445).overflow = false
    rw [c1p445_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_445) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_445).overflow = false
    rw [c1p445_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_445) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_445).overflow = false
    rw [c1p445_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_445) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_445).overflow = false
    rw [c1p445_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_445) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_445).overflow = false
    rw [c1p445_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_445) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_445).overflow = false
    rw [c1p445_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_445) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_445).overflow = false
    rw [c1p445_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_445) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_445).overflow = false
    rw [c1p445_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_445) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_445).overflow = false
    rw [c1p445_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_445) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_445).overflow = false
    rw [c1p445_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_445) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_445).overflow = false
    rw [c1p445_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 446. -/
def start_1_446 : Level := canon clock1 446

checkpoints c1p446 := sched1 from start_1_446

theorem period_1_446 : Period clock1 446 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_446 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p446_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_446) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_446).overflow = false
    rw [c1p446_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_446) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_446).overflow = false
    rw [c1p446_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_446) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_446).overflow = false
    rw [c1p446_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_446) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_446).overflow = false
    rw [c1p446_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_446) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_446).overflow = false
    rw [c1p446_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_446) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_446).overflow = false
    rw [c1p446_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_446) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_446).overflow = false
    rw [c1p446_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_446) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_446).overflow = false
    rw [c1p446_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_446) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_446).overflow = false
    rw [c1p446_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_446) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_446).overflow = false
    rw [c1p446_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_446) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_446).overflow = false
    rw [c1p446_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_446) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_446).overflow = false
    rw [c1p446_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_446) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_446).overflow = false
    rw [c1p446_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 447. -/
def start_1_447 : Level := canon clock1 447

checkpoints c1p447 := sched1 from start_1_447

theorem period_1_447 : Period clock1 447 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_447 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p447_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_447) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_447).overflow = false
    rw [c1p447_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_447) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_447).overflow = false
    rw [c1p447_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_447) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_447).overflow = false
    rw [c1p447_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_447) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_447).overflow = false
    rw [c1p447_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_447) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_447).overflow = false
    rw [c1p447_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_447) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_447).overflow = false
    rw [c1p447_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_447) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_447).overflow = false
    rw [c1p447_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_447) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_447).overflow = false
    rw [c1p447_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_447) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_447).overflow = false
    rw [c1p447_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_447) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_447).overflow = false
    rw [c1p447_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_447) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_447).overflow = false
    rw [c1p447_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_447) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_447).overflow = false
    rw [c1p447_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_447) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_447).overflow = false
    rw [c1p447_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 448. -/
def start_1_448 : Level := canon clock1 448

checkpoints c1p448 := sched1 from start_1_448

theorem period_1_448 : Period clock1 448 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_448 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p448_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_448) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_448).overflow = false
    rw [c1p448_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_448) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_448).overflow = false
    rw [c1p448_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_448) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_448).overflow = false
    rw [c1p448_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_448) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_448).overflow = false
    rw [c1p448_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_448) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_448).overflow = false
    rw [c1p448_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_448) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_448).overflow = false
    rw [c1p448_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_448) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_448).overflow = false
    rw [c1p448_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_448) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_448).overflow = false
    rw [c1p448_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_448) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_448).overflow = false
    rw [c1p448_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_448) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_448).overflow = false
    rw [c1p448_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_448) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_448).overflow = false
    rw [c1p448_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_448) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_448).overflow = false
    rw [c1p448_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_448) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_448).overflow = false
    rw [c1p448_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 449. -/
def start_1_449 : Level := canon clock1 449

checkpoints c1p449 := sched1 from start_1_449

theorem period_1_449 : Period clock1 449 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_449 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p449_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_449) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_449).overflow = false
    rw [c1p449_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_449) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_449).overflow = false
    rw [c1p449_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_449) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_449).overflow = false
    rw [c1p449_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_449) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_449).overflow = false
    rw [c1p449_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_449) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_449).overflow = false
    rw [c1p449_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_449) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_449).overflow = false
    rw [c1p449_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_449) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_449).overflow = false
    rw [c1p449_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_449) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_449).overflow = false
    rw [c1p449_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_449) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_449).overflow = false
    rw [c1p449_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_449) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_449).overflow = false
    rw [c1p449_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_449) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_449).overflow = false
    rw [c1p449_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_449) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_449).overflow = false
    rw [c1p449_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_449) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_449).overflow = false
    rw [c1p449_run_13]
    circuit_decide

theorem periods_1_420 (j : ℕ) (h1 : 420 ≤ j) (h2 : j < 450) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_420, period_1_421, period_1_422, period_1_423, period_1_424, period_1_425,
    period_1_426, period_1_427, period_1_428, period_1_429, period_1_430, period_1_431,
    period_1_432, period_1_433, period_1_434, period_1_435, period_1_436, period_1_437,
    period_1_438, period_1_439, period_1_440, period_1_441, period_1_442, period_1_443,
    period_1_444, period_1_445, period_1_446, period_1_447, period_1_448, period_1_449]

assert_standard_axioms periods_1_420

end Redstone.Exhaustive.HopperClock
