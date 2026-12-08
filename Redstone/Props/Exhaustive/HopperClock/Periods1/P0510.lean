import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `510 ≤ j < 540` (`periods_1_510`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 510. -/
def start_1_510 : Level := canon clock1 510

checkpoints c1p510 := sched1 from start_1_510

theorem period_1_510 : Period clock1 510 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_510 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p510_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_510) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_510).overflow = false
    rw [c1p510_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_510) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_510).overflow = false
    rw [c1p510_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_510) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_510).overflow = false
    rw [c1p510_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_510) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_510).overflow = false
    rw [c1p510_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_510) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_510).overflow = false
    rw [c1p510_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_510) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_510).overflow = false
    rw [c1p510_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_510) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_510).overflow = false
    rw [c1p510_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_510) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_510).overflow = false
    rw [c1p510_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_510) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_510).overflow = false
    rw [c1p510_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_510) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_510).overflow = false
    rw [c1p510_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_510) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_510).overflow = false
    rw [c1p510_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_510) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_510).overflow = false
    rw [c1p510_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_510) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_510).overflow = false
    rw [c1p510_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 511. -/
def start_1_511 : Level := canon clock1 511

checkpoints c1p511 := sched1 from start_1_511

theorem period_1_511 : Period clock1 511 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_511 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p511_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_511) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_511).overflow = false
    rw [c1p511_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_511) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_511).overflow = false
    rw [c1p511_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_511) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_511).overflow = false
    rw [c1p511_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_511) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_511).overflow = false
    rw [c1p511_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_511) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_511).overflow = false
    rw [c1p511_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_511) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_511).overflow = false
    rw [c1p511_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_511) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_511).overflow = false
    rw [c1p511_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_511) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_511).overflow = false
    rw [c1p511_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_511) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_511).overflow = false
    rw [c1p511_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_511) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_511).overflow = false
    rw [c1p511_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_511) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_511).overflow = false
    rw [c1p511_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_511) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_511).overflow = false
    rw [c1p511_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_511) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_511).overflow = false
    rw [c1p511_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 512. -/
def start_1_512 : Level := canon clock1 512

checkpoints c1p512 := sched1 from start_1_512

theorem period_1_512 : Period clock1 512 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_512 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p512_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_512) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_512).overflow = false
    rw [c1p512_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_512) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_512).overflow = false
    rw [c1p512_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_512) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_512).overflow = false
    rw [c1p512_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_512) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_512).overflow = false
    rw [c1p512_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_512) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_512).overflow = false
    rw [c1p512_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_512) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_512).overflow = false
    rw [c1p512_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_512) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_512).overflow = false
    rw [c1p512_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_512) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_512).overflow = false
    rw [c1p512_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_512) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_512).overflow = false
    rw [c1p512_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_512) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_512).overflow = false
    rw [c1p512_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_512) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_512).overflow = false
    rw [c1p512_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_512) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_512).overflow = false
    rw [c1p512_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_512) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_512).overflow = false
    rw [c1p512_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 513. -/
def start_1_513 : Level := canon clock1 513

checkpoints c1p513 := sched1 from start_1_513

theorem period_1_513 : Period clock1 513 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_513 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p513_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_513) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_513).overflow = false
    rw [c1p513_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_513) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_513).overflow = false
    rw [c1p513_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_513) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_513).overflow = false
    rw [c1p513_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_513) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_513).overflow = false
    rw [c1p513_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_513) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_513).overflow = false
    rw [c1p513_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_513) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_513).overflow = false
    rw [c1p513_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_513) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_513).overflow = false
    rw [c1p513_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_513) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_513).overflow = false
    rw [c1p513_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_513) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_513).overflow = false
    rw [c1p513_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_513) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_513).overflow = false
    rw [c1p513_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_513) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_513).overflow = false
    rw [c1p513_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_513) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_513).overflow = false
    rw [c1p513_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_513) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_513).overflow = false
    rw [c1p513_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 514. -/
def start_1_514 : Level := canon clock1 514

checkpoints c1p514 := sched1 from start_1_514

theorem period_1_514 : Period clock1 514 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_514 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p514_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_514) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_514).overflow = false
    rw [c1p514_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_514) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_514).overflow = false
    rw [c1p514_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_514) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_514).overflow = false
    rw [c1p514_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_514) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_514).overflow = false
    rw [c1p514_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_514) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_514).overflow = false
    rw [c1p514_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_514) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_514).overflow = false
    rw [c1p514_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_514) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_514).overflow = false
    rw [c1p514_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_514) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_514).overflow = false
    rw [c1p514_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_514) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_514).overflow = false
    rw [c1p514_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_514) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_514).overflow = false
    rw [c1p514_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_514) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_514).overflow = false
    rw [c1p514_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_514) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_514).overflow = false
    rw [c1p514_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_514) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_514).overflow = false
    rw [c1p514_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 515. -/
def start_1_515 : Level := canon clock1 515

checkpoints c1p515 := sched1 from start_1_515

theorem period_1_515 : Period clock1 515 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_515 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p515_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_515) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_515).overflow = false
    rw [c1p515_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_515) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_515).overflow = false
    rw [c1p515_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_515) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_515).overflow = false
    rw [c1p515_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_515) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_515).overflow = false
    rw [c1p515_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_515) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_515).overflow = false
    rw [c1p515_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_515) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_515).overflow = false
    rw [c1p515_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_515) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_515).overflow = false
    rw [c1p515_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_515) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_515).overflow = false
    rw [c1p515_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_515) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_515).overflow = false
    rw [c1p515_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_515) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_515).overflow = false
    rw [c1p515_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_515) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_515).overflow = false
    rw [c1p515_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_515) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_515).overflow = false
    rw [c1p515_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_515) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_515).overflow = false
    rw [c1p515_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 516. -/
def start_1_516 : Level := canon clock1 516

checkpoints c1p516 := sched1 from start_1_516

theorem period_1_516 : Period clock1 516 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_516 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p516_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_516) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_516).overflow = false
    rw [c1p516_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_516) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_516).overflow = false
    rw [c1p516_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_516) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_516).overflow = false
    rw [c1p516_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_516) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_516).overflow = false
    rw [c1p516_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_516) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_516).overflow = false
    rw [c1p516_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_516) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_516).overflow = false
    rw [c1p516_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_516) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_516).overflow = false
    rw [c1p516_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_516) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_516).overflow = false
    rw [c1p516_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_516) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_516).overflow = false
    rw [c1p516_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_516) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_516).overflow = false
    rw [c1p516_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_516) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_516).overflow = false
    rw [c1p516_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_516) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_516).overflow = false
    rw [c1p516_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_516) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_516).overflow = false
    rw [c1p516_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 517. -/
def start_1_517 : Level := canon clock1 517

checkpoints c1p517 := sched1 from start_1_517

theorem period_1_517 : Period clock1 517 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_517 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p517_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_517) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_517).overflow = false
    rw [c1p517_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_517) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_517).overflow = false
    rw [c1p517_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_517) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_517).overflow = false
    rw [c1p517_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_517) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_517).overflow = false
    rw [c1p517_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_517) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_517).overflow = false
    rw [c1p517_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_517) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_517).overflow = false
    rw [c1p517_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_517) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_517).overflow = false
    rw [c1p517_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_517) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_517).overflow = false
    rw [c1p517_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_517) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_517).overflow = false
    rw [c1p517_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_517) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_517).overflow = false
    rw [c1p517_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_517) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_517).overflow = false
    rw [c1p517_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_517) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_517).overflow = false
    rw [c1p517_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_517) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_517).overflow = false
    rw [c1p517_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 518. -/
def start_1_518 : Level := canon clock1 518

checkpoints c1p518 := sched1 from start_1_518

theorem period_1_518 : Period clock1 518 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_518 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p518_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_518) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_518).overflow = false
    rw [c1p518_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_518) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_518).overflow = false
    rw [c1p518_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_518) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_518).overflow = false
    rw [c1p518_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_518) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_518).overflow = false
    rw [c1p518_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_518) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_518).overflow = false
    rw [c1p518_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_518) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_518).overflow = false
    rw [c1p518_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_518) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_518).overflow = false
    rw [c1p518_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_518) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_518).overflow = false
    rw [c1p518_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_518) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_518).overflow = false
    rw [c1p518_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_518) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_518).overflow = false
    rw [c1p518_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_518) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_518).overflow = false
    rw [c1p518_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_518) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_518).overflow = false
    rw [c1p518_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_518) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_518).overflow = false
    rw [c1p518_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 519. -/
def start_1_519 : Level := canon clock1 519

checkpoints c1p519 := sched1 from start_1_519

theorem period_1_519 : Period clock1 519 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_519 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p519_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_519) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_519).overflow = false
    rw [c1p519_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_519) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_519).overflow = false
    rw [c1p519_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_519) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_519).overflow = false
    rw [c1p519_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_519) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_519).overflow = false
    rw [c1p519_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_519) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_519).overflow = false
    rw [c1p519_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_519) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_519).overflow = false
    rw [c1p519_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_519) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_519).overflow = false
    rw [c1p519_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_519) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_519).overflow = false
    rw [c1p519_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_519) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_519).overflow = false
    rw [c1p519_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_519) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_519).overflow = false
    rw [c1p519_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_519) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_519).overflow = false
    rw [c1p519_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_519) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_519).overflow = false
    rw [c1p519_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_519) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_519).overflow = false
    rw [c1p519_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 520. -/
def start_1_520 : Level := canon clock1 520

checkpoints c1p520 := sched1 from start_1_520

theorem period_1_520 : Period clock1 520 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_520 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p520_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_520) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_520).overflow = false
    rw [c1p520_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_520) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_520).overflow = false
    rw [c1p520_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_520) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_520).overflow = false
    rw [c1p520_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_520) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_520).overflow = false
    rw [c1p520_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_520) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_520).overflow = false
    rw [c1p520_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_520) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_520).overflow = false
    rw [c1p520_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_520) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_520).overflow = false
    rw [c1p520_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_520) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_520).overflow = false
    rw [c1p520_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_520) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_520).overflow = false
    rw [c1p520_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_520) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_520).overflow = false
    rw [c1p520_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_520) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_520).overflow = false
    rw [c1p520_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_520) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_520).overflow = false
    rw [c1p520_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_520) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_520).overflow = false
    rw [c1p520_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 521. -/
def start_1_521 : Level := canon clock1 521

checkpoints c1p521 := sched1 from start_1_521

theorem period_1_521 : Period clock1 521 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_521 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p521_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_521) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_521).overflow = false
    rw [c1p521_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_521) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_521).overflow = false
    rw [c1p521_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_521) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_521).overflow = false
    rw [c1p521_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_521) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_521).overflow = false
    rw [c1p521_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_521) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_521).overflow = false
    rw [c1p521_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_521) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_521).overflow = false
    rw [c1p521_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_521) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_521).overflow = false
    rw [c1p521_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_521) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_521).overflow = false
    rw [c1p521_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_521) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_521).overflow = false
    rw [c1p521_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_521) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_521).overflow = false
    rw [c1p521_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_521) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_521).overflow = false
    rw [c1p521_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_521) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_521).overflow = false
    rw [c1p521_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_521) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_521).overflow = false
    rw [c1p521_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 522. -/
def start_1_522 : Level := canon clock1 522

checkpoints c1p522 := sched1 from start_1_522

theorem period_1_522 : Period clock1 522 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_522 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p522_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_522) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_522).overflow = false
    rw [c1p522_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_522) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_522).overflow = false
    rw [c1p522_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_522) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_522).overflow = false
    rw [c1p522_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_522) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_522).overflow = false
    rw [c1p522_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_522) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_522).overflow = false
    rw [c1p522_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_522) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_522).overflow = false
    rw [c1p522_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_522) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_522).overflow = false
    rw [c1p522_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_522) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_522).overflow = false
    rw [c1p522_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_522) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_522).overflow = false
    rw [c1p522_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_522) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_522).overflow = false
    rw [c1p522_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_522) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_522).overflow = false
    rw [c1p522_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_522) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_522).overflow = false
    rw [c1p522_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_522) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_522).overflow = false
    rw [c1p522_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 523. -/
def start_1_523 : Level := canon clock1 523

checkpoints c1p523 := sched1 from start_1_523

theorem period_1_523 : Period clock1 523 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_523 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p523_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_523) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_523).overflow = false
    rw [c1p523_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_523) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_523).overflow = false
    rw [c1p523_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_523) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_523).overflow = false
    rw [c1p523_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_523) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_523).overflow = false
    rw [c1p523_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_523) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_523).overflow = false
    rw [c1p523_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_523) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_523).overflow = false
    rw [c1p523_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_523) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_523).overflow = false
    rw [c1p523_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_523) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_523).overflow = false
    rw [c1p523_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_523) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_523).overflow = false
    rw [c1p523_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_523) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_523).overflow = false
    rw [c1p523_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_523) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_523).overflow = false
    rw [c1p523_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_523) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_523).overflow = false
    rw [c1p523_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_523) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_523).overflow = false
    rw [c1p523_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 524. -/
def start_1_524 : Level := canon clock1 524

checkpoints c1p524 := sched1 from start_1_524

theorem period_1_524 : Period clock1 524 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_524 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p524_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_524) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_524).overflow = false
    rw [c1p524_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_524) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_524).overflow = false
    rw [c1p524_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_524) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_524).overflow = false
    rw [c1p524_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_524) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_524).overflow = false
    rw [c1p524_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_524) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_524).overflow = false
    rw [c1p524_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_524) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_524).overflow = false
    rw [c1p524_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_524) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_524).overflow = false
    rw [c1p524_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_524) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_524).overflow = false
    rw [c1p524_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_524) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_524).overflow = false
    rw [c1p524_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_524) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_524).overflow = false
    rw [c1p524_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_524) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_524).overflow = false
    rw [c1p524_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_524) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_524).overflow = false
    rw [c1p524_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_524) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_524).overflow = false
    rw [c1p524_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 525. -/
def start_1_525 : Level := canon clock1 525

checkpoints c1p525 := sched1 from start_1_525

theorem period_1_525 : Period clock1 525 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_525 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p525_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_525) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_525).overflow = false
    rw [c1p525_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_525) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_525).overflow = false
    rw [c1p525_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_525) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_525).overflow = false
    rw [c1p525_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_525) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_525).overflow = false
    rw [c1p525_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_525) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_525).overflow = false
    rw [c1p525_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_525) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_525).overflow = false
    rw [c1p525_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_525) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_525).overflow = false
    rw [c1p525_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_525) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_525).overflow = false
    rw [c1p525_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_525) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_525).overflow = false
    rw [c1p525_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_525) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_525).overflow = false
    rw [c1p525_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_525) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_525).overflow = false
    rw [c1p525_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_525) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_525).overflow = false
    rw [c1p525_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_525) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_525).overflow = false
    rw [c1p525_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 526. -/
def start_1_526 : Level := canon clock1 526

checkpoints c1p526 := sched1 from start_1_526

theorem period_1_526 : Period clock1 526 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_526 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p526_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_526) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_526).overflow = false
    rw [c1p526_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_526) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_526).overflow = false
    rw [c1p526_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_526) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_526).overflow = false
    rw [c1p526_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_526) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_526).overflow = false
    rw [c1p526_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_526) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_526).overflow = false
    rw [c1p526_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_526) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_526).overflow = false
    rw [c1p526_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_526) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_526).overflow = false
    rw [c1p526_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_526) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_526).overflow = false
    rw [c1p526_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_526) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_526).overflow = false
    rw [c1p526_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_526) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_526).overflow = false
    rw [c1p526_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_526) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_526).overflow = false
    rw [c1p526_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_526) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_526).overflow = false
    rw [c1p526_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_526) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_526).overflow = false
    rw [c1p526_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 527. -/
def start_1_527 : Level := canon clock1 527

checkpoints c1p527 := sched1 from start_1_527

theorem period_1_527 : Period clock1 527 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_527 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p527_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_527) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_527).overflow = false
    rw [c1p527_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_527) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_527).overflow = false
    rw [c1p527_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_527) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_527).overflow = false
    rw [c1p527_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_527) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_527).overflow = false
    rw [c1p527_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_527) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_527).overflow = false
    rw [c1p527_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_527) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_527).overflow = false
    rw [c1p527_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_527) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_527).overflow = false
    rw [c1p527_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_527) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_527).overflow = false
    rw [c1p527_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_527) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_527).overflow = false
    rw [c1p527_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_527) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_527).overflow = false
    rw [c1p527_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_527) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_527).overflow = false
    rw [c1p527_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_527) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_527).overflow = false
    rw [c1p527_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_527) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_527).overflow = false
    rw [c1p527_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 528. -/
def start_1_528 : Level := canon clock1 528

checkpoints c1p528 := sched1 from start_1_528

theorem period_1_528 : Period clock1 528 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_528 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p528_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_528) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_528).overflow = false
    rw [c1p528_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_528) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_528).overflow = false
    rw [c1p528_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_528) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_528).overflow = false
    rw [c1p528_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_528) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_528).overflow = false
    rw [c1p528_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_528) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_528).overflow = false
    rw [c1p528_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_528) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_528).overflow = false
    rw [c1p528_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_528) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_528).overflow = false
    rw [c1p528_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_528) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_528).overflow = false
    rw [c1p528_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_528) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_528).overflow = false
    rw [c1p528_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_528) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_528).overflow = false
    rw [c1p528_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_528) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_528).overflow = false
    rw [c1p528_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_528) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_528).overflow = false
    rw [c1p528_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_528) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_528).overflow = false
    rw [c1p528_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 529. -/
def start_1_529 : Level := canon clock1 529

checkpoints c1p529 := sched1 from start_1_529

theorem period_1_529 : Period clock1 529 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_529 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p529_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_529) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_529).overflow = false
    rw [c1p529_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_529) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_529).overflow = false
    rw [c1p529_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_529) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_529).overflow = false
    rw [c1p529_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_529) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_529).overflow = false
    rw [c1p529_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_529) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_529).overflow = false
    rw [c1p529_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_529) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_529).overflow = false
    rw [c1p529_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_529) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_529).overflow = false
    rw [c1p529_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_529) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_529).overflow = false
    rw [c1p529_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_529) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_529).overflow = false
    rw [c1p529_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_529) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_529).overflow = false
    rw [c1p529_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_529) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_529).overflow = false
    rw [c1p529_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_529) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_529).overflow = false
    rw [c1p529_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_529) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_529).overflow = false
    rw [c1p529_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 530. -/
def start_1_530 : Level := canon clock1 530

checkpoints c1p530 := sched1 from start_1_530

theorem period_1_530 : Period clock1 530 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_530 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p530_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_530) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_530).overflow = false
    rw [c1p530_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_530) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_530).overflow = false
    rw [c1p530_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_530) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_530).overflow = false
    rw [c1p530_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_530) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_530).overflow = false
    rw [c1p530_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_530) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_530).overflow = false
    rw [c1p530_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_530) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_530).overflow = false
    rw [c1p530_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_530) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_530).overflow = false
    rw [c1p530_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_530) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_530).overflow = false
    rw [c1p530_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_530) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_530).overflow = false
    rw [c1p530_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_530) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_530).overflow = false
    rw [c1p530_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_530) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_530).overflow = false
    rw [c1p530_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_530) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_530).overflow = false
    rw [c1p530_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_530) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_530).overflow = false
    rw [c1p530_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 531. -/
def start_1_531 : Level := canon clock1 531

checkpoints c1p531 := sched1 from start_1_531

theorem period_1_531 : Period clock1 531 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_531 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p531_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_531) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_531).overflow = false
    rw [c1p531_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_531) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_531).overflow = false
    rw [c1p531_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_531) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_531).overflow = false
    rw [c1p531_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_531) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_531).overflow = false
    rw [c1p531_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_531) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_531).overflow = false
    rw [c1p531_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_531) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_531).overflow = false
    rw [c1p531_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_531) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_531).overflow = false
    rw [c1p531_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_531) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_531).overflow = false
    rw [c1p531_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_531) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_531).overflow = false
    rw [c1p531_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_531) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_531).overflow = false
    rw [c1p531_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_531) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_531).overflow = false
    rw [c1p531_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_531) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_531).overflow = false
    rw [c1p531_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_531) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_531).overflow = false
    rw [c1p531_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 532. -/
def start_1_532 : Level := canon clock1 532

checkpoints c1p532 := sched1 from start_1_532

theorem period_1_532 : Period clock1 532 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_532 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p532_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_532) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_532).overflow = false
    rw [c1p532_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_532) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_532).overflow = false
    rw [c1p532_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_532) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_532).overflow = false
    rw [c1p532_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_532) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_532).overflow = false
    rw [c1p532_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_532) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_532).overflow = false
    rw [c1p532_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_532) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_532).overflow = false
    rw [c1p532_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_532) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_532).overflow = false
    rw [c1p532_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_532) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_532).overflow = false
    rw [c1p532_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_532) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_532).overflow = false
    rw [c1p532_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_532) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_532).overflow = false
    rw [c1p532_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_532) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_532).overflow = false
    rw [c1p532_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_532) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_532).overflow = false
    rw [c1p532_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_532) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_532).overflow = false
    rw [c1p532_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 533. -/
def start_1_533 : Level := canon clock1 533

checkpoints c1p533 := sched1 from start_1_533

theorem period_1_533 : Period clock1 533 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_533 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p533_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_533) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_533).overflow = false
    rw [c1p533_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_533) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_533).overflow = false
    rw [c1p533_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_533) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_533).overflow = false
    rw [c1p533_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_533) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_533).overflow = false
    rw [c1p533_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_533) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_533).overflow = false
    rw [c1p533_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_533) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_533).overflow = false
    rw [c1p533_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_533) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_533).overflow = false
    rw [c1p533_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_533) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_533).overflow = false
    rw [c1p533_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_533) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_533).overflow = false
    rw [c1p533_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_533) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_533).overflow = false
    rw [c1p533_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_533) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_533).overflow = false
    rw [c1p533_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_533) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_533).overflow = false
    rw [c1p533_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_533) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_533).overflow = false
    rw [c1p533_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 534. -/
def start_1_534 : Level := canon clock1 534

checkpoints c1p534 := sched1 from start_1_534

theorem period_1_534 : Period clock1 534 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_534 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p534_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_534) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_534).overflow = false
    rw [c1p534_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_534) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_534).overflow = false
    rw [c1p534_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_534) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_534).overflow = false
    rw [c1p534_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_534) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_534).overflow = false
    rw [c1p534_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_534) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_534).overflow = false
    rw [c1p534_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_534) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_534).overflow = false
    rw [c1p534_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_534) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_534).overflow = false
    rw [c1p534_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_534) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_534).overflow = false
    rw [c1p534_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_534) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_534).overflow = false
    rw [c1p534_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_534) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_534).overflow = false
    rw [c1p534_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_534) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_534).overflow = false
    rw [c1p534_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_534) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_534).overflow = false
    rw [c1p534_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_534) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_534).overflow = false
    rw [c1p534_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 535. -/
def start_1_535 : Level := canon clock1 535

checkpoints c1p535 := sched1 from start_1_535

theorem period_1_535 : Period clock1 535 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_535 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p535_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_535) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_535).overflow = false
    rw [c1p535_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_535) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_535).overflow = false
    rw [c1p535_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_535) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_535).overflow = false
    rw [c1p535_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_535) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_535).overflow = false
    rw [c1p535_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_535) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_535).overflow = false
    rw [c1p535_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_535) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_535).overflow = false
    rw [c1p535_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_535) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_535).overflow = false
    rw [c1p535_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_535) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_535).overflow = false
    rw [c1p535_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_535) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_535).overflow = false
    rw [c1p535_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_535) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_535).overflow = false
    rw [c1p535_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_535) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_535).overflow = false
    rw [c1p535_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_535) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_535).overflow = false
    rw [c1p535_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_535) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_535).overflow = false
    rw [c1p535_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 536. -/
def start_1_536 : Level := canon clock1 536

checkpoints c1p536 := sched1 from start_1_536

theorem period_1_536 : Period clock1 536 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_536 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p536_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_536) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_536).overflow = false
    rw [c1p536_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_536) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_536).overflow = false
    rw [c1p536_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_536) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_536).overflow = false
    rw [c1p536_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_536) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_536).overflow = false
    rw [c1p536_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_536) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_536).overflow = false
    rw [c1p536_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_536) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_536).overflow = false
    rw [c1p536_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_536) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_536).overflow = false
    rw [c1p536_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_536) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_536).overflow = false
    rw [c1p536_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_536) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_536).overflow = false
    rw [c1p536_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_536) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_536).overflow = false
    rw [c1p536_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_536) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_536).overflow = false
    rw [c1p536_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_536) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_536).overflow = false
    rw [c1p536_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_536) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_536).overflow = false
    rw [c1p536_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 537. -/
def start_1_537 : Level := canon clock1 537

checkpoints c1p537 := sched1 from start_1_537

theorem period_1_537 : Period clock1 537 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_537 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p537_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_537) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_537).overflow = false
    rw [c1p537_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_537) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_537).overflow = false
    rw [c1p537_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_537) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_537).overflow = false
    rw [c1p537_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_537) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_537).overflow = false
    rw [c1p537_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_537) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_537).overflow = false
    rw [c1p537_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_537) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_537).overflow = false
    rw [c1p537_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_537) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_537).overflow = false
    rw [c1p537_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_537) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_537).overflow = false
    rw [c1p537_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_537) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_537).overflow = false
    rw [c1p537_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_537) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_537).overflow = false
    rw [c1p537_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_537) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_537).overflow = false
    rw [c1p537_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_537) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_537).overflow = false
    rw [c1p537_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_537) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_537).overflow = false
    rw [c1p537_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 538. -/
def start_1_538 : Level := canon clock1 538

checkpoints c1p538 := sched1 from start_1_538

theorem period_1_538 : Period clock1 538 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_538 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p538_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_538) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_538).overflow = false
    rw [c1p538_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_538) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_538).overflow = false
    rw [c1p538_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_538) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_538).overflow = false
    rw [c1p538_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_538) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_538).overflow = false
    rw [c1p538_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_538) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_538).overflow = false
    rw [c1p538_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_538) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_538).overflow = false
    rw [c1p538_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_538) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_538).overflow = false
    rw [c1p538_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_538) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_538).overflow = false
    rw [c1p538_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_538) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_538).overflow = false
    rw [c1p538_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_538) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_538).overflow = false
    rw [c1p538_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_538) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_538).overflow = false
    rw [c1p538_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_538) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_538).overflow = false
    rw [c1p538_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_538) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_538).overflow = false
    rw [c1p538_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 539. -/
def start_1_539 : Level := canon clock1 539

checkpoints c1p539 := sched1 from start_1_539

theorem period_1_539 : Period clock1 539 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_539 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p539_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_539) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_539).overflow = false
    rw [c1p539_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_539) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_539).overflow = false
    rw [c1p539_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_539) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_539).overflow = false
    rw [c1p539_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_539) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_539).overflow = false
    rw [c1p539_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_539) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_539).overflow = false
    rw [c1p539_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_539) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_539).overflow = false
    rw [c1p539_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_539) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_539).overflow = false
    rw [c1p539_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_539) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_539).overflow = false
    rw [c1p539_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_539) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_539).overflow = false
    rw [c1p539_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_539) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_539).overflow = false
    rw [c1p539_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_539) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_539).overflow = false
    rw [c1p539_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_539) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_539).overflow = false
    rw [c1p539_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_539) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_539).overflow = false
    rw [c1p539_run_13]
    circuit_decide

theorem periods_1_510 (j : ℕ) (h1 : 510 ≤ j) (h2 : j < 540) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_510, period_1_511, period_1_512, period_1_513, period_1_514, period_1_515,
    period_1_516, period_1_517, period_1_518, period_1_519, period_1_520, period_1_521,
    period_1_522, period_1_523, period_1_524, period_1_525, period_1_526, period_1_527,
    period_1_528, period_1_529, period_1_530, period_1_531, period_1_532, period_1_533,
    period_1_534, period_1_535, period_1_536, period_1_537, period_1_538, period_1_539]

assert_standard_axioms periods_1_510

end Redstone.Exhaustive.HopperClock
