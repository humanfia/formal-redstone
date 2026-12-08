import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `600 ≤ j < 630` (`periods_1_600`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 600. -/
def start_1_600 : Level := canon clock1 600

checkpoints c1p600 := sched1 from start_1_600

theorem period_1_600 : Period clock1 600 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_600 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p600_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_600) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_600).overflow = false
    rw [c1p600_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_600) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_600).overflow = false
    rw [c1p600_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_600) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_600).overflow = false
    rw [c1p600_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_600) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_600).overflow = false
    rw [c1p600_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_600) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_600).overflow = false
    rw [c1p600_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_600) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_600).overflow = false
    rw [c1p600_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_600) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_600).overflow = false
    rw [c1p600_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_600) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_600).overflow = false
    rw [c1p600_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_600) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_600).overflow = false
    rw [c1p600_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_600) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_600).overflow = false
    rw [c1p600_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_600) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_600).overflow = false
    rw [c1p600_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_600) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_600).overflow = false
    rw [c1p600_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_600) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_600).overflow = false
    rw [c1p600_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 601. -/
def start_1_601 : Level := canon clock1 601

checkpoints c1p601 := sched1 from start_1_601

theorem period_1_601 : Period clock1 601 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_601 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p601_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_601) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_601).overflow = false
    rw [c1p601_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_601) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_601).overflow = false
    rw [c1p601_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_601) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_601).overflow = false
    rw [c1p601_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_601) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_601).overflow = false
    rw [c1p601_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_601) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_601).overflow = false
    rw [c1p601_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_601) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_601).overflow = false
    rw [c1p601_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_601) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_601).overflow = false
    rw [c1p601_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_601) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_601).overflow = false
    rw [c1p601_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_601) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_601).overflow = false
    rw [c1p601_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_601) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_601).overflow = false
    rw [c1p601_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_601) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_601).overflow = false
    rw [c1p601_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_601) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_601).overflow = false
    rw [c1p601_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_601) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_601).overflow = false
    rw [c1p601_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 602. -/
def start_1_602 : Level := canon clock1 602

checkpoints c1p602 := sched1 from start_1_602

theorem period_1_602 : Period clock1 602 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_602 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p602_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_602) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_602).overflow = false
    rw [c1p602_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_602) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_602).overflow = false
    rw [c1p602_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_602) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_602).overflow = false
    rw [c1p602_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_602) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_602).overflow = false
    rw [c1p602_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_602) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_602).overflow = false
    rw [c1p602_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_602) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_602).overflow = false
    rw [c1p602_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_602) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_602).overflow = false
    rw [c1p602_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_602) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_602).overflow = false
    rw [c1p602_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_602) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_602).overflow = false
    rw [c1p602_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_602) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_602).overflow = false
    rw [c1p602_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_602) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_602).overflow = false
    rw [c1p602_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_602) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_602).overflow = false
    rw [c1p602_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_602) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_602).overflow = false
    rw [c1p602_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 603. -/
def start_1_603 : Level := canon clock1 603

checkpoints c1p603 := sched1 from start_1_603

theorem period_1_603 : Period clock1 603 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_603 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p603_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_603) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_603).overflow = false
    rw [c1p603_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_603) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_603).overflow = false
    rw [c1p603_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_603) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_603).overflow = false
    rw [c1p603_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_603) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_603).overflow = false
    rw [c1p603_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_603) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_603).overflow = false
    rw [c1p603_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_603) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_603).overflow = false
    rw [c1p603_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_603) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_603).overflow = false
    rw [c1p603_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_603) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_603).overflow = false
    rw [c1p603_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_603) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_603).overflow = false
    rw [c1p603_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_603) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_603).overflow = false
    rw [c1p603_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_603) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_603).overflow = false
    rw [c1p603_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_603) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_603).overflow = false
    rw [c1p603_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_603) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_603).overflow = false
    rw [c1p603_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 604. -/
def start_1_604 : Level := canon clock1 604

checkpoints c1p604 := sched1 from start_1_604

theorem period_1_604 : Period clock1 604 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_604 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p604_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_604) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_604).overflow = false
    rw [c1p604_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_604) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_604).overflow = false
    rw [c1p604_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_604) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_604).overflow = false
    rw [c1p604_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_604) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_604).overflow = false
    rw [c1p604_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_604) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_604).overflow = false
    rw [c1p604_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_604) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_604).overflow = false
    rw [c1p604_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_604) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_604).overflow = false
    rw [c1p604_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_604) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_604).overflow = false
    rw [c1p604_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_604) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_604).overflow = false
    rw [c1p604_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_604) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_604).overflow = false
    rw [c1p604_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_604) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_604).overflow = false
    rw [c1p604_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_604) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_604).overflow = false
    rw [c1p604_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_604) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_604).overflow = false
    rw [c1p604_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 605. -/
def start_1_605 : Level := canon clock1 605

checkpoints c1p605 := sched1 from start_1_605

theorem period_1_605 : Period clock1 605 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_605 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p605_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_605) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_605).overflow = false
    rw [c1p605_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_605) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_605).overflow = false
    rw [c1p605_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_605) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_605).overflow = false
    rw [c1p605_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_605) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_605).overflow = false
    rw [c1p605_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_605) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_605).overflow = false
    rw [c1p605_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_605) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_605).overflow = false
    rw [c1p605_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_605) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_605).overflow = false
    rw [c1p605_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_605) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_605).overflow = false
    rw [c1p605_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_605) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_605).overflow = false
    rw [c1p605_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_605) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_605).overflow = false
    rw [c1p605_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_605) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_605).overflow = false
    rw [c1p605_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_605) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_605).overflow = false
    rw [c1p605_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_605) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_605).overflow = false
    rw [c1p605_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 606. -/
def start_1_606 : Level := canon clock1 606

checkpoints c1p606 := sched1 from start_1_606

theorem period_1_606 : Period clock1 606 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_606 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p606_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_606) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_606).overflow = false
    rw [c1p606_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_606) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_606).overflow = false
    rw [c1p606_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_606) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_606).overflow = false
    rw [c1p606_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_606) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_606).overflow = false
    rw [c1p606_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_606) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_606).overflow = false
    rw [c1p606_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_606) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_606).overflow = false
    rw [c1p606_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_606) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_606).overflow = false
    rw [c1p606_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_606) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_606).overflow = false
    rw [c1p606_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_606) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_606).overflow = false
    rw [c1p606_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_606) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_606).overflow = false
    rw [c1p606_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_606) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_606).overflow = false
    rw [c1p606_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_606) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_606).overflow = false
    rw [c1p606_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_606) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_606).overflow = false
    rw [c1p606_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 607. -/
def start_1_607 : Level := canon clock1 607

checkpoints c1p607 := sched1 from start_1_607

theorem period_1_607 : Period clock1 607 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_607 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p607_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_607) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_607).overflow = false
    rw [c1p607_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_607) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_607).overflow = false
    rw [c1p607_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_607) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_607).overflow = false
    rw [c1p607_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_607) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_607).overflow = false
    rw [c1p607_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_607) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_607).overflow = false
    rw [c1p607_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_607) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_607).overflow = false
    rw [c1p607_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_607) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_607).overflow = false
    rw [c1p607_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_607) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_607).overflow = false
    rw [c1p607_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_607) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_607).overflow = false
    rw [c1p607_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_607) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_607).overflow = false
    rw [c1p607_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_607) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_607).overflow = false
    rw [c1p607_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_607) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_607).overflow = false
    rw [c1p607_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_607) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_607).overflow = false
    rw [c1p607_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 608. -/
def start_1_608 : Level := canon clock1 608

checkpoints c1p608 := sched1 from start_1_608

theorem period_1_608 : Period clock1 608 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_608 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p608_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_608) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_608).overflow = false
    rw [c1p608_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_608) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_608).overflow = false
    rw [c1p608_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_608) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_608).overflow = false
    rw [c1p608_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_608) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_608).overflow = false
    rw [c1p608_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_608) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_608).overflow = false
    rw [c1p608_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_608) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_608).overflow = false
    rw [c1p608_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_608) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_608).overflow = false
    rw [c1p608_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_608) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_608).overflow = false
    rw [c1p608_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_608) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_608).overflow = false
    rw [c1p608_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_608) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_608).overflow = false
    rw [c1p608_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_608) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_608).overflow = false
    rw [c1p608_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_608) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_608).overflow = false
    rw [c1p608_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_608) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_608).overflow = false
    rw [c1p608_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 609. -/
def start_1_609 : Level := canon clock1 609

checkpoints c1p609 := sched1 from start_1_609

theorem period_1_609 : Period clock1 609 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_609 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p609_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_609) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_609).overflow = false
    rw [c1p609_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_609) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_609).overflow = false
    rw [c1p609_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_609) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_609).overflow = false
    rw [c1p609_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_609) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_609).overflow = false
    rw [c1p609_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_609) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_609).overflow = false
    rw [c1p609_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_609) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_609).overflow = false
    rw [c1p609_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_609) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_609).overflow = false
    rw [c1p609_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_609) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_609).overflow = false
    rw [c1p609_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_609) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_609).overflow = false
    rw [c1p609_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_609) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_609).overflow = false
    rw [c1p609_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_609) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_609).overflow = false
    rw [c1p609_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_609) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_609).overflow = false
    rw [c1p609_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_609) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_609).overflow = false
    rw [c1p609_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 610. -/
def start_1_610 : Level := canon clock1 610

checkpoints c1p610 := sched1 from start_1_610

theorem period_1_610 : Period clock1 610 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_610 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p610_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_610) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_610).overflow = false
    rw [c1p610_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_610) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_610).overflow = false
    rw [c1p610_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_610) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_610).overflow = false
    rw [c1p610_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_610) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_610).overflow = false
    rw [c1p610_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_610) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_610).overflow = false
    rw [c1p610_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_610) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_610).overflow = false
    rw [c1p610_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_610) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_610).overflow = false
    rw [c1p610_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_610) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_610).overflow = false
    rw [c1p610_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_610) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_610).overflow = false
    rw [c1p610_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_610) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_610).overflow = false
    rw [c1p610_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_610) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_610).overflow = false
    rw [c1p610_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_610) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_610).overflow = false
    rw [c1p610_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_610) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_610).overflow = false
    rw [c1p610_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 611. -/
def start_1_611 : Level := canon clock1 611

checkpoints c1p611 := sched1 from start_1_611

theorem period_1_611 : Period clock1 611 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_611 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p611_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_611) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_611).overflow = false
    rw [c1p611_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_611) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_611).overflow = false
    rw [c1p611_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_611) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_611).overflow = false
    rw [c1p611_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_611) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_611).overflow = false
    rw [c1p611_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_611) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_611).overflow = false
    rw [c1p611_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_611) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_611).overflow = false
    rw [c1p611_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_611) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_611).overflow = false
    rw [c1p611_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_611) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_611).overflow = false
    rw [c1p611_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_611) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_611).overflow = false
    rw [c1p611_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_611) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_611).overflow = false
    rw [c1p611_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_611) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_611).overflow = false
    rw [c1p611_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_611) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_611).overflow = false
    rw [c1p611_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_611) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_611).overflow = false
    rw [c1p611_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 612. -/
def start_1_612 : Level := canon clock1 612

checkpoints c1p612 := sched1 from start_1_612

theorem period_1_612 : Period clock1 612 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_612 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p612_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_612) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_612).overflow = false
    rw [c1p612_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_612) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_612).overflow = false
    rw [c1p612_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_612) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_612).overflow = false
    rw [c1p612_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_612) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_612).overflow = false
    rw [c1p612_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_612) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_612).overflow = false
    rw [c1p612_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_612) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_612).overflow = false
    rw [c1p612_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_612) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_612).overflow = false
    rw [c1p612_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_612) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_612).overflow = false
    rw [c1p612_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_612) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_612).overflow = false
    rw [c1p612_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_612) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_612).overflow = false
    rw [c1p612_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_612) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_612).overflow = false
    rw [c1p612_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_612) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_612).overflow = false
    rw [c1p612_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_612) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_612).overflow = false
    rw [c1p612_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 613. -/
def start_1_613 : Level := canon clock1 613

checkpoints c1p613 := sched1 from start_1_613

theorem period_1_613 : Period clock1 613 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_613 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p613_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_613) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_613).overflow = false
    rw [c1p613_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_613) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_613).overflow = false
    rw [c1p613_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_613) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_613).overflow = false
    rw [c1p613_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_613) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_613).overflow = false
    rw [c1p613_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_613) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_613).overflow = false
    rw [c1p613_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_613) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_613).overflow = false
    rw [c1p613_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_613) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_613).overflow = false
    rw [c1p613_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_613) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_613).overflow = false
    rw [c1p613_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_613) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_613).overflow = false
    rw [c1p613_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_613) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_613).overflow = false
    rw [c1p613_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_613) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_613).overflow = false
    rw [c1p613_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_613) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_613).overflow = false
    rw [c1p613_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_613) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_613).overflow = false
    rw [c1p613_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 614. -/
def start_1_614 : Level := canon clock1 614

checkpoints c1p614 := sched1 from start_1_614

theorem period_1_614 : Period clock1 614 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_614 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p614_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_614) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_614).overflow = false
    rw [c1p614_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_614) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_614).overflow = false
    rw [c1p614_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_614) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_614).overflow = false
    rw [c1p614_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_614) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_614).overflow = false
    rw [c1p614_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_614) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_614).overflow = false
    rw [c1p614_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_614) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_614).overflow = false
    rw [c1p614_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_614) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_614).overflow = false
    rw [c1p614_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_614) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_614).overflow = false
    rw [c1p614_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_614) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_614).overflow = false
    rw [c1p614_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_614) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_614).overflow = false
    rw [c1p614_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_614) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_614).overflow = false
    rw [c1p614_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_614) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_614).overflow = false
    rw [c1p614_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_614) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_614).overflow = false
    rw [c1p614_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 615. -/
def start_1_615 : Level := canon clock1 615

checkpoints c1p615 := sched1 from start_1_615

theorem period_1_615 : Period clock1 615 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_615 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p615_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_615) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_615).overflow = false
    rw [c1p615_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_615) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_615).overflow = false
    rw [c1p615_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_615) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_615).overflow = false
    rw [c1p615_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_615) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_615).overflow = false
    rw [c1p615_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_615) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_615).overflow = false
    rw [c1p615_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_615) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_615).overflow = false
    rw [c1p615_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_615) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_615).overflow = false
    rw [c1p615_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_615) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_615).overflow = false
    rw [c1p615_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_615) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_615).overflow = false
    rw [c1p615_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_615) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_615).overflow = false
    rw [c1p615_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_615) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_615).overflow = false
    rw [c1p615_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_615) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_615).overflow = false
    rw [c1p615_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_615) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_615).overflow = false
    rw [c1p615_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 616. -/
def start_1_616 : Level := canon clock1 616

checkpoints c1p616 := sched1 from start_1_616

theorem period_1_616 : Period clock1 616 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_616 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p616_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_616) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_616).overflow = false
    rw [c1p616_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_616) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_616).overflow = false
    rw [c1p616_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_616) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_616).overflow = false
    rw [c1p616_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_616) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_616).overflow = false
    rw [c1p616_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_616) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_616).overflow = false
    rw [c1p616_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_616) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_616).overflow = false
    rw [c1p616_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_616) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_616).overflow = false
    rw [c1p616_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_616) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_616).overflow = false
    rw [c1p616_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_616) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_616).overflow = false
    rw [c1p616_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_616) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_616).overflow = false
    rw [c1p616_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_616) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_616).overflow = false
    rw [c1p616_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_616) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_616).overflow = false
    rw [c1p616_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_616) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_616).overflow = false
    rw [c1p616_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 617. -/
def start_1_617 : Level := canon clock1 617

checkpoints c1p617 := sched1 from start_1_617

theorem period_1_617 : Period clock1 617 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_617 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p617_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_617) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_617).overflow = false
    rw [c1p617_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_617) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_617).overflow = false
    rw [c1p617_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_617) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_617).overflow = false
    rw [c1p617_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_617) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_617).overflow = false
    rw [c1p617_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_617) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_617).overflow = false
    rw [c1p617_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_617) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_617).overflow = false
    rw [c1p617_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_617) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_617).overflow = false
    rw [c1p617_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_617) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_617).overflow = false
    rw [c1p617_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_617) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_617).overflow = false
    rw [c1p617_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_617) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_617).overflow = false
    rw [c1p617_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_617) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_617).overflow = false
    rw [c1p617_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_617) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_617).overflow = false
    rw [c1p617_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_617) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_617).overflow = false
    rw [c1p617_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 618. -/
def start_1_618 : Level := canon clock1 618

checkpoints c1p618 := sched1 from start_1_618

theorem period_1_618 : Period clock1 618 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_618 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p618_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_618) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_618).overflow = false
    rw [c1p618_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_618) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_618).overflow = false
    rw [c1p618_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_618) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_618).overflow = false
    rw [c1p618_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_618) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_618).overflow = false
    rw [c1p618_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_618) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_618).overflow = false
    rw [c1p618_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_618) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_618).overflow = false
    rw [c1p618_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_618) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_618).overflow = false
    rw [c1p618_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_618) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_618).overflow = false
    rw [c1p618_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_618) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_618).overflow = false
    rw [c1p618_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_618) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_618).overflow = false
    rw [c1p618_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_618) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_618).overflow = false
    rw [c1p618_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_618) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_618).overflow = false
    rw [c1p618_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_618) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_618).overflow = false
    rw [c1p618_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 619. -/
def start_1_619 : Level := canon clock1 619

checkpoints c1p619 := sched1 from start_1_619

theorem period_1_619 : Period clock1 619 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_619 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p619_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_619) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_619).overflow = false
    rw [c1p619_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_619) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_619).overflow = false
    rw [c1p619_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_619) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_619).overflow = false
    rw [c1p619_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_619) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_619).overflow = false
    rw [c1p619_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_619) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_619).overflow = false
    rw [c1p619_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_619) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_619).overflow = false
    rw [c1p619_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_619) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_619).overflow = false
    rw [c1p619_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_619) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_619).overflow = false
    rw [c1p619_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_619) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_619).overflow = false
    rw [c1p619_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_619) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_619).overflow = false
    rw [c1p619_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_619) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_619).overflow = false
    rw [c1p619_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_619) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_619).overflow = false
    rw [c1p619_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_619) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_619).overflow = false
    rw [c1p619_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 620. -/
def start_1_620 : Level := canon clock1 620

checkpoints c1p620 := sched1 from start_1_620

theorem period_1_620 : Period clock1 620 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_620 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p620_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_620) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_620).overflow = false
    rw [c1p620_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_620) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_620).overflow = false
    rw [c1p620_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_620) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_620).overflow = false
    rw [c1p620_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_620) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_620).overflow = false
    rw [c1p620_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_620) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_620).overflow = false
    rw [c1p620_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_620) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_620).overflow = false
    rw [c1p620_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_620) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_620).overflow = false
    rw [c1p620_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_620) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_620).overflow = false
    rw [c1p620_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_620) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_620).overflow = false
    rw [c1p620_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_620) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_620).overflow = false
    rw [c1p620_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_620) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_620).overflow = false
    rw [c1p620_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_620) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_620).overflow = false
    rw [c1p620_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_620) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_620).overflow = false
    rw [c1p620_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 621. -/
def start_1_621 : Level := canon clock1 621

checkpoints c1p621 := sched1 from start_1_621

theorem period_1_621 : Period clock1 621 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_621 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p621_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_621) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_621).overflow = false
    rw [c1p621_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_621) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_621).overflow = false
    rw [c1p621_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_621) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_621).overflow = false
    rw [c1p621_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_621) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_621).overflow = false
    rw [c1p621_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_621) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_621).overflow = false
    rw [c1p621_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_621) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_621).overflow = false
    rw [c1p621_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_621) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_621).overflow = false
    rw [c1p621_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_621) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_621).overflow = false
    rw [c1p621_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_621) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_621).overflow = false
    rw [c1p621_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_621) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_621).overflow = false
    rw [c1p621_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_621) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_621).overflow = false
    rw [c1p621_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_621) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_621).overflow = false
    rw [c1p621_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_621) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_621).overflow = false
    rw [c1p621_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 622. -/
def start_1_622 : Level := canon clock1 622

checkpoints c1p622 := sched1 from start_1_622

theorem period_1_622 : Period clock1 622 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_622 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p622_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_622) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_622).overflow = false
    rw [c1p622_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_622) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_622).overflow = false
    rw [c1p622_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_622) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_622).overflow = false
    rw [c1p622_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_622) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_622).overflow = false
    rw [c1p622_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_622) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_622).overflow = false
    rw [c1p622_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_622) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_622).overflow = false
    rw [c1p622_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_622) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_622).overflow = false
    rw [c1p622_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_622) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_622).overflow = false
    rw [c1p622_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_622) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_622).overflow = false
    rw [c1p622_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_622) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_622).overflow = false
    rw [c1p622_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_622) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_622).overflow = false
    rw [c1p622_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_622) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_622).overflow = false
    rw [c1p622_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_622) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_622).overflow = false
    rw [c1p622_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 623. -/
def start_1_623 : Level := canon clock1 623

checkpoints c1p623 := sched1 from start_1_623

theorem period_1_623 : Period clock1 623 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_623 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p623_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_623) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_623).overflow = false
    rw [c1p623_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_623) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_623).overflow = false
    rw [c1p623_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_623) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_623).overflow = false
    rw [c1p623_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_623) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_623).overflow = false
    rw [c1p623_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_623) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_623).overflow = false
    rw [c1p623_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_623) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_623).overflow = false
    rw [c1p623_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_623) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_623).overflow = false
    rw [c1p623_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_623) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_623).overflow = false
    rw [c1p623_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_623) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_623).overflow = false
    rw [c1p623_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_623) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_623).overflow = false
    rw [c1p623_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_623) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_623).overflow = false
    rw [c1p623_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_623) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_623).overflow = false
    rw [c1p623_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_623) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_623).overflow = false
    rw [c1p623_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 624. -/
def start_1_624 : Level := canon clock1 624

checkpoints c1p624 := sched1 from start_1_624

theorem period_1_624 : Period clock1 624 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_624 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p624_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_624) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_624).overflow = false
    rw [c1p624_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_624) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_624).overflow = false
    rw [c1p624_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_624) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_624).overflow = false
    rw [c1p624_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_624) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_624).overflow = false
    rw [c1p624_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_624) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_624).overflow = false
    rw [c1p624_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_624) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_624).overflow = false
    rw [c1p624_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_624) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_624).overflow = false
    rw [c1p624_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_624) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_624).overflow = false
    rw [c1p624_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_624) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_624).overflow = false
    rw [c1p624_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_624) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_624).overflow = false
    rw [c1p624_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_624) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_624).overflow = false
    rw [c1p624_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_624) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_624).overflow = false
    rw [c1p624_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_624) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_624).overflow = false
    rw [c1p624_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 625. -/
def start_1_625 : Level := canon clock1 625

checkpoints c1p625 := sched1 from start_1_625

theorem period_1_625 : Period clock1 625 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_625 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p625_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_625) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_625).overflow = false
    rw [c1p625_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_625) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_625).overflow = false
    rw [c1p625_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_625) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_625).overflow = false
    rw [c1p625_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_625) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_625).overflow = false
    rw [c1p625_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_625) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_625).overflow = false
    rw [c1p625_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_625) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_625).overflow = false
    rw [c1p625_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_625) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_625).overflow = false
    rw [c1p625_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_625) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_625).overflow = false
    rw [c1p625_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_625) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_625).overflow = false
    rw [c1p625_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_625) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_625).overflow = false
    rw [c1p625_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_625) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_625).overflow = false
    rw [c1p625_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_625) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_625).overflow = false
    rw [c1p625_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_625) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_625).overflow = false
    rw [c1p625_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 626. -/
def start_1_626 : Level := canon clock1 626

checkpoints c1p626 := sched1 from start_1_626

theorem period_1_626 : Period clock1 626 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_626 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p626_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_626) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_626).overflow = false
    rw [c1p626_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_626) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_626).overflow = false
    rw [c1p626_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_626) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_626).overflow = false
    rw [c1p626_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_626) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_626).overflow = false
    rw [c1p626_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_626) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_626).overflow = false
    rw [c1p626_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_626) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_626).overflow = false
    rw [c1p626_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_626) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_626).overflow = false
    rw [c1p626_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_626) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_626).overflow = false
    rw [c1p626_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_626) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_626).overflow = false
    rw [c1p626_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_626) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_626).overflow = false
    rw [c1p626_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_626) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_626).overflow = false
    rw [c1p626_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_626) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_626).overflow = false
    rw [c1p626_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_626) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_626).overflow = false
    rw [c1p626_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 627. -/
def start_1_627 : Level := canon clock1 627

checkpoints c1p627 := sched1 from start_1_627

theorem period_1_627 : Period clock1 627 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_627 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p627_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_627) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_627).overflow = false
    rw [c1p627_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_627) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_627).overflow = false
    rw [c1p627_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_627) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_627).overflow = false
    rw [c1p627_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_627) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_627).overflow = false
    rw [c1p627_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_627) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_627).overflow = false
    rw [c1p627_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_627) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_627).overflow = false
    rw [c1p627_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_627) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_627).overflow = false
    rw [c1p627_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_627) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_627).overflow = false
    rw [c1p627_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_627) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_627).overflow = false
    rw [c1p627_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_627) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_627).overflow = false
    rw [c1p627_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_627) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_627).overflow = false
    rw [c1p627_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_627) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_627).overflow = false
    rw [c1p627_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_627) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_627).overflow = false
    rw [c1p627_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 628. -/
def start_1_628 : Level := canon clock1 628

checkpoints c1p628 := sched1 from start_1_628

theorem period_1_628 : Period clock1 628 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_628 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p628_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_628) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_628).overflow = false
    rw [c1p628_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_628) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_628).overflow = false
    rw [c1p628_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_628) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_628).overflow = false
    rw [c1p628_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_628) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_628).overflow = false
    rw [c1p628_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_628) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_628).overflow = false
    rw [c1p628_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_628) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_628).overflow = false
    rw [c1p628_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_628) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_628).overflow = false
    rw [c1p628_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_628) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_628).overflow = false
    rw [c1p628_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_628) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_628).overflow = false
    rw [c1p628_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_628) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_628).overflow = false
    rw [c1p628_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_628) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_628).overflow = false
    rw [c1p628_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_628) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_628).overflow = false
    rw [c1p628_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_628) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_628).overflow = false
    rw [c1p628_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 629. -/
def start_1_629 : Level := canon clock1 629

checkpoints c1p629 := sched1 from start_1_629

theorem period_1_629 : Period clock1 629 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_629 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p629_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_629) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_629).overflow = false
    rw [c1p629_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_629) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_629).overflow = false
    rw [c1p629_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_629) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_629).overflow = false
    rw [c1p629_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_629) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_629).overflow = false
    rw [c1p629_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_629) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_629).overflow = false
    rw [c1p629_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_629) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_629).overflow = false
    rw [c1p629_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_629) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_629).overflow = false
    rw [c1p629_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_629) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_629).overflow = false
    rw [c1p629_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_629) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_629).overflow = false
    rw [c1p629_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_629) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_629).overflow = false
    rw [c1p629_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_629) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_629).overflow = false
    rw [c1p629_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_629) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_629).overflow = false
    rw [c1p629_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_629) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_629).overflow = false
    rw [c1p629_run_13]
    circuit_decide

theorem periods_1_600 (j : ℕ) (h1 : 600 ≤ j) (h2 : j < 630) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_600, period_1_601, period_1_602, period_1_603, period_1_604, period_1_605,
    period_1_606, period_1_607, period_1_608, period_1_609, period_1_610, period_1_611,
    period_1_612, period_1_613, period_1_614, period_1_615, period_1_616, period_1_617,
    period_1_618, period_1_619, period_1_620, period_1_621, period_1_622, period_1_623,
    period_1_624, period_1_625, period_1_626, period_1_627, period_1_628, period_1_629]

assert_standard_axioms periods_1_600

end Redstone.Exhaustive.HopperClock
