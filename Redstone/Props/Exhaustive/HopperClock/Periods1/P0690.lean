import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `690 ≤ j < 720` (`periods_1_690`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 690. -/
def start_1_690 : Level := canon clock1 690

checkpoints c1p690 := sched1 from start_1_690

theorem period_1_690 : Period clock1 690 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_690 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p690_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_690) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_690).overflow = false
    rw [c1p690_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_690) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_690).overflow = false
    rw [c1p690_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_690) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_690).overflow = false
    rw [c1p690_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_690) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_690).overflow = false
    rw [c1p690_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_690) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_690).overflow = false
    rw [c1p690_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_690) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_690).overflow = false
    rw [c1p690_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_690) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_690).overflow = false
    rw [c1p690_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_690) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_690).overflow = false
    rw [c1p690_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_690) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_690).overflow = false
    rw [c1p690_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_690) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_690).overflow = false
    rw [c1p690_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_690) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_690).overflow = false
    rw [c1p690_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_690) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_690).overflow = false
    rw [c1p690_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_690) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_690).overflow = false
    rw [c1p690_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 691. -/
def start_1_691 : Level := canon clock1 691

checkpoints c1p691 := sched1 from start_1_691

theorem period_1_691 : Period clock1 691 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_691 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p691_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_691) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_691).overflow = false
    rw [c1p691_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_691) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_691).overflow = false
    rw [c1p691_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_691) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_691).overflow = false
    rw [c1p691_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_691) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_691).overflow = false
    rw [c1p691_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_691) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_691).overflow = false
    rw [c1p691_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_691) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_691).overflow = false
    rw [c1p691_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_691) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_691).overflow = false
    rw [c1p691_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_691) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_691).overflow = false
    rw [c1p691_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_691) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_691).overflow = false
    rw [c1p691_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_691) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_691).overflow = false
    rw [c1p691_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_691) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_691).overflow = false
    rw [c1p691_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_691) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_691).overflow = false
    rw [c1p691_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_691) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_691).overflow = false
    rw [c1p691_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 692. -/
def start_1_692 : Level := canon clock1 692

checkpoints c1p692 := sched1 from start_1_692

theorem period_1_692 : Period clock1 692 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_692 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p692_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_692) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_692).overflow = false
    rw [c1p692_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_692) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_692).overflow = false
    rw [c1p692_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_692) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_692).overflow = false
    rw [c1p692_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_692) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_692).overflow = false
    rw [c1p692_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_692) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_692).overflow = false
    rw [c1p692_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_692) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_692).overflow = false
    rw [c1p692_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_692) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_692).overflow = false
    rw [c1p692_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_692) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_692).overflow = false
    rw [c1p692_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_692) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_692).overflow = false
    rw [c1p692_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_692) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_692).overflow = false
    rw [c1p692_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_692) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_692).overflow = false
    rw [c1p692_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_692) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_692).overflow = false
    rw [c1p692_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_692) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_692).overflow = false
    rw [c1p692_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 693. -/
def start_1_693 : Level := canon clock1 693

checkpoints c1p693 := sched1 from start_1_693

theorem period_1_693 : Period clock1 693 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_693 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p693_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_693) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_693).overflow = false
    rw [c1p693_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_693) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_693).overflow = false
    rw [c1p693_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_693) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_693).overflow = false
    rw [c1p693_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_693) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_693).overflow = false
    rw [c1p693_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_693) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_693).overflow = false
    rw [c1p693_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_693) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_693).overflow = false
    rw [c1p693_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_693) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_693).overflow = false
    rw [c1p693_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_693) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_693).overflow = false
    rw [c1p693_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_693) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_693).overflow = false
    rw [c1p693_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_693) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_693).overflow = false
    rw [c1p693_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_693) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_693).overflow = false
    rw [c1p693_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_693) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_693).overflow = false
    rw [c1p693_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_693) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_693).overflow = false
    rw [c1p693_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 694. -/
def start_1_694 : Level := canon clock1 694

checkpoints c1p694 := sched1 from start_1_694

theorem period_1_694 : Period clock1 694 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_694 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p694_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_694) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_694).overflow = false
    rw [c1p694_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_694) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_694).overflow = false
    rw [c1p694_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_694) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_694).overflow = false
    rw [c1p694_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_694) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_694).overflow = false
    rw [c1p694_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_694) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_694).overflow = false
    rw [c1p694_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_694) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_694).overflow = false
    rw [c1p694_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_694) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_694).overflow = false
    rw [c1p694_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_694) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_694).overflow = false
    rw [c1p694_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_694) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_694).overflow = false
    rw [c1p694_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_694) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_694).overflow = false
    rw [c1p694_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_694) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_694).overflow = false
    rw [c1p694_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_694) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_694).overflow = false
    rw [c1p694_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_694) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_694).overflow = false
    rw [c1p694_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 695. -/
def start_1_695 : Level := canon clock1 695

checkpoints c1p695 := sched1 from start_1_695

theorem period_1_695 : Period clock1 695 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_695 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p695_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_695) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_695).overflow = false
    rw [c1p695_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_695) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_695).overflow = false
    rw [c1p695_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_695) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_695).overflow = false
    rw [c1p695_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_695) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_695).overflow = false
    rw [c1p695_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_695) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_695).overflow = false
    rw [c1p695_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_695) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_695).overflow = false
    rw [c1p695_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_695) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_695).overflow = false
    rw [c1p695_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_695) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_695).overflow = false
    rw [c1p695_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_695) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_695).overflow = false
    rw [c1p695_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_695) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_695).overflow = false
    rw [c1p695_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_695) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_695).overflow = false
    rw [c1p695_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_695) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_695).overflow = false
    rw [c1p695_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_695) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_695).overflow = false
    rw [c1p695_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 696. -/
def start_1_696 : Level := canon clock1 696

checkpoints c1p696 := sched1 from start_1_696

theorem period_1_696 : Period clock1 696 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_696 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p696_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_696) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_696).overflow = false
    rw [c1p696_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_696) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_696).overflow = false
    rw [c1p696_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_696) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_696).overflow = false
    rw [c1p696_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_696) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_696).overflow = false
    rw [c1p696_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_696) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_696).overflow = false
    rw [c1p696_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_696) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_696).overflow = false
    rw [c1p696_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_696) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_696).overflow = false
    rw [c1p696_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_696) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_696).overflow = false
    rw [c1p696_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_696) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_696).overflow = false
    rw [c1p696_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_696) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_696).overflow = false
    rw [c1p696_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_696) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_696).overflow = false
    rw [c1p696_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_696) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_696).overflow = false
    rw [c1p696_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_696) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_696).overflow = false
    rw [c1p696_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 697. -/
def start_1_697 : Level := canon clock1 697

checkpoints c1p697 := sched1 from start_1_697

theorem period_1_697 : Period clock1 697 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_697 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p697_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_697) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_697).overflow = false
    rw [c1p697_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_697) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_697).overflow = false
    rw [c1p697_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_697) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_697).overflow = false
    rw [c1p697_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_697) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_697).overflow = false
    rw [c1p697_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_697) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_697).overflow = false
    rw [c1p697_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_697) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_697).overflow = false
    rw [c1p697_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_697) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_697).overflow = false
    rw [c1p697_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_697) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_697).overflow = false
    rw [c1p697_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_697) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_697).overflow = false
    rw [c1p697_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_697) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_697).overflow = false
    rw [c1p697_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_697) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_697).overflow = false
    rw [c1p697_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_697) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_697).overflow = false
    rw [c1p697_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_697) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_697).overflow = false
    rw [c1p697_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 698. -/
def start_1_698 : Level := canon clock1 698

checkpoints c1p698 := sched1 from start_1_698

theorem period_1_698 : Period clock1 698 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_698 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p698_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_698) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_698).overflow = false
    rw [c1p698_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_698) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_698).overflow = false
    rw [c1p698_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_698) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_698).overflow = false
    rw [c1p698_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_698) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_698).overflow = false
    rw [c1p698_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_698) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_698).overflow = false
    rw [c1p698_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_698) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_698).overflow = false
    rw [c1p698_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_698) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_698).overflow = false
    rw [c1p698_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_698) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_698).overflow = false
    rw [c1p698_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_698) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_698).overflow = false
    rw [c1p698_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_698) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_698).overflow = false
    rw [c1p698_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_698) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_698).overflow = false
    rw [c1p698_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_698) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_698).overflow = false
    rw [c1p698_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_698) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_698).overflow = false
    rw [c1p698_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 699. -/
def start_1_699 : Level := canon clock1 699

checkpoints c1p699 := sched1 from start_1_699

theorem period_1_699 : Period clock1 699 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_699 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p699_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_699) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_699).overflow = false
    rw [c1p699_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_699) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_699).overflow = false
    rw [c1p699_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_699) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_699).overflow = false
    rw [c1p699_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_699) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_699).overflow = false
    rw [c1p699_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_699) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_699).overflow = false
    rw [c1p699_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_699) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_699).overflow = false
    rw [c1p699_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_699) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_699).overflow = false
    rw [c1p699_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_699) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_699).overflow = false
    rw [c1p699_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_699) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_699).overflow = false
    rw [c1p699_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_699) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_699).overflow = false
    rw [c1p699_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_699) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_699).overflow = false
    rw [c1p699_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_699) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_699).overflow = false
    rw [c1p699_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_699) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_699).overflow = false
    rw [c1p699_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 700. -/
def start_1_700 : Level := canon clock1 700

checkpoints c1p700 := sched1 from start_1_700

theorem period_1_700 : Period clock1 700 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_700 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p700_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_700) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_700).overflow = false
    rw [c1p700_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_700) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_700).overflow = false
    rw [c1p700_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_700) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_700).overflow = false
    rw [c1p700_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_700) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_700).overflow = false
    rw [c1p700_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_700) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_700).overflow = false
    rw [c1p700_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_700) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_700).overflow = false
    rw [c1p700_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_700) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_700).overflow = false
    rw [c1p700_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_700) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_700).overflow = false
    rw [c1p700_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_700) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_700).overflow = false
    rw [c1p700_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_700) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_700).overflow = false
    rw [c1p700_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_700) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_700).overflow = false
    rw [c1p700_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_700) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_700).overflow = false
    rw [c1p700_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_700) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_700).overflow = false
    rw [c1p700_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 701. -/
def start_1_701 : Level := canon clock1 701

checkpoints c1p701 := sched1 from start_1_701

theorem period_1_701 : Period clock1 701 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_701 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p701_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_701) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_701).overflow = false
    rw [c1p701_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_701) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_701).overflow = false
    rw [c1p701_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_701) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_701).overflow = false
    rw [c1p701_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_701) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_701).overflow = false
    rw [c1p701_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_701) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_701).overflow = false
    rw [c1p701_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_701) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_701).overflow = false
    rw [c1p701_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_701) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_701).overflow = false
    rw [c1p701_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_701) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_701).overflow = false
    rw [c1p701_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_701) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_701).overflow = false
    rw [c1p701_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_701) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_701).overflow = false
    rw [c1p701_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_701) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_701).overflow = false
    rw [c1p701_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_701) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_701).overflow = false
    rw [c1p701_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_701) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_701).overflow = false
    rw [c1p701_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 702. -/
def start_1_702 : Level := canon clock1 702

checkpoints c1p702 := sched1 from start_1_702

theorem period_1_702 : Period clock1 702 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_702 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p702_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_702) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_702).overflow = false
    rw [c1p702_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_702) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_702).overflow = false
    rw [c1p702_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_702) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_702).overflow = false
    rw [c1p702_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_702) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_702).overflow = false
    rw [c1p702_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_702) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_702).overflow = false
    rw [c1p702_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_702) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_702).overflow = false
    rw [c1p702_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_702) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_702).overflow = false
    rw [c1p702_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_702) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_702).overflow = false
    rw [c1p702_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_702) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_702).overflow = false
    rw [c1p702_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_702) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_702).overflow = false
    rw [c1p702_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_702) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_702).overflow = false
    rw [c1p702_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_702) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_702).overflow = false
    rw [c1p702_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_702) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_702).overflow = false
    rw [c1p702_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 703. -/
def start_1_703 : Level := canon clock1 703

checkpoints c1p703 := sched1 from start_1_703

theorem period_1_703 : Period clock1 703 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_703 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p703_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_703) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_703).overflow = false
    rw [c1p703_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_703) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_703).overflow = false
    rw [c1p703_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_703) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_703).overflow = false
    rw [c1p703_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_703) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_703).overflow = false
    rw [c1p703_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_703) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_703).overflow = false
    rw [c1p703_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_703) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_703).overflow = false
    rw [c1p703_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_703) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_703).overflow = false
    rw [c1p703_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_703) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_703).overflow = false
    rw [c1p703_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_703) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_703).overflow = false
    rw [c1p703_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_703) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_703).overflow = false
    rw [c1p703_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_703) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_703).overflow = false
    rw [c1p703_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_703) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_703).overflow = false
    rw [c1p703_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_703) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_703).overflow = false
    rw [c1p703_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 704. -/
def start_1_704 : Level := canon clock1 704

checkpoints c1p704 := sched1 from start_1_704

theorem period_1_704 : Period clock1 704 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_704 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p704_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_704) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_704).overflow = false
    rw [c1p704_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_704) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_704).overflow = false
    rw [c1p704_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_704) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_704).overflow = false
    rw [c1p704_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_704) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_704).overflow = false
    rw [c1p704_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_704) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_704).overflow = false
    rw [c1p704_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_704) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_704).overflow = false
    rw [c1p704_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_704) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_704).overflow = false
    rw [c1p704_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_704) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_704).overflow = false
    rw [c1p704_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_704) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_704).overflow = false
    rw [c1p704_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_704) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_704).overflow = false
    rw [c1p704_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_704) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_704).overflow = false
    rw [c1p704_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_704) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_704).overflow = false
    rw [c1p704_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_704) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_704).overflow = false
    rw [c1p704_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 705. -/
def start_1_705 : Level := canon clock1 705

checkpoints c1p705 := sched1 from start_1_705

theorem period_1_705 : Period clock1 705 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_705 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p705_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_705) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_705).overflow = false
    rw [c1p705_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_705) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_705).overflow = false
    rw [c1p705_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_705) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_705).overflow = false
    rw [c1p705_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_705) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_705).overflow = false
    rw [c1p705_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_705) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_705).overflow = false
    rw [c1p705_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_705) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_705).overflow = false
    rw [c1p705_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_705) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_705).overflow = false
    rw [c1p705_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_705) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_705).overflow = false
    rw [c1p705_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_705) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_705).overflow = false
    rw [c1p705_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_705) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_705).overflow = false
    rw [c1p705_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_705) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_705).overflow = false
    rw [c1p705_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_705) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_705).overflow = false
    rw [c1p705_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_705) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_705).overflow = false
    rw [c1p705_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 706. -/
def start_1_706 : Level := canon clock1 706

checkpoints c1p706 := sched1 from start_1_706

theorem period_1_706 : Period clock1 706 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_706 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p706_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_706) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_706).overflow = false
    rw [c1p706_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_706) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_706).overflow = false
    rw [c1p706_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_706) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_706).overflow = false
    rw [c1p706_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_706) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_706).overflow = false
    rw [c1p706_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_706) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_706).overflow = false
    rw [c1p706_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_706) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_706).overflow = false
    rw [c1p706_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_706) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_706).overflow = false
    rw [c1p706_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_706) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_706).overflow = false
    rw [c1p706_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_706) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_706).overflow = false
    rw [c1p706_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_706) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_706).overflow = false
    rw [c1p706_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_706) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_706).overflow = false
    rw [c1p706_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_706) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_706).overflow = false
    rw [c1p706_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_706) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_706).overflow = false
    rw [c1p706_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 707. -/
def start_1_707 : Level := canon clock1 707

checkpoints c1p707 := sched1 from start_1_707

theorem period_1_707 : Period clock1 707 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_707 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p707_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_707) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_707).overflow = false
    rw [c1p707_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_707) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_707).overflow = false
    rw [c1p707_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_707) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_707).overflow = false
    rw [c1p707_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_707) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_707).overflow = false
    rw [c1p707_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_707) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_707).overflow = false
    rw [c1p707_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_707) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_707).overflow = false
    rw [c1p707_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_707) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_707).overflow = false
    rw [c1p707_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_707) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_707).overflow = false
    rw [c1p707_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_707) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_707).overflow = false
    rw [c1p707_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_707) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_707).overflow = false
    rw [c1p707_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_707) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_707).overflow = false
    rw [c1p707_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_707) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_707).overflow = false
    rw [c1p707_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_707) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_707).overflow = false
    rw [c1p707_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 708. -/
def start_1_708 : Level := canon clock1 708

checkpoints c1p708 := sched1 from start_1_708

theorem period_1_708 : Period clock1 708 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_708 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p708_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_708) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_708).overflow = false
    rw [c1p708_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_708) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_708).overflow = false
    rw [c1p708_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_708) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_708).overflow = false
    rw [c1p708_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_708) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_708).overflow = false
    rw [c1p708_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_708) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_708).overflow = false
    rw [c1p708_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_708) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_708).overflow = false
    rw [c1p708_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_708) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_708).overflow = false
    rw [c1p708_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_708) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_708).overflow = false
    rw [c1p708_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_708) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_708).overflow = false
    rw [c1p708_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_708) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_708).overflow = false
    rw [c1p708_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_708) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_708).overflow = false
    rw [c1p708_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_708) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_708).overflow = false
    rw [c1p708_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_708) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_708).overflow = false
    rw [c1p708_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 709. -/
def start_1_709 : Level := canon clock1 709

checkpoints c1p709 := sched1 from start_1_709

theorem period_1_709 : Period clock1 709 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_709 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p709_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_709) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_709).overflow = false
    rw [c1p709_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_709) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_709).overflow = false
    rw [c1p709_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_709) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_709).overflow = false
    rw [c1p709_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_709) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_709).overflow = false
    rw [c1p709_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_709) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_709).overflow = false
    rw [c1p709_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_709) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_709).overflow = false
    rw [c1p709_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_709) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_709).overflow = false
    rw [c1p709_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_709) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_709).overflow = false
    rw [c1p709_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_709) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_709).overflow = false
    rw [c1p709_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_709) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_709).overflow = false
    rw [c1p709_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_709) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_709).overflow = false
    rw [c1p709_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_709) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_709).overflow = false
    rw [c1p709_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_709) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_709).overflow = false
    rw [c1p709_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 710. -/
def start_1_710 : Level := canon clock1 710

checkpoints c1p710 := sched1 from start_1_710

theorem period_1_710 : Period clock1 710 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_710 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p710_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_710) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_710).overflow = false
    rw [c1p710_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_710) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_710).overflow = false
    rw [c1p710_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_710) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_710).overflow = false
    rw [c1p710_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_710) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_710).overflow = false
    rw [c1p710_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_710) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_710).overflow = false
    rw [c1p710_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_710) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_710).overflow = false
    rw [c1p710_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_710) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_710).overflow = false
    rw [c1p710_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_710) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_710).overflow = false
    rw [c1p710_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_710) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_710).overflow = false
    rw [c1p710_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_710) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_710).overflow = false
    rw [c1p710_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_710) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_710).overflow = false
    rw [c1p710_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_710) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_710).overflow = false
    rw [c1p710_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_710) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_710).overflow = false
    rw [c1p710_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 711. -/
def start_1_711 : Level := canon clock1 711

checkpoints c1p711 := sched1 from start_1_711

theorem period_1_711 : Period clock1 711 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_711 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p711_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_711) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_711).overflow = false
    rw [c1p711_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_711) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_711).overflow = false
    rw [c1p711_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_711) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_711).overflow = false
    rw [c1p711_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_711) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_711).overflow = false
    rw [c1p711_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_711) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_711).overflow = false
    rw [c1p711_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_711) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_711).overflow = false
    rw [c1p711_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_711) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_711).overflow = false
    rw [c1p711_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_711) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_711).overflow = false
    rw [c1p711_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_711) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_711).overflow = false
    rw [c1p711_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_711) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_711).overflow = false
    rw [c1p711_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_711) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_711).overflow = false
    rw [c1p711_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_711) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_711).overflow = false
    rw [c1p711_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_711) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_711).overflow = false
    rw [c1p711_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 712. -/
def start_1_712 : Level := canon clock1 712

checkpoints c1p712 := sched1 from start_1_712

theorem period_1_712 : Period clock1 712 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_712 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p712_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_712) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_712).overflow = false
    rw [c1p712_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_712) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_712).overflow = false
    rw [c1p712_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_712) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_712).overflow = false
    rw [c1p712_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_712) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_712).overflow = false
    rw [c1p712_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_712) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_712).overflow = false
    rw [c1p712_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_712) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_712).overflow = false
    rw [c1p712_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_712) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_712).overflow = false
    rw [c1p712_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_712) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_712).overflow = false
    rw [c1p712_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_712) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_712).overflow = false
    rw [c1p712_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_712) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_712).overflow = false
    rw [c1p712_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_712) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_712).overflow = false
    rw [c1p712_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_712) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_712).overflow = false
    rw [c1p712_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_712) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_712).overflow = false
    rw [c1p712_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 713. -/
def start_1_713 : Level := canon clock1 713

checkpoints c1p713 := sched1 from start_1_713

theorem period_1_713 : Period clock1 713 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_713 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p713_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_713) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_713).overflow = false
    rw [c1p713_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_713) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_713).overflow = false
    rw [c1p713_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_713) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_713).overflow = false
    rw [c1p713_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_713) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_713).overflow = false
    rw [c1p713_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_713) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_713).overflow = false
    rw [c1p713_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_713) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_713).overflow = false
    rw [c1p713_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_713) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_713).overflow = false
    rw [c1p713_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_713) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_713).overflow = false
    rw [c1p713_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_713) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_713).overflow = false
    rw [c1p713_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_713) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_713).overflow = false
    rw [c1p713_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_713) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_713).overflow = false
    rw [c1p713_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_713) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_713).overflow = false
    rw [c1p713_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_713) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_713).overflow = false
    rw [c1p713_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 714. -/
def start_1_714 : Level := canon clock1 714

checkpoints c1p714 := sched1 from start_1_714

theorem period_1_714 : Period clock1 714 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_714 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p714_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_714) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_714).overflow = false
    rw [c1p714_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_714) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_714).overflow = false
    rw [c1p714_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_714) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_714).overflow = false
    rw [c1p714_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_714) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_714).overflow = false
    rw [c1p714_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_714) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_714).overflow = false
    rw [c1p714_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_714) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_714).overflow = false
    rw [c1p714_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_714) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_714).overflow = false
    rw [c1p714_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_714) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_714).overflow = false
    rw [c1p714_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_714) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_714).overflow = false
    rw [c1p714_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_714) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_714).overflow = false
    rw [c1p714_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_714) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_714).overflow = false
    rw [c1p714_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_714) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_714).overflow = false
    rw [c1p714_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_714) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_714).overflow = false
    rw [c1p714_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 715. -/
def start_1_715 : Level := canon clock1 715

checkpoints c1p715 := sched1 from start_1_715

theorem period_1_715 : Period clock1 715 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_715 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p715_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_715) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_715).overflow = false
    rw [c1p715_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_715) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_715).overflow = false
    rw [c1p715_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_715) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_715).overflow = false
    rw [c1p715_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_715) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_715).overflow = false
    rw [c1p715_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_715) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_715).overflow = false
    rw [c1p715_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_715) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_715).overflow = false
    rw [c1p715_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_715) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_715).overflow = false
    rw [c1p715_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_715) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_715).overflow = false
    rw [c1p715_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_715) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_715).overflow = false
    rw [c1p715_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_715) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_715).overflow = false
    rw [c1p715_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_715) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_715).overflow = false
    rw [c1p715_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_715) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_715).overflow = false
    rw [c1p715_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_715) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_715).overflow = false
    rw [c1p715_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 716. -/
def start_1_716 : Level := canon clock1 716

checkpoints c1p716 := sched1 from start_1_716

theorem period_1_716 : Period clock1 716 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_716 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p716_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_716) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_716).overflow = false
    rw [c1p716_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_716) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_716).overflow = false
    rw [c1p716_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_716) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_716).overflow = false
    rw [c1p716_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_716) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_716).overflow = false
    rw [c1p716_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_716) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_716).overflow = false
    rw [c1p716_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_716) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_716).overflow = false
    rw [c1p716_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_716) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_716).overflow = false
    rw [c1p716_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_716) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_716).overflow = false
    rw [c1p716_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_716) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_716).overflow = false
    rw [c1p716_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_716) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_716).overflow = false
    rw [c1p716_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_716) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_716).overflow = false
    rw [c1p716_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_716) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_716).overflow = false
    rw [c1p716_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_716) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_716).overflow = false
    rw [c1p716_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 717. -/
def start_1_717 : Level := canon clock1 717

checkpoints c1p717 := sched1 from start_1_717

theorem period_1_717 : Period clock1 717 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_717 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p717_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_717) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_717).overflow = false
    rw [c1p717_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_717) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_717).overflow = false
    rw [c1p717_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_717) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_717).overflow = false
    rw [c1p717_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_717) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_717).overflow = false
    rw [c1p717_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_717) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_717).overflow = false
    rw [c1p717_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_717) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_717).overflow = false
    rw [c1p717_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_717) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_717).overflow = false
    rw [c1p717_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_717) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_717).overflow = false
    rw [c1p717_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_717) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_717).overflow = false
    rw [c1p717_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_717) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_717).overflow = false
    rw [c1p717_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_717) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_717).overflow = false
    rw [c1p717_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_717) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_717).overflow = false
    rw [c1p717_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_717) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_717).overflow = false
    rw [c1p717_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 718. -/
def start_1_718 : Level := canon clock1 718

checkpoints c1p718 := sched1 from start_1_718

theorem period_1_718 : Period clock1 718 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_718 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p718_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_718) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_718).overflow = false
    rw [c1p718_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_718) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_718).overflow = false
    rw [c1p718_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_718) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_718).overflow = false
    rw [c1p718_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_718) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_718).overflow = false
    rw [c1p718_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_718) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_718).overflow = false
    rw [c1p718_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_718) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_718).overflow = false
    rw [c1p718_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_718) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_718).overflow = false
    rw [c1p718_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_718) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_718).overflow = false
    rw [c1p718_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_718) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_718).overflow = false
    rw [c1p718_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_718) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_718).overflow = false
    rw [c1p718_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_718) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_718).overflow = false
    rw [c1p718_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_718) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_718).overflow = false
    rw [c1p718_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_718) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_718).overflow = false
    rw [c1p718_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 719. -/
def start_1_719 : Level := canon clock1 719

checkpoints c1p719 := sched1 from start_1_719

theorem period_1_719 : Period clock1 719 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_719 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p719_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_719) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_719).overflow = false
    rw [c1p719_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_719) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_719).overflow = false
    rw [c1p719_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_719) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_719).overflow = false
    rw [c1p719_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_719) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_719).overflow = false
    rw [c1p719_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_719) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_719).overflow = false
    rw [c1p719_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_719) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_719).overflow = false
    rw [c1p719_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_719) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_719).overflow = false
    rw [c1p719_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_719) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_719).overflow = false
    rw [c1p719_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_719) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_719).overflow = false
    rw [c1p719_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_719) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_719).overflow = false
    rw [c1p719_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_719) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_719).overflow = false
    rw [c1p719_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_719) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_719).overflow = false
    rw [c1p719_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_719) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_719).overflow = false
    rw [c1p719_run_13]
    circuit_decide

theorem periods_1_690 (j : ℕ) (h1 : 690 ≤ j) (h2 : j < 720) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_690, period_1_691, period_1_692, period_1_693, period_1_694, period_1_695,
    period_1_696, period_1_697, period_1_698, period_1_699, period_1_700, period_1_701,
    period_1_702, period_1_703, period_1_704, period_1_705, period_1_706, period_1_707,
    period_1_708, period_1_709, period_1_710, period_1_711, period_1_712, period_1_713,
    period_1_714, period_1_715, period_1_716, period_1_717, period_1_718, period_1_719]

assert_standard_axioms periods_1_690

end Redstone.Exhaustive.HopperClock
