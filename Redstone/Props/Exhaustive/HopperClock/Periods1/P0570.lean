import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `570 ≤ j < 600` (`periods_1_570`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 570. -/
def start_1_570 : Level := canon clock1 570

checkpoints c1p570 := sched1 from start_1_570

theorem period_1_570 : Period clock1 570 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_570 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p570_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_570) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_570).overflow = false
    rw [c1p570_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_570) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_570).overflow = false
    rw [c1p570_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_570) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_570).overflow = false
    rw [c1p570_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_570) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_570).overflow = false
    rw [c1p570_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_570) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_570).overflow = false
    rw [c1p570_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_570) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_570).overflow = false
    rw [c1p570_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_570) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_570).overflow = false
    rw [c1p570_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_570) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_570).overflow = false
    rw [c1p570_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_570) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_570).overflow = false
    rw [c1p570_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_570) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_570).overflow = false
    rw [c1p570_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_570) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_570).overflow = false
    rw [c1p570_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_570) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_570).overflow = false
    rw [c1p570_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_570) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_570).overflow = false
    rw [c1p570_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 571. -/
def start_1_571 : Level := canon clock1 571

checkpoints c1p571 := sched1 from start_1_571

theorem period_1_571 : Period clock1 571 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_571 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p571_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_571) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_571).overflow = false
    rw [c1p571_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_571) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_571).overflow = false
    rw [c1p571_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_571) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_571).overflow = false
    rw [c1p571_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_571) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_571).overflow = false
    rw [c1p571_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_571) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_571).overflow = false
    rw [c1p571_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_571) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_571).overflow = false
    rw [c1p571_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_571) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_571).overflow = false
    rw [c1p571_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_571) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_571).overflow = false
    rw [c1p571_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_571) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_571).overflow = false
    rw [c1p571_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_571) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_571).overflow = false
    rw [c1p571_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_571) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_571).overflow = false
    rw [c1p571_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_571) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_571).overflow = false
    rw [c1p571_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_571) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_571).overflow = false
    rw [c1p571_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 572. -/
def start_1_572 : Level := canon clock1 572

checkpoints c1p572 := sched1 from start_1_572

theorem period_1_572 : Period clock1 572 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_572 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p572_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_572) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_572).overflow = false
    rw [c1p572_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_572) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_572).overflow = false
    rw [c1p572_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_572) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_572).overflow = false
    rw [c1p572_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_572) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_572).overflow = false
    rw [c1p572_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_572) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_572).overflow = false
    rw [c1p572_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_572) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_572).overflow = false
    rw [c1p572_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_572) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_572).overflow = false
    rw [c1p572_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_572) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_572).overflow = false
    rw [c1p572_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_572) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_572).overflow = false
    rw [c1p572_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_572) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_572).overflow = false
    rw [c1p572_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_572) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_572).overflow = false
    rw [c1p572_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_572) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_572).overflow = false
    rw [c1p572_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_572) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_572).overflow = false
    rw [c1p572_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 573. -/
def start_1_573 : Level := canon clock1 573

checkpoints c1p573 := sched1 from start_1_573

theorem period_1_573 : Period clock1 573 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_573 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p573_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_573) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_573).overflow = false
    rw [c1p573_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_573) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_573).overflow = false
    rw [c1p573_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_573) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_573).overflow = false
    rw [c1p573_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_573) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_573).overflow = false
    rw [c1p573_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_573) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_573).overflow = false
    rw [c1p573_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_573) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_573).overflow = false
    rw [c1p573_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_573) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_573).overflow = false
    rw [c1p573_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_573) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_573).overflow = false
    rw [c1p573_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_573) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_573).overflow = false
    rw [c1p573_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_573) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_573).overflow = false
    rw [c1p573_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_573) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_573).overflow = false
    rw [c1p573_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_573) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_573).overflow = false
    rw [c1p573_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_573) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_573).overflow = false
    rw [c1p573_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 574. -/
def start_1_574 : Level := canon clock1 574

checkpoints c1p574 := sched1 from start_1_574

theorem period_1_574 : Period clock1 574 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_574 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p574_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_574) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_574).overflow = false
    rw [c1p574_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_574) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_574).overflow = false
    rw [c1p574_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_574) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_574).overflow = false
    rw [c1p574_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_574) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_574).overflow = false
    rw [c1p574_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_574) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_574).overflow = false
    rw [c1p574_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_574) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_574).overflow = false
    rw [c1p574_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_574) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_574).overflow = false
    rw [c1p574_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_574) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_574).overflow = false
    rw [c1p574_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_574) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_574).overflow = false
    rw [c1p574_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_574) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_574).overflow = false
    rw [c1p574_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_574) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_574).overflow = false
    rw [c1p574_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_574) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_574).overflow = false
    rw [c1p574_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_574) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_574).overflow = false
    rw [c1p574_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 575. -/
def start_1_575 : Level := canon clock1 575

checkpoints c1p575 := sched1 from start_1_575

theorem period_1_575 : Period clock1 575 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_575 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p575_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_575) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_575).overflow = false
    rw [c1p575_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_575) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_575).overflow = false
    rw [c1p575_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_575) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_575).overflow = false
    rw [c1p575_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_575) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_575).overflow = false
    rw [c1p575_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_575) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_575).overflow = false
    rw [c1p575_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_575) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_575).overflow = false
    rw [c1p575_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_575) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_575).overflow = false
    rw [c1p575_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_575) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_575).overflow = false
    rw [c1p575_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_575) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_575).overflow = false
    rw [c1p575_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_575) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_575).overflow = false
    rw [c1p575_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_575) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_575).overflow = false
    rw [c1p575_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_575) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_575).overflow = false
    rw [c1p575_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_575) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_575).overflow = false
    rw [c1p575_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 576. -/
def start_1_576 : Level := canon clock1 576

checkpoints c1p576 := sched1 from start_1_576

theorem period_1_576 : Period clock1 576 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_576 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p576_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_576) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_576).overflow = false
    rw [c1p576_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_576) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_576).overflow = false
    rw [c1p576_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_576) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_576).overflow = false
    rw [c1p576_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_576) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_576).overflow = false
    rw [c1p576_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_576) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_576).overflow = false
    rw [c1p576_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_576) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_576).overflow = false
    rw [c1p576_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_576) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_576).overflow = false
    rw [c1p576_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_576) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_576).overflow = false
    rw [c1p576_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_576) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_576).overflow = false
    rw [c1p576_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_576) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_576).overflow = false
    rw [c1p576_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_576) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_576).overflow = false
    rw [c1p576_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_576) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_576).overflow = false
    rw [c1p576_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_576) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_576).overflow = false
    rw [c1p576_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 577. -/
def start_1_577 : Level := canon clock1 577

checkpoints c1p577 := sched1 from start_1_577

theorem period_1_577 : Period clock1 577 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_577 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p577_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_577) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_577).overflow = false
    rw [c1p577_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_577) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_577).overflow = false
    rw [c1p577_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_577) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_577).overflow = false
    rw [c1p577_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_577) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_577).overflow = false
    rw [c1p577_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_577) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_577).overflow = false
    rw [c1p577_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_577) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_577).overflow = false
    rw [c1p577_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_577) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_577).overflow = false
    rw [c1p577_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_577) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_577).overflow = false
    rw [c1p577_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_577) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_577).overflow = false
    rw [c1p577_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_577) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_577).overflow = false
    rw [c1p577_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_577) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_577).overflow = false
    rw [c1p577_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_577) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_577).overflow = false
    rw [c1p577_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_577) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_577).overflow = false
    rw [c1p577_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 578. -/
def start_1_578 : Level := canon clock1 578

checkpoints c1p578 := sched1 from start_1_578

theorem period_1_578 : Period clock1 578 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_578 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p578_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_578) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_578).overflow = false
    rw [c1p578_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_578) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_578).overflow = false
    rw [c1p578_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_578) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_578).overflow = false
    rw [c1p578_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_578) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_578).overflow = false
    rw [c1p578_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_578) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_578).overflow = false
    rw [c1p578_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_578) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_578).overflow = false
    rw [c1p578_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_578) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_578).overflow = false
    rw [c1p578_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_578) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_578).overflow = false
    rw [c1p578_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_578) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_578).overflow = false
    rw [c1p578_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_578) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_578).overflow = false
    rw [c1p578_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_578) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_578).overflow = false
    rw [c1p578_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_578) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_578).overflow = false
    rw [c1p578_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_578) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_578).overflow = false
    rw [c1p578_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 579. -/
def start_1_579 : Level := canon clock1 579

checkpoints c1p579 := sched1 from start_1_579

theorem period_1_579 : Period clock1 579 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_579 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p579_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_579) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_579).overflow = false
    rw [c1p579_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_579) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_579).overflow = false
    rw [c1p579_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_579) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_579).overflow = false
    rw [c1p579_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_579) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_579).overflow = false
    rw [c1p579_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_579) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_579).overflow = false
    rw [c1p579_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_579) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_579).overflow = false
    rw [c1p579_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_579) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_579).overflow = false
    rw [c1p579_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_579) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_579).overflow = false
    rw [c1p579_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_579) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_579).overflow = false
    rw [c1p579_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_579) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_579).overflow = false
    rw [c1p579_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_579) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_579).overflow = false
    rw [c1p579_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_579) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_579).overflow = false
    rw [c1p579_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_579) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_579).overflow = false
    rw [c1p579_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 580. -/
def start_1_580 : Level := canon clock1 580

checkpoints c1p580 := sched1 from start_1_580

theorem period_1_580 : Period clock1 580 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_580 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p580_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_580) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_580).overflow = false
    rw [c1p580_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_580) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_580).overflow = false
    rw [c1p580_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_580) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_580).overflow = false
    rw [c1p580_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_580) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_580).overflow = false
    rw [c1p580_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_580) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_580).overflow = false
    rw [c1p580_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_580) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_580).overflow = false
    rw [c1p580_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_580) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_580).overflow = false
    rw [c1p580_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_580) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_580).overflow = false
    rw [c1p580_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_580) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_580).overflow = false
    rw [c1p580_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_580) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_580).overflow = false
    rw [c1p580_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_580) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_580).overflow = false
    rw [c1p580_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_580) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_580).overflow = false
    rw [c1p580_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_580) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_580).overflow = false
    rw [c1p580_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 581. -/
def start_1_581 : Level := canon clock1 581

checkpoints c1p581 := sched1 from start_1_581

theorem period_1_581 : Period clock1 581 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_581 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p581_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_581) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_581).overflow = false
    rw [c1p581_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_581) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_581).overflow = false
    rw [c1p581_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_581) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_581).overflow = false
    rw [c1p581_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_581) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_581).overflow = false
    rw [c1p581_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_581) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_581).overflow = false
    rw [c1p581_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_581) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_581).overflow = false
    rw [c1p581_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_581) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_581).overflow = false
    rw [c1p581_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_581) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_581).overflow = false
    rw [c1p581_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_581) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_581).overflow = false
    rw [c1p581_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_581) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_581).overflow = false
    rw [c1p581_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_581) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_581).overflow = false
    rw [c1p581_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_581) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_581).overflow = false
    rw [c1p581_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_581) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_581).overflow = false
    rw [c1p581_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 582. -/
def start_1_582 : Level := canon clock1 582

checkpoints c1p582 := sched1 from start_1_582

theorem period_1_582 : Period clock1 582 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_582 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p582_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_582) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_582).overflow = false
    rw [c1p582_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_582) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_582).overflow = false
    rw [c1p582_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_582) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_582).overflow = false
    rw [c1p582_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_582) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_582).overflow = false
    rw [c1p582_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_582) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_582).overflow = false
    rw [c1p582_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_582) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_582).overflow = false
    rw [c1p582_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_582) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_582).overflow = false
    rw [c1p582_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_582) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_582).overflow = false
    rw [c1p582_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_582) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_582).overflow = false
    rw [c1p582_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_582) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_582).overflow = false
    rw [c1p582_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_582) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_582).overflow = false
    rw [c1p582_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_582) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_582).overflow = false
    rw [c1p582_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_582) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_582).overflow = false
    rw [c1p582_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 583. -/
def start_1_583 : Level := canon clock1 583

checkpoints c1p583 := sched1 from start_1_583

theorem period_1_583 : Period clock1 583 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_583 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p583_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_583) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_583).overflow = false
    rw [c1p583_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_583) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_583).overflow = false
    rw [c1p583_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_583) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_583).overflow = false
    rw [c1p583_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_583) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_583).overflow = false
    rw [c1p583_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_583) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_583).overflow = false
    rw [c1p583_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_583) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_583).overflow = false
    rw [c1p583_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_583) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_583).overflow = false
    rw [c1p583_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_583) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_583).overflow = false
    rw [c1p583_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_583) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_583).overflow = false
    rw [c1p583_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_583) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_583).overflow = false
    rw [c1p583_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_583) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_583).overflow = false
    rw [c1p583_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_583) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_583).overflow = false
    rw [c1p583_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_583) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_583).overflow = false
    rw [c1p583_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 584. -/
def start_1_584 : Level := canon clock1 584

checkpoints c1p584 := sched1 from start_1_584

theorem period_1_584 : Period clock1 584 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_584 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p584_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_584) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_584).overflow = false
    rw [c1p584_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_584) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_584).overflow = false
    rw [c1p584_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_584) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_584).overflow = false
    rw [c1p584_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_584) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_584).overflow = false
    rw [c1p584_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_584) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_584).overflow = false
    rw [c1p584_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_584) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_584).overflow = false
    rw [c1p584_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_584) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_584).overflow = false
    rw [c1p584_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_584) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_584).overflow = false
    rw [c1p584_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_584) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_584).overflow = false
    rw [c1p584_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_584) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_584).overflow = false
    rw [c1p584_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_584) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_584).overflow = false
    rw [c1p584_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_584) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_584).overflow = false
    rw [c1p584_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_584) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_584).overflow = false
    rw [c1p584_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 585. -/
def start_1_585 : Level := canon clock1 585

checkpoints c1p585 := sched1 from start_1_585

theorem period_1_585 : Period clock1 585 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_585 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p585_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_585) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_585).overflow = false
    rw [c1p585_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_585) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_585).overflow = false
    rw [c1p585_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_585) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_585).overflow = false
    rw [c1p585_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_585) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_585).overflow = false
    rw [c1p585_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_585) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_585).overflow = false
    rw [c1p585_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_585) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_585).overflow = false
    rw [c1p585_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_585) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_585).overflow = false
    rw [c1p585_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_585) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_585).overflow = false
    rw [c1p585_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_585) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_585).overflow = false
    rw [c1p585_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_585) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_585).overflow = false
    rw [c1p585_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_585) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_585).overflow = false
    rw [c1p585_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_585) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_585).overflow = false
    rw [c1p585_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_585) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_585).overflow = false
    rw [c1p585_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 586. -/
def start_1_586 : Level := canon clock1 586

checkpoints c1p586 := sched1 from start_1_586

theorem period_1_586 : Period clock1 586 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_586 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p586_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_586) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_586).overflow = false
    rw [c1p586_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_586) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_586).overflow = false
    rw [c1p586_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_586) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_586).overflow = false
    rw [c1p586_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_586) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_586).overflow = false
    rw [c1p586_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_586) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_586).overflow = false
    rw [c1p586_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_586) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_586).overflow = false
    rw [c1p586_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_586) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_586).overflow = false
    rw [c1p586_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_586) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_586).overflow = false
    rw [c1p586_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_586) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_586).overflow = false
    rw [c1p586_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_586) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_586).overflow = false
    rw [c1p586_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_586) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_586).overflow = false
    rw [c1p586_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_586) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_586).overflow = false
    rw [c1p586_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_586) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_586).overflow = false
    rw [c1p586_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 587. -/
def start_1_587 : Level := canon clock1 587

checkpoints c1p587 := sched1 from start_1_587

theorem period_1_587 : Period clock1 587 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_587 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p587_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_587) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_587).overflow = false
    rw [c1p587_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_587) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_587).overflow = false
    rw [c1p587_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_587) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_587).overflow = false
    rw [c1p587_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_587) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_587).overflow = false
    rw [c1p587_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_587) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_587).overflow = false
    rw [c1p587_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_587) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_587).overflow = false
    rw [c1p587_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_587) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_587).overflow = false
    rw [c1p587_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_587) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_587).overflow = false
    rw [c1p587_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_587) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_587).overflow = false
    rw [c1p587_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_587) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_587).overflow = false
    rw [c1p587_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_587) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_587).overflow = false
    rw [c1p587_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_587) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_587).overflow = false
    rw [c1p587_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_587) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_587).overflow = false
    rw [c1p587_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 588. -/
def start_1_588 : Level := canon clock1 588

checkpoints c1p588 := sched1 from start_1_588

theorem period_1_588 : Period clock1 588 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_588 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p588_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_588) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_588).overflow = false
    rw [c1p588_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_588) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_588).overflow = false
    rw [c1p588_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_588) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_588).overflow = false
    rw [c1p588_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_588) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_588).overflow = false
    rw [c1p588_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_588) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_588).overflow = false
    rw [c1p588_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_588) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_588).overflow = false
    rw [c1p588_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_588) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_588).overflow = false
    rw [c1p588_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_588) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_588).overflow = false
    rw [c1p588_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_588) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_588).overflow = false
    rw [c1p588_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_588) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_588).overflow = false
    rw [c1p588_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_588) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_588).overflow = false
    rw [c1p588_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_588) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_588).overflow = false
    rw [c1p588_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_588) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_588).overflow = false
    rw [c1p588_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 589. -/
def start_1_589 : Level := canon clock1 589

checkpoints c1p589 := sched1 from start_1_589

theorem period_1_589 : Period clock1 589 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_589 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p589_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_589) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_589).overflow = false
    rw [c1p589_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_589) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_589).overflow = false
    rw [c1p589_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_589) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_589).overflow = false
    rw [c1p589_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_589) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_589).overflow = false
    rw [c1p589_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_589) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_589).overflow = false
    rw [c1p589_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_589) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_589).overflow = false
    rw [c1p589_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_589) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_589).overflow = false
    rw [c1p589_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_589) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_589).overflow = false
    rw [c1p589_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_589) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_589).overflow = false
    rw [c1p589_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_589) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_589).overflow = false
    rw [c1p589_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_589) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_589).overflow = false
    rw [c1p589_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_589) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_589).overflow = false
    rw [c1p589_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_589) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_589).overflow = false
    rw [c1p589_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 590. -/
def start_1_590 : Level := canon clock1 590

checkpoints c1p590 := sched1 from start_1_590

theorem period_1_590 : Period clock1 590 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_590 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p590_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_590) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_590).overflow = false
    rw [c1p590_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_590) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_590).overflow = false
    rw [c1p590_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_590) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_590).overflow = false
    rw [c1p590_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_590) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_590).overflow = false
    rw [c1p590_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_590) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_590).overflow = false
    rw [c1p590_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_590) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_590).overflow = false
    rw [c1p590_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_590) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_590).overflow = false
    rw [c1p590_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_590) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_590).overflow = false
    rw [c1p590_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_590) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_590).overflow = false
    rw [c1p590_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_590) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_590).overflow = false
    rw [c1p590_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_590) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_590).overflow = false
    rw [c1p590_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_590) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_590).overflow = false
    rw [c1p590_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_590) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_590).overflow = false
    rw [c1p590_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 591. -/
def start_1_591 : Level := canon clock1 591

checkpoints c1p591 := sched1 from start_1_591

theorem period_1_591 : Period clock1 591 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_591 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p591_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_591) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_591).overflow = false
    rw [c1p591_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_591) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_591).overflow = false
    rw [c1p591_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_591) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_591).overflow = false
    rw [c1p591_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_591) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_591).overflow = false
    rw [c1p591_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_591) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_591).overflow = false
    rw [c1p591_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_591) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_591).overflow = false
    rw [c1p591_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_591) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_591).overflow = false
    rw [c1p591_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_591) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_591).overflow = false
    rw [c1p591_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_591) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_591).overflow = false
    rw [c1p591_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_591) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_591).overflow = false
    rw [c1p591_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_591) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_591).overflow = false
    rw [c1p591_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_591) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_591).overflow = false
    rw [c1p591_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_591) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_591).overflow = false
    rw [c1p591_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 592. -/
def start_1_592 : Level := canon clock1 592

checkpoints c1p592 := sched1 from start_1_592

theorem period_1_592 : Period clock1 592 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_592 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p592_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_592) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_592).overflow = false
    rw [c1p592_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_592) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_592).overflow = false
    rw [c1p592_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_592) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_592).overflow = false
    rw [c1p592_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_592) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_592).overflow = false
    rw [c1p592_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_592) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_592).overflow = false
    rw [c1p592_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_592) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_592).overflow = false
    rw [c1p592_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_592) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_592).overflow = false
    rw [c1p592_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_592) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_592).overflow = false
    rw [c1p592_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_592) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_592).overflow = false
    rw [c1p592_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_592) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_592).overflow = false
    rw [c1p592_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_592) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_592).overflow = false
    rw [c1p592_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_592) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_592).overflow = false
    rw [c1p592_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_592) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_592).overflow = false
    rw [c1p592_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 593. -/
def start_1_593 : Level := canon clock1 593

checkpoints c1p593 := sched1 from start_1_593

theorem period_1_593 : Period clock1 593 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_593 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p593_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_593) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_593).overflow = false
    rw [c1p593_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_593) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_593).overflow = false
    rw [c1p593_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_593) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_593).overflow = false
    rw [c1p593_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_593) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_593).overflow = false
    rw [c1p593_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_593) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_593).overflow = false
    rw [c1p593_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_593) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_593).overflow = false
    rw [c1p593_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_593) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_593).overflow = false
    rw [c1p593_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_593) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_593).overflow = false
    rw [c1p593_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_593) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_593).overflow = false
    rw [c1p593_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_593) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_593).overflow = false
    rw [c1p593_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_593) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_593).overflow = false
    rw [c1p593_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_593) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_593).overflow = false
    rw [c1p593_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_593) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_593).overflow = false
    rw [c1p593_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 594. -/
def start_1_594 : Level := canon clock1 594

checkpoints c1p594 := sched1 from start_1_594

theorem period_1_594 : Period clock1 594 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_594 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p594_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_594) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_594).overflow = false
    rw [c1p594_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_594) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_594).overflow = false
    rw [c1p594_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_594) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_594).overflow = false
    rw [c1p594_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_594) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_594).overflow = false
    rw [c1p594_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_594) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_594).overflow = false
    rw [c1p594_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_594) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_594).overflow = false
    rw [c1p594_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_594) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_594).overflow = false
    rw [c1p594_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_594) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_594).overflow = false
    rw [c1p594_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_594) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_594).overflow = false
    rw [c1p594_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_594) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_594).overflow = false
    rw [c1p594_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_594) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_594).overflow = false
    rw [c1p594_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_594) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_594).overflow = false
    rw [c1p594_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_594) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_594).overflow = false
    rw [c1p594_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 595. -/
def start_1_595 : Level := canon clock1 595

checkpoints c1p595 := sched1 from start_1_595

theorem period_1_595 : Period clock1 595 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_595 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p595_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_595) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_595).overflow = false
    rw [c1p595_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_595) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_595).overflow = false
    rw [c1p595_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_595) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_595).overflow = false
    rw [c1p595_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_595) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_595).overflow = false
    rw [c1p595_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_595) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_595).overflow = false
    rw [c1p595_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_595) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_595).overflow = false
    rw [c1p595_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_595) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_595).overflow = false
    rw [c1p595_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_595) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_595).overflow = false
    rw [c1p595_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_595) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_595).overflow = false
    rw [c1p595_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_595) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_595).overflow = false
    rw [c1p595_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_595) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_595).overflow = false
    rw [c1p595_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_595) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_595).overflow = false
    rw [c1p595_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_595) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_595).overflow = false
    rw [c1p595_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 596. -/
def start_1_596 : Level := canon clock1 596

checkpoints c1p596 := sched1 from start_1_596

theorem period_1_596 : Period clock1 596 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_596 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p596_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_596) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_596).overflow = false
    rw [c1p596_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_596) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_596).overflow = false
    rw [c1p596_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_596) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_596).overflow = false
    rw [c1p596_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_596) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_596).overflow = false
    rw [c1p596_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_596) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_596).overflow = false
    rw [c1p596_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_596) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_596).overflow = false
    rw [c1p596_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_596) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_596).overflow = false
    rw [c1p596_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_596) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_596).overflow = false
    rw [c1p596_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_596) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_596).overflow = false
    rw [c1p596_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_596) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_596).overflow = false
    rw [c1p596_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_596) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_596).overflow = false
    rw [c1p596_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_596) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_596).overflow = false
    rw [c1p596_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_596) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_596).overflow = false
    rw [c1p596_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 597. -/
def start_1_597 : Level := canon clock1 597

checkpoints c1p597 := sched1 from start_1_597

theorem period_1_597 : Period clock1 597 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_597 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p597_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_597) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_597).overflow = false
    rw [c1p597_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_597) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_597).overflow = false
    rw [c1p597_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_597) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_597).overflow = false
    rw [c1p597_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_597) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_597).overflow = false
    rw [c1p597_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_597) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_597).overflow = false
    rw [c1p597_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_597) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_597).overflow = false
    rw [c1p597_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_597) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_597).overflow = false
    rw [c1p597_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_597) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_597).overflow = false
    rw [c1p597_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_597) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_597).overflow = false
    rw [c1p597_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_597) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_597).overflow = false
    rw [c1p597_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_597) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_597).overflow = false
    rw [c1p597_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_597) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_597).overflow = false
    rw [c1p597_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_597) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_597).overflow = false
    rw [c1p597_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 598. -/
def start_1_598 : Level := canon clock1 598

checkpoints c1p598 := sched1 from start_1_598

theorem period_1_598 : Period clock1 598 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_598 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p598_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_598) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_598).overflow = false
    rw [c1p598_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_598) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_598).overflow = false
    rw [c1p598_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_598) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_598).overflow = false
    rw [c1p598_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_598) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_598).overflow = false
    rw [c1p598_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_598) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_598).overflow = false
    rw [c1p598_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_598) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_598).overflow = false
    rw [c1p598_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_598) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_598).overflow = false
    rw [c1p598_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_598) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_598).overflow = false
    rw [c1p598_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_598) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_598).overflow = false
    rw [c1p598_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_598) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_598).overflow = false
    rw [c1p598_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_598) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_598).overflow = false
    rw [c1p598_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_598) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_598).overflow = false
    rw [c1p598_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_598) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_598).overflow = false
    rw [c1p598_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 599. -/
def start_1_599 : Level := canon clock1 599

checkpoints c1p599 := sched1 from start_1_599

theorem period_1_599 : Period clock1 599 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_599 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p599_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_599) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_599).overflow = false
    rw [c1p599_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_599) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_599).overflow = false
    rw [c1p599_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_599) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_599).overflow = false
    rw [c1p599_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_599) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_599).overflow = false
    rw [c1p599_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_599) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_599).overflow = false
    rw [c1p599_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_599) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_599).overflow = false
    rw [c1p599_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_599) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_599).overflow = false
    rw [c1p599_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_599) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_599).overflow = false
    rw [c1p599_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_599) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_599).overflow = false
    rw [c1p599_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_599) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_599).overflow = false
    rw [c1p599_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_599) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_599).overflow = false
    rw [c1p599_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_599) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_599).overflow = false
    rw [c1p599_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_599) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_599).overflow = false
    rw [c1p599_run_13]
    circuit_decide

theorem periods_1_570 (j : ℕ) (h1 : 570 ≤ j) (h2 : j < 600) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_570, period_1_571, period_1_572, period_1_573, period_1_574, period_1_575,
    period_1_576, period_1_577, period_1_578, period_1_579, period_1_580, period_1_581,
    period_1_582, period_1_583, period_1_584, period_1_585, period_1_586, period_1_587,
    period_1_588, period_1_589, period_1_590, period_1_591, period_1_592, period_1_593,
    period_1_594, period_1_595, period_1_596, period_1_597, period_1_598, period_1_599]

assert_standard_axioms periods_1_570

end Redstone.Exhaustive.HopperClock
