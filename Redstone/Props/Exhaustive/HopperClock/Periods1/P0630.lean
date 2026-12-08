import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `630 ≤ j < 660` (`periods_1_630`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 630. -/
def start_1_630 : Level := canon clock1 630

checkpoints c1p630 := sched1 from start_1_630

theorem period_1_630 : Period clock1 630 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_630 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p630_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_630) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_630).overflow = false
    rw [c1p630_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_630) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_630).overflow = false
    rw [c1p630_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_630) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_630).overflow = false
    rw [c1p630_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_630) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_630).overflow = false
    rw [c1p630_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_630) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_630).overflow = false
    rw [c1p630_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_630) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_630).overflow = false
    rw [c1p630_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_630) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_630).overflow = false
    rw [c1p630_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_630) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_630).overflow = false
    rw [c1p630_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_630) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_630).overflow = false
    rw [c1p630_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_630) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_630).overflow = false
    rw [c1p630_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_630) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_630).overflow = false
    rw [c1p630_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_630) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_630).overflow = false
    rw [c1p630_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_630) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_630).overflow = false
    rw [c1p630_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 631. -/
def start_1_631 : Level := canon clock1 631

checkpoints c1p631 := sched1 from start_1_631

theorem period_1_631 : Period clock1 631 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_631 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p631_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_631) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_631).overflow = false
    rw [c1p631_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_631) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_631).overflow = false
    rw [c1p631_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_631) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_631).overflow = false
    rw [c1p631_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_631) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_631).overflow = false
    rw [c1p631_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_631) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_631).overflow = false
    rw [c1p631_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_631) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_631).overflow = false
    rw [c1p631_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_631) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_631).overflow = false
    rw [c1p631_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_631) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_631).overflow = false
    rw [c1p631_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_631) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_631).overflow = false
    rw [c1p631_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_631) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_631).overflow = false
    rw [c1p631_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_631) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_631).overflow = false
    rw [c1p631_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_631) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_631).overflow = false
    rw [c1p631_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_631) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_631).overflow = false
    rw [c1p631_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 632. -/
def start_1_632 : Level := canon clock1 632

checkpoints c1p632 := sched1 from start_1_632

theorem period_1_632 : Period clock1 632 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_632 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p632_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_632) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_632).overflow = false
    rw [c1p632_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_632) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_632).overflow = false
    rw [c1p632_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_632) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_632).overflow = false
    rw [c1p632_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_632) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_632).overflow = false
    rw [c1p632_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_632) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_632).overflow = false
    rw [c1p632_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_632) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_632).overflow = false
    rw [c1p632_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_632) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_632).overflow = false
    rw [c1p632_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_632) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_632).overflow = false
    rw [c1p632_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_632) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_632).overflow = false
    rw [c1p632_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_632) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_632).overflow = false
    rw [c1p632_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_632) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_632).overflow = false
    rw [c1p632_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_632) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_632).overflow = false
    rw [c1p632_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_632) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_632).overflow = false
    rw [c1p632_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 633. -/
def start_1_633 : Level := canon clock1 633

checkpoints c1p633 := sched1 from start_1_633

theorem period_1_633 : Period clock1 633 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_633 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p633_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_633) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_633).overflow = false
    rw [c1p633_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_633) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_633).overflow = false
    rw [c1p633_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_633) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_633).overflow = false
    rw [c1p633_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_633) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_633).overflow = false
    rw [c1p633_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_633) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_633).overflow = false
    rw [c1p633_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_633) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_633).overflow = false
    rw [c1p633_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_633) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_633).overflow = false
    rw [c1p633_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_633) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_633).overflow = false
    rw [c1p633_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_633) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_633).overflow = false
    rw [c1p633_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_633) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_633).overflow = false
    rw [c1p633_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_633) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_633).overflow = false
    rw [c1p633_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_633) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_633).overflow = false
    rw [c1p633_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_633) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_633).overflow = false
    rw [c1p633_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 634. -/
def start_1_634 : Level := canon clock1 634

checkpoints c1p634 := sched1 from start_1_634

theorem period_1_634 : Period clock1 634 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_634 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p634_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_634) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_634).overflow = false
    rw [c1p634_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_634) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_634).overflow = false
    rw [c1p634_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_634) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_634).overflow = false
    rw [c1p634_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_634) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_634).overflow = false
    rw [c1p634_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_634) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_634).overflow = false
    rw [c1p634_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_634) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_634).overflow = false
    rw [c1p634_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_634) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_634).overflow = false
    rw [c1p634_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_634) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_634).overflow = false
    rw [c1p634_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_634) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_634).overflow = false
    rw [c1p634_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_634) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_634).overflow = false
    rw [c1p634_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_634) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_634).overflow = false
    rw [c1p634_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_634) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_634).overflow = false
    rw [c1p634_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_634) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_634).overflow = false
    rw [c1p634_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 635. -/
def start_1_635 : Level := canon clock1 635

checkpoints c1p635 := sched1 from start_1_635

theorem period_1_635 : Period clock1 635 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_635 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p635_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_635) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_635).overflow = false
    rw [c1p635_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_635) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_635).overflow = false
    rw [c1p635_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_635) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_635).overflow = false
    rw [c1p635_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_635) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_635).overflow = false
    rw [c1p635_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_635) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_635).overflow = false
    rw [c1p635_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_635) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_635).overflow = false
    rw [c1p635_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_635) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_635).overflow = false
    rw [c1p635_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_635) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_635).overflow = false
    rw [c1p635_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_635) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_635).overflow = false
    rw [c1p635_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_635) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_635).overflow = false
    rw [c1p635_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_635) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_635).overflow = false
    rw [c1p635_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_635) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_635).overflow = false
    rw [c1p635_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_635) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_635).overflow = false
    rw [c1p635_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 636. -/
def start_1_636 : Level := canon clock1 636

checkpoints c1p636 := sched1 from start_1_636

theorem period_1_636 : Period clock1 636 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_636 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p636_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_636) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_636).overflow = false
    rw [c1p636_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_636) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_636).overflow = false
    rw [c1p636_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_636) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_636).overflow = false
    rw [c1p636_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_636) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_636).overflow = false
    rw [c1p636_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_636) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_636).overflow = false
    rw [c1p636_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_636) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_636).overflow = false
    rw [c1p636_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_636) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_636).overflow = false
    rw [c1p636_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_636) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_636).overflow = false
    rw [c1p636_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_636) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_636).overflow = false
    rw [c1p636_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_636) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_636).overflow = false
    rw [c1p636_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_636) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_636).overflow = false
    rw [c1p636_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_636) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_636).overflow = false
    rw [c1p636_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_636) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_636).overflow = false
    rw [c1p636_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 637. -/
def start_1_637 : Level := canon clock1 637

checkpoints c1p637 := sched1 from start_1_637

theorem period_1_637 : Period clock1 637 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_637 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p637_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_637) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_637).overflow = false
    rw [c1p637_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_637) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_637).overflow = false
    rw [c1p637_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_637) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_637).overflow = false
    rw [c1p637_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_637) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_637).overflow = false
    rw [c1p637_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_637) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_637).overflow = false
    rw [c1p637_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_637) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_637).overflow = false
    rw [c1p637_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_637) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_637).overflow = false
    rw [c1p637_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_637) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_637).overflow = false
    rw [c1p637_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_637) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_637).overflow = false
    rw [c1p637_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_637) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_637).overflow = false
    rw [c1p637_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_637) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_637).overflow = false
    rw [c1p637_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_637) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_637).overflow = false
    rw [c1p637_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_637) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_637).overflow = false
    rw [c1p637_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 638. -/
def start_1_638 : Level := canon clock1 638

checkpoints c1p638 := sched1 from start_1_638

theorem period_1_638 : Period clock1 638 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_638 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p638_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_638) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_638).overflow = false
    rw [c1p638_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_638) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_638).overflow = false
    rw [c1p638_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_638) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_638).overflow = false
    rw [c1p638_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_638) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_638).overflow = false
    rw [c1p638_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_638) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_638).overflow = false
    rw [c1p638_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_638) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_638).overflow = false
    rw [c1p638_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_638) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_638).overflow = false
    rw [c1p638_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_638) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_638).overflow = false
    rw [c1p638_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_638) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_638).overflow = false
    rw [c1p638_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_638) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_638).overflow = false
    rw [c1p638_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_638) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_638).overflow = false
    rw [c1p638_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_638) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_638).overflow = false
    rw [c1p638_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_638) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_638).overflow = false
    rw [c1p638_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 639. -/
def start_1_639 : Level := canon clock1 639

checkpoints c1p639 := sched1 from start_1_639

theorem period_1_639 : Period clock1 639 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_639 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p639_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_639) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_639).overflow = false
    rw [c1p639_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_639) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_639).overflow = false
    rw [c1p639_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_639) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_639).overflow = false
    rw [c1p639_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_639) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_639).overflow = false
    rw [c1p639_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_639) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_639).overflow = false
    rw [c1p639_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_639) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_639).overflow = false
    rw [c1p639_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_639) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_639).overflow = false
    rw [c1p639_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_639) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_639).overflow = false
    rw [c1p639_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_639) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_639).overflow = false
    rw [c1p639_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_639) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_639).overflow = false
    rw [c1p639_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_639) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_639).overflow = false
    rw [c1p639_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_639) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_639).overflow = false
    rw [c1p639_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_639) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_639).overflow = false
    rw [c1p639_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 640. -/
def start_1_640 : Level := canon clock1 640

checkpoints c1p640 := sched1 from start_1_640

theorem period_1_640 : Period clock1 640 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_640 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p640_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_640) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_640).overflow = false
    rw [c1p640_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_640) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_640).overflow = false
    rw [c1p640_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_640) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_640).overflow = false
    rw [c1p640_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_640) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_640).overflow = false
    rw [c1p640_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_640) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_640).overflow = false
    rw [c1p640_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_640) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_640).overflow = false
    rw [c1p640_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_640) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_640).overflow = false
    rw [c1p640_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_640) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_640).overflow = false
    rw [c1p640_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_640) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_640).overflow = false
    rw [c1p640_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_640) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_640).overflow = false
    rw [c1p640_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_640) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_640).overflow = false
    rw [c1p640_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_640) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_640).overflow = false
    rw [c1p640_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_640) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_640).overflow = false
    rw [c1p640_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 641. -/
def start_1_641 : Level := canon clock1 641

checkpoints c1p641 := sched1 from start_1_641

theorem period_1_641 : Period clock1 641 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_641 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p641_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_641) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_641).overflow = false
    rw [c1p641_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_641) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_641).overflow = false
    rw [c1p641_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_641) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_641).overflow = false
    rw [c1p641_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_641) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_641).overflow = false
    rw [c1p641_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_641) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_641).overflow = false
    rw [c1p641_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_641) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_641).overflow = false
    rw [c1p641_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_641) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_641).overflow = false
    rw [c1p641_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_641) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_641).overflow = false
    rw [c1p641_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_641) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_641).overflow = false
    rw [c1p641_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_641) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_641).overflow = false
    rw [c1p641_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_641) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_641).overflow = false
    rw [c1p641_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_641) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_641).overflow = false
    rw [c1p641_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_641) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_641).overflow = false
    rw [c1p641_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 642. -/
def start_1_642 : Level := canon clock1 642

checkpoints c1p642 := sched1 from start_1_642

theorem period_1_642 : Period clock1 642 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_642 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p642_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_642) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_642).overflow = false
    rw [c1p642_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_642) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_642).overflow = false
    rw [c1p642_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_642) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_642).overflow = false
    rw [c1p642_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_642) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_642).overflow = false
    rw [c1p642_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_642) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_642).overflow = false
    rw [c1p642_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_642) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_642).overflow = false
    rw [c1p642_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_642) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_642).overflow = false
    rw [c1p642_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_642) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_642).overflow = false
    rw [c1p642_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_642) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_642).overflow = false
    rw [c1p642_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_642) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_642).overflow = false
    rw [c1p642_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_642) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_642).overflow = false
    rw [c1p642_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_642) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_642).overflow = false
    rw [c1p642_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_642) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_642).overflow = false
    rw [c1p642_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 643. -/
def start_1_643 : Level := canon clock1 643

checkpoints c1p643 := sched1 from start_1_643

theorem period_1_643 : Period clock1 643 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_643 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p643_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_643) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_643).overflow = false
    rw [c1p643_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_643) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_643).overflow = false
    rw [c1p643_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_643) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_643).overflow = false
    rw [c1p643_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_643) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_643).overflow = false
    rw [c1p643_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_643) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_643).overflow = false
    rw [c1p643_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_643) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_643).overflow = false
    rw [c1p643_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_643) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_643).overflow = false
    rw [c1p643_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_643) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_643).overflow = false
    rw [c1p643_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_643) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_643).overflow = false
    rw [c1p643_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_643) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_643).overflow = false
    rw [c1p643_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_643) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_643).overflow = false
    rw [c1p643_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_643) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_643).overflow = false
    rw [c1p643_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_643) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_643).overflow = false
    rw [c1p643_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 644. -/
def start_1_644 : Level := canon clock1 644

checkpoints c1p644 := sched1 from start_1_644

theorem period_1_644 : Period clock1 644 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_644 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p644_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_644) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_644).overflow = false
    rw [c1p644_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_644) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_644).overflow = false
    rw [c1p644_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_644) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_644).overflow = false
    rw [c1p644_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_644) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_644).overflow = false
    rw [c1p644_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_644) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_644).overflow = false
    rw [c1p644_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_644) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_644).overflow = false
    rw [c1p644_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_644) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_644).overflow = false
    rw [c1p644_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_644) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_644).overflow = false
    rw [c1p644_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_644) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_644).overflow = false
    rw [c1p644_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_644) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_644).overflow = false
    rw [c1p644_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_644) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_644).overflow = false
    rw [c1p644_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_644) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_644).overflow = false
    rw [c1p644_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_644) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_644).overflow = false
    rw [c1p644_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 645. -/
def start_1_645 : Level := canon clock1 645

checkpoints c1p645 := sched1 from start_1_645

theorem period_1_645 : Period clock1 645 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_645 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p645_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_645) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_645).overflow = false
    rw [c1p645_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_645) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_645).overflow = false
    rw [c1p645_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_645) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_645).overflow = false
    rw [c1p645_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_645) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_645).overflow = false
    rw [c1p645_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_645) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_645).overflow = false
    rw [c1p645_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_645) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_645).overflow = false
    rw [c1p645_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_645) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_645).overflow = false
    rw [c1p645_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_645) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_645).overflow = false
    rw [c1p645_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_645) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_645).overflow = false
    rw [c1p645_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_645) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_645).overflow = false
    rw [c1p645_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_645) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_645).overflow = false
    rw [c1p645_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_645) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_645).overflow = false
    rw [c1p645_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_645) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_645).overflow = false
    rw [c1p645_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 646. -/
def start_1_646 : Level := canon clock1 646

checkpoints c1p646 := sched1 from start_1_646

theorem period_1_646 : Period clock1 646 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_646 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p646_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_646) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_646).overflow = false
    rw [c1p646_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_646) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_646).overflow = false
    rw [c1p646_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_646) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_646).overflow = false
    rw [c1p646_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_646) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_646).overflow = false
    rw [c1p646_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_646) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_646).overflow = false
    rw [c1p646_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_646) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_646).overflow = false
    rw [c1p646_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_646) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_646).overflow = false
    rw [c1p646_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_646) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_646).overflow = false
    rw [c1p646_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_646) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_646).overflow = false
    rw [c1p646_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_646) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_646).overflow = false
    rw [c1p646_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_646) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_646).overflow = false
    rw [c1p646_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_646) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_646).overflow = false
    rw [c1p646_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_646) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_646).overflow = false
    rw [c1p646_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 647. -/
def start_1_647 : Level := canon clock1 647

checkpoints c1p647 := sched1 from start_1_647

theorem period_1_647 : Period clock1 647 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_647 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p647_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_647) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_647).overflow = false
    rw [c1p647_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_647) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_647).overflow = false
    rw [c1p647_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_647) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_647).overflow = false
    rw [c1p647_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_647) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_647).overflow = false
    rw [c1p647_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_647) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_647).overflow = false
    rw [c1p647_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_647) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_647).overflow = false
    rw [c1p647_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_647) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_647).overflow = false
    rw [c1p647_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_647) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_647).overflow = false
    rw [c1p647_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_647) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_647).overflow = false
    rw [c1p647_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_647) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_647).overflow = false
    rw [c1p647_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_647) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_647).overflow = false
    rw [c1p647_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_647) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_647).overflow = false
    rw [c1p647_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_647) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_647).overflow = false
    rw [c1p647_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 648. -/
def start_1_648 : Level := canon clock1 648

checkpoints c1p648 := sched1 from start_1_648

theorem period_1_648 : Period clock1 648 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_648 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p648_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_648) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_648).overflow = false
    rw [c1p648_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_648) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_648).overflow = false
    rw [c1p648_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_648) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_648).overflow = false
    rw [c1p648_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_648) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_648).overflow = false
    rw [c1p648_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_648) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_648).overflow = false
    rw [c1p648_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_648) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_648).overflow = false
    rw [c1p648_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_648) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_648).overflow = false
    rw [c1p648_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_648) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_648).overflow = false
    rw [c1p648_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_648) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_648).overflow = false
    rw [c1p648_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_648) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_648).overflow = false
    rw [c1p648_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_648) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_648).overflow = false
    rw [c1p648_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_648) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_648).overflow = false
    rw [c1p648_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_648) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_648).overflow = false
    rw [c1p648_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 649. -/
def start_1_649 : Level := canon clock1 649

checkpoints c1p649 := sched1 from start_1_649

theorem period_1_649 : Period clock1 649 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_649 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p649_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_649) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_649).overflow = false
    rw [c1p649_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_649) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_649).overflow = false
    rw [c1p649_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_649) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_649).overflow = false
    rw [c1p649_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_649) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_649).overflow = false
    rw [c1p649_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_649) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_649).overflow = false
    rw [c1p649_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_649) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_649).overflow = false
    rw [c1p649_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_649) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_649).overflow = false
    rw [c1p649_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_649) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_649).overflow = false
    rw [c1p649_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_649) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_649).overflow = false
    rw [c1p649_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_649) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_649).overflow = false
    rw [c1p649_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_649) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_649).overflow = false
    rw [c1p649_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_649) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_649).overflow = false
    rw [c1p649_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_649) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_649).overflow = false
    rw [c1p649_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 650. -/
def start_1_650 : Level := canon clock1 650

checkpoints c1p650 := sched1 from start_1_650

theorem period_1_650 : Period clock1 650 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_650 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p650_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_650) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_650).overflow = false
    rw [c1p650_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_650) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_650).overflow = false
    rw [c1p650_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_650) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_650).overflow = false
    rw [c1p650_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_650) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_650).overflow = false
    rw [c1p650_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_650) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_650).overflow = false
    rw [c1p650_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_650) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_650).overflow = false
    rw [c1p650_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_650) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_650).overflow = false
    rw [c1p650_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_650) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_650).overflow = false
    rw [c1p650_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_650) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_650).overflow = false
    rw [c1p650_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_650) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_650).overflow = false
    rw [c1p650_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_650) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_650).overflow = false
    rw [c1p650_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_650) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_650).overflow = false
    rw [c1p650_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_650) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_650).overflow = false
    rw [c1p650_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 651. -/
def start_1_651 : Level := canon clock1 651

checkpoints c1p651 := sched1 from start_1_651

theorem period_1_651 : Period clock1 651 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_651 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p651_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_651) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_651).overflow = false
    rw [c1p651_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_651) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_651).overflow = false
    rw [c1p651_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_651) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_651).overflow = false
    rw [c1p651_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_651) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_651).overflow = false
    rw [c1p651_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_651) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_651).overflow = false
    rw [c1p651_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_651) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_651).overflow = false
    rw [c1p651_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_651) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_651).overflow = false
    rw [c1p651_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_651) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_651).overflow = false
    rw [c1p651_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_651) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_651).overflow = false
    rw [c1p651_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_651) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_651).overflow = false
    rw [c1p651_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_651) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_651).overflow = false
    rw [c1p651_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_651) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_651).overflow = false
    rw [c1p651_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_651) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_651).overflow = false
    rw [c1p651_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 652. -/
def start_1_652 : Level := canon clock1 652

checkpoints c1p652 := sched1 from start_1_652

theorem period_1_652 : Period clock1 652 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_652 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p652_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_652) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_652).overflow = false
    rw [c1p652_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_652) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_652).overflow = false
    rw [c1p652_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_652) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_652).overflow = false
    rw [c1p652_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_652) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_652).overflow = false
    rw [c1p652_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_652) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_652).overflow = false
    rw [c1p652_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_652) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_652).overflow = false
    rw [c1p652_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_652) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_652).overflow = false
    rw [c1p652_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_652) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_652).overflow = false
    rw [c1p652_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_652) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_652).overflow = false
    rw [c1p652_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_652) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_652).overflow = false
    rw [c1p652_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_652) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_652).overflow = false
    rw [c1p652_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_652) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_652).overflow = false
    rw [c1p652_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_652) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_652).overflow = false
    rw [c1p652_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 653. -/
def start_1_653 : Level := canon clock1 653

checkpoints c1p653 := sched1 from start_1_653

theorem period_1_653 : Period clock1 653 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_653 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p653_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_653) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_653).overflow = false
    rw [c1p653_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_653) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_653).overflow = false
    rw [c1p653_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_653) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_653).overflow = false
    rw [c1p653_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_653) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_653).overflow = false
    rw [c1p653_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_653) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_653).overflow = false
    rw [c1p653_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_653) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_653).overflow = false
    rw [c1p653_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_653) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_653).overflow = false
    rw [c1p653_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_653) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_653).overflow = false
    rw [c1p653_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_653) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_653).overflow = false
    rw [c1p653_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_653) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_653).overflow = false
    rw [c1p653_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_653) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_653).overflow = false
    rw [c1p653_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_653) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_653).overflow = false
    rw [c1p653_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_653) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_653).overflow = false
    rw [c1p653_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 654. -/
def start_1_654 : Level := canon clock1 654

checkpoints c1p654 := sched1 from start_1_654

theorem period_1_654 : Period clock1 654 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_654 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p654_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_654) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_654).overflow = false
    rw [c1p654_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_654) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_654).overflow = false
    rw [c1p654_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_654) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_654).overflow = false
    rw [c1p654_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_654) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_654).overflow = false
    rw [c1p654_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_654) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_654).overflow = false
    rw [c1p654_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_654) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_654).overflow = false
    rw [c1p654_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_654) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_654).overflow = false
    rw [c1p654_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_654) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_654).overflow = false
    rw [c1p654_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_654) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_654).overflow = false
    rw [c1p654_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_654) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_654).overflow = false
    rw [c1p654_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_654) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_654).overflow = false
    rw [c1p654_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_654) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_654).overflow = false
    rw [c1p654_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_654) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_654).overflow = false
    rw [c1p654_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 655. -/
def start_1_655 : Level := canon clock1 655

checkpoints c1p655 := sched1 from start_1_655

theorem period_1_655 : Period clock1 655 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_655 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p655_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_655) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_655).overflow = false
    rw [c1p655_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_655) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_655).overflow = false
    rw [c1p655_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_655) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_655).overflow = false
    rw [c1p655_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_655) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_655).overflow = false
    rw [c1p655_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_655) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_655).overflow = false
    rw [c1p655_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_655) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_655).overflow = false
    rw [c1p655_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_655) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_655).overflow = false
    rw [c1p655_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_655) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_655).overflow = false
    rw [c1p655_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_655) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_655).overflow = false
    rw [c1p655_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_655) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_655).overflow = false
    rw [c1p655_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_655) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_655).overflow = false
    rw [c1p655_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_655) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_655).overflow = false
    rw [c1p655_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_655) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_655).overflow = false
    rw [c1p655_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 656. -/
def start_1_656 : Level := canon clock1 656

checkpoints c1p656 := sched1 from start_1_656

theorem period_1_656 : Period clock1 656 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_656 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p656_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_656) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_656).overflow = false
    rw [c1p656_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_656) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_656).overflow = false
    rw [c1p656_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_656) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_656).overflow = false
    rw [c1p656_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_656) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_656).overflow = false
    rw [c1p656_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_656) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_656).overflow = false
    rw [c1p656_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_656) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_656).overflow = false
    rw [c1p656_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_656) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_656).overflow = false
    rw [c1p656_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_656) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_656).overflow = false
    rw [c1p656_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_656) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_656).overflow = false
    rw [c1p656_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_656) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_656).overflow = false
    rw [c1p656_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_656) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_656).overflow = false
    rw [c1p656_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_656) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_656).overflow = false
    rw [c1p656_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_656) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_656).overflow = false
    rw [c1p656_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 657. -/
def start_1_657 : Level := canon clock1 657

checkpoints c1p657 := sched1 from start_1_657

theorem period_1_657 : Period clock1 657 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_657 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p657_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_657) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_657).overflow = false
    rw [c1p657_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_657) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_657).overflow = false
    rw [c1p657_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_657) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_657).overflow = false
    rw [c1p657_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_657) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_657).overflow = false
    rw [c1p657_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_657) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_657).overflow = false
    rw [c1p657_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_657) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_657).overflow = false
    rw [c1p657_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_657) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_657).overflow = false
    rw [c1p657_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_657) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_657).overflow = false
    rw [c1p657_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_657) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_657).overflow = false
    rw [c1p657_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_657) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_657).overflow = false
    rw [c1p657_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_657) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_657).overflow = false
    rw [c1p657_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_657) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_657).overflow = false
    rw [c1p657_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_657) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_657).overflow = false
    rw [c1p657_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 658. -/
def start_1_658 : Level := canon clock1 658

checkpoints c1p658 := sched1 from start_1_658

theorem period_1_658 : Period clock1 658 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_658 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p658_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_658) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_658).overflow = false
    rw [c1p658_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_658) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_658).overflow = false
    rw [c1p658_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_658) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_658).overflow = false
    rw [c1p658_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_658) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_658).overflow = false
    rw [c1p658_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_658) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_658).overflow = false
    rw [c1p658_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_658) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_658).overflow = false
    rw [c1p658_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_658) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_658).overflow = false
    rw [c1p658_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_658) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_658).overflow = false
    rw [c1p658_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_658) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_658).overflow = false
    rw [c1p658_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_658) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_658).overflow = false
    rw [c1p658_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_658) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_658).overflow = false
    rw [c1p658_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_658) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_658).overflow = false
    rw [c1p658_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_658) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_658).overflow = false
    rw [c1p658_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 659. -/
def start_1_659 : Level := canon clock1 659

checkpoints c1p659 := sched1 from start_1_659

theorem period_1_659 : Period clock1 659 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_659 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p659_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_659) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_659).overflow = false
    rw [c1p659_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_659) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_659).overflow = false
    rw [c1p659_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_659) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_659).overflow = false
    rw [c1p659_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_659) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_659).overflow = false
    rw [c1p659_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_659) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_659).overflow = false
    rw [c1p659_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_659) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_659).overflow = false
    rw [c1p659_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_659) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_659).overflow = false
    rw [c1p659_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_659) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_659).overflow = false
    rw [c1p659_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_659) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_659).overflow = false
    rw [c1p659_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_659) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_659).overflow = false
    rw [c1p659_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_659) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_659).overflow = false
    rw [c1p659_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_659) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_659).overflow = false
    rw [c1p659_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_659) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_659).overflow = false
    rw [c1p659_run_13]
    circuit_decide

theorem periods_1_630 (j : ℕ) (h1 : 630 ≤ j) (h2 : j < 660) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_630, period_1_631, period_1_632, period_1_633, period_1_634, period_1_635,
    period_1_636, period_1_637, period_1_638, period_1_639, period_1_640, period_1_641,
    period_1_642, period_1_643, period_1_644, period_1_645, period_1_646, period_1_647,
    period_1_648, period_1_649, period_1_650, period_1_651, period_1_652, period_1_653,
    period_1_654, period_1_655, period_1_656, period_1_657, period_1_658, period_1_659]

assert_standard_axioms periods_1_630

end Redstone.Exhaustive.HopperClock
