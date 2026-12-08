import Redstone.Props.Exhaustive.HopperClock.Basic

/-! Etho's hopper clock with 1 item: the periods `30 ≤ j < 60` (`periods_1_30`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.HopperClock

open Redstone.Theorems.ContainerSignal.HopperClock

/-- The clock with 1 item at the start of period 30. -/
def start_1_30 : Level := canon clock1 30

checkpoints c1p30 := sched1 from start_1_30

theorem period_1_30 : Period clock1 30 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_30 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p30_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_30) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_30).overflow = false
    rw [c1p30_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_30) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_30).overflow = false
    rw [c1p30_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_30) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_30).overflow = false
    rw [c1p30_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_30) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_30).overflow = false
    rw [c1p30_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_30) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_30).overflow = false
    rw [c1p30_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_30) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_30).overflow = false
    rw [c1p30_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_30) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_30).overflow = false
    rw [c1p30_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_30) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_30).overflow = false
    rw [c1p30_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_30) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_30).overflow = false
    rw [c1p30_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_30) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_30).overflow = false
    rw [c1p30_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_30) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_30).overflow = false
    rw [c1p30_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_30) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_30).overflow = false
    rw [c1p30_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_30) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_30).overflow = false
    rw [c1p30_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 31. -/
def start_1_31 : Level := canon clock1 31

checkpoints c1p31 := sched1 from start_1_31

theorem period_1_31 : Period clock1 31 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_31 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p31_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_31) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_31).overflow = false
    rw [c1p31_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_31) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_31).overflow = false
    rw [c1p31_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_31) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_31).overflow = false
    rw [c1p31_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_31) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_31).overflow = false
    rw [c1p31_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_31) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_31).overflow = false
    rw [c1p31_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_31) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_31).overflow = false
    rw [c1p31_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_31) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_31).overflow = false
    rw [c1p31_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_31) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_31).overflow = false
    rw [c1p31_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_31) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_31).overflow = false
    rw [c1p31_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_31) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_31).overflow = false
    rw [c1p31_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_31) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_31).overflow = false
    rw [c1p31_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_31) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_31).overflow = false
    rw [c1p31_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_31) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_31).overflow = false
    rw [c1p31_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 32. -/
def start_1_32 : Level := canon clock1 32

checkpoints c1p32 := sched1 from start_1_32

theorem period_1_32 : Period clock1 32 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_32 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p32_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_32) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_32).overflow = false
    rw [c1p32_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_32) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_32).overflow = false
    rw [c1p32_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_32) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_32).overflow = false
    rw [c1p32_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_32) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_32).overflow = false
    rw [c1p32_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_32) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_32).overflow = false
    rw [c1p32_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_32) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_32).overflow = false
    rw [c1p32_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_32) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_32).overflow = false
    rw [c1p32_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_32) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_32).overflow = false
    rw [c1p32_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_32) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_32).overflow = false
    rw [c1p32_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_32) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_32).overflow = false
    rw [c1p32_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_32) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_32).overflow = false
    rw [c1p32_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_32) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_32).overflow = false
    rw [c1p32_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_32) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_32).overflow = false
    rw [c1p32_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 33. -/
def start_1_33 : Level := canon clock1 33

checkpoints c1p33 := sched1 from start_1_33

theorem period_1_33 : Period clock1 33 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_33 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p33_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_33) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_33).overflow = false
    rw [c1p33_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_33) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_33).overflow = false
    rw [c1p33_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_33) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_33).overflow = false
    rw [c1p33_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_33) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_33).overflow = false
    rw [c1p33_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_33) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_33).overflow = false
    rw [c1p33_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_33) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_33).overflow = false
    rw [c1p33_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_33) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_33).overflow = false
    rw [c1p33_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_33) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_33).overflow = false
    rw [c1p33_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_33) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_33).overflow = false
    rw [c1p33_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_33) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_33).overflow = false
    rw [c1p33_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_33) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_33).overflow = false
    rw [c1p33_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_33) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_33).overflow = false
    rw [c1p33_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_33) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_33).overflow = false
    rw [c1p33_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 34. -/
def start_1_34 : Level := canon clock1 34

checkpoints c1p34 := sched1 from start_1_34

theorem period_1_34 : Period clock1 34 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_34 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p34_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_34) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_34).overflow = false
    rw [c1p34_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_34) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_34).overflow = false
    rw [c1p34_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_34) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_34).overflow = false
    rw [c1p34_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_34) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_34).overflow = false
    rw [c1p34_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_34) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_34).overflow = false
    rw [c1p34_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_34) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_34).overflow = false
    rw [c1p34_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_34) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_34).overflow = false
    rw [c1p34_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_34) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_34).overflow = false
    rw [c1p34_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_34) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_34).overflow = false
    rw [c1p34_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_34) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_34).overflow = false
    rw [c1p34_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_34) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_34).overflow = false
    rw [c1p34_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_34) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_34).overflow = false
    rw [c1p34_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_34) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_34).overflow = false
    rw [c1p34_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 35. -/
def start_1_35 : Level := canon clock1 35

checkpoints c1p35 := sched1 from start_1_35

theorem period_1_35 : Period clock1 35 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_35 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p35_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_35) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_35).overflow = false
    rw [c1p35_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_35) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_35).overflow = false
    rw [c1p35_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_35) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_35).overflow = false
    rw [c1p35_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_35) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_35).overflow = false
    rw [c1p35_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_35) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_35).overflow = false
    rw [c1p35_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_35) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_35).overflow = false
    rw [c1p35_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_35) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_35).overflow = false
    rw [c1p35_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_35) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_35).overflow = false
    rw [c1p35_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_35) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_35).overflow = false
    rw [c1p35_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_35) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_35).overflow = false
    rw [c1p35_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_35) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_35).overflow = false
    rw [c1p35_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_35) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_35).overflow = false
    rw [c1p35_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_35) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_35).overflow = false
    rw [c1p35_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 36. -/
def start_1_36 : Level := canon clock1 36

checkpoints c1p36 := sched1 from start_1_36

theorem period_1_36 : Period clock1 36 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_36 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p36_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_36) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_36).overflow = false
    rw [c1p36_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_36) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_36).overflow = false
    rw [c1p36_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_36) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_36).overflow = false
    rw [c1p36_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_36) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_36).overflow = false
    rw [c1p36_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_36) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_36).overflow = false
    rw [c1p36_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_36) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_36).overflow = false
    rw [c1p36_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_36) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_36).overflow = false
    rw [c1p36_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_36) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_36).overflow = false
    rw [c1p36_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_36) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_36).overflow = false
    rw [c1p36_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_36) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_36).overflow = false
    rw [c1p36_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_36) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_36).overflow = false
    rw [c1p36_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_36) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_36).overflow = false
    rw [c1p36_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_36) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_36).overflow = false
    rw [c1p36_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 37. -/
def start_1_37 : Level := canon clock1 37

checkpoints c1p37 := sched1 from start_1_37

theorem period_1_37 : Period clock1 37 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_37 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p37_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_37) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_37).overflow = false
    rw [c1p37_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_37) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_37).overflow = false
    rw [c1p37_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_37) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_37).overflow = false
    rw [c1p37_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_37) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_37).overflow = false
    rw [c1p37_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_37) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_37).overflow = false
    rw [c1p37_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_37) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_37).overflow = false
    rw [c1p37_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_37) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_37).overflow = false
    rw [c1p37_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_37) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_37).overflow = false
    rw [c1p37_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_37) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_37).overflow = false
    rw [c1p37_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_37) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_37).overflow = false
    rw [c1p37_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_37) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_37).overflow = false
    rw [c1p37_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_37) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_37).overflow = false
    rw [c1p37_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_37) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_37).overflow = false
    rw [c1p37_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 38. -/
def start_1_38 : Level := canon clock1 38

checkpoints c1p38 := sched1 from start_1_38

theorem period_1_38 : Period clock1 38 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_38 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p38_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_38) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_38).overflow = false
    rw [c1p38_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_38) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_38).overflow = false
    rw [c1p38_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_38) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_38).overflow = false
    rw [c1p38_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_38) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_38).overflow = false
    rw [c1p38_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_38) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_38).overflow = false
    rw [c1p38_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_38) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_38).overflow = false
    rw [c1p38_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_38) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_38).overflow = false
    rw [c1p38_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_38) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_38).overflow = false
    rw [c1p38_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_38) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_38).overflow = false
    rw [c1p38_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_38) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_38).overflow = false
    rw [c1p38_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_38) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_38).overflow = false
    rw [c1p38_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_38) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_38).overflow = false
    rw [c1p38_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_38) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_38).overflow = false
    rw [c1p38_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 39. -/
def start_1_39 : Level := canon clock1 39

checkpoints c1p39 := sched1 from start_1_39

theorem period_1_39 : Period clock1 39 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_39 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p39_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_39) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_39).overflow = false
    rw [c1p39_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_39) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_39).overflow = false
    rw [c1p39_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_39) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_39).overflow = false
    rw [c1p39_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_39) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_39).overflow = false
    rw [c1p39_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_39) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_39).overflow = false
    rw [c1p39_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_39) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_39).overflow = false
    rw [c1p39_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_39) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_39).overflow = false
    rw [c1p39_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_39) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_39).overflow = false
    rw [c1p39_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_39) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_39).overflow = false
    rw [c1p39_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_39) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_39).overflow = false
    rw [c1p39_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_39) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_39).overflow = false
    rw [c1p39_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_39) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_39).overflow = false
    rw [c1p39_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_39) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_39).overflow = false
    rw [c1p39_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 40. -/
def start_1_40 : Level := canon clock1 40

checkpoints c1p40 := sched1 from start_1_40

theorem period_1_40 : Period clock1 40 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_40 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p40_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_40) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_40).overflow = false
    rw [c1p40_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_40) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_40).overflow = false
    rw [c1p40_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_40) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_40).overflow = false
    rw [c1p40_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_40) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_40).overflow = false
    rw [c1p40_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_40) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_40).overflow = false
    rw [c1p40_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_40) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_40).overflow = false
    rw [c1p40_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_40) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_40).overflow = false
    rw [c1p40_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_40) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_40).overflow = false
    rw [c1p40_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_40) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_40).overflow = false
    rw [c1p40_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_40) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_40).overflow = false
    rw [c1p40_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_40) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_40).overflow = false
    rw [c1p40_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_40) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_40).overflow = false
    rw [c1p40_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_40) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_40).overflow = false
    rw [c1p40_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 41. -/
def start_1_41 : Level := canon clock1 41

checkpoints c1p41 := sched1 from start_1_41

theorem period_1_41 : Period clock1 41 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_41 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p41_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_41) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_41).overflow = false
    rw [c1p41_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_41) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_41).overflow = false
    rw [c1p41_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_41) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_41).overflow = false
    rw [c1p41_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_41) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_41).overflow = false
    rw [c1p41_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_41) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_41).overflow = false
    rw [c1p41_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_41) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_41).overflow = false
    rw [c1p41_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_41) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_41).overflow = false
    rw [c1p41_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_41) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_41).overflow = false
    rw [c1p41_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_41) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_41).overflow = false
    rw [c1p41_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_41) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_41).overflow = false
    rw [c1p41_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_41) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_41).overflow = false
    rw [c1p41_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_41) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_41).overflow = false
    rw [c1p41_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_41) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_41).overflow = false
    rw [c1p41_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 42. -/
def start_1_42 : Level := canon clock1 42

checkpoints c1p42 := sched1 from start_1_42

theorem period_1_42 : Period clock1 42 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_42 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p42_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_42) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_42).overflow = false
    rw [c1p42_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_42) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_42).overflow = false
    rw [c1p42_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_42) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_42).overflow = false
    rw [c1p42_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_42) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_42).overflow = false
    rw [c1p42_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_42) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_42).overflow = false
    rw [c1p42_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_42) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_42).overflow = false
    rw [c1p42_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_42) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_42).overflow = false
    rw [c1p42_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_42) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_42).overflow = false
    rw [c1p42_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_42) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_42).overflow = false
    rw [c1p42_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_42) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_42).overflow = false
    rw [c1p42_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_42) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_42).overflow = false
    rw [c1p42_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_42) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_42).overflow = false
    rw [c1p42_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_42) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_42).overflow = false
    rw [c1p42_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 43. -/
def start_1_43 : Level := canon clock1 43

checkpoints c1p43 := sched1 from start_1_43

theorem period_1_43 : Period clock1 43 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_43 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p43_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_43) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_43).overflow = false
    rw [c1p43_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_43) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_43).overflow = false
    rw [c1p43_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_43) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_43).overflow = false
    rw [c1p43_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_43) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_43).overflow = false
    rw [c1p43_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_43) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_43).overflow = false
    rw [c1p43_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_43) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_43).overflow = false
    rw [c1p43_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_43) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_43).overflow = false
    rw [c1p43_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_43) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_43).overflow = false
    rw [c1p43_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_43) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_43).overflow = false
    rw [c1p43_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_43) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_43).overflow = false
    rw [c1p43_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_43) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_43).overflow = false
    rw [c1p43_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_43) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_43).overflow = false
    rw [c1p43_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_43) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_43).overflow = false
    rw [c1p43_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 44. -/
def start_1_44 : Level := canon clock1 44

checkpoints c1p44 := sched1 from start_1_44

theorem period_1_44 : Period clock1 44 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_44 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p44_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_44) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_44).overflow = false
    rw [c1p44_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_44) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_44).overflow = false
    rw [c1p44_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_44) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_44).overflow = false
    rw [c1p44_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_44) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_44).overflow = false
    rw [c1p44_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_44) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_44).overflow = false
    rw [c1p44_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_44) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_44).overflow = false
    rw [c1p44_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_44) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_44).overflow = false
    rw [c1p44_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_44) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_44).overflow = false
    rw [c1p44_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_44) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_44).overflow = false
    rw [c1p44_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_44) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_44).overflow = false
    rw [c1p44_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_44) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_44).overflow = false
    rw [c1p44_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_44) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_44).overflow = false
    rw [c1p44_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_44) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_44).overflow = false
    rw [c1p44_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 45. -/
def start_1_45 : Level := canon clock1 45

checkpoints c1p45 := sched1 from start_1_45

theorem period_1_45 : Period clock1 45 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_45 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p45_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_45) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_45).overflow = false
    rw [c1p45_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_45) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_45).overflow = false
    rw [c1p45_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_45) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_45).overflow = false
    rw [c1p45_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_45) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_45).overflow = false
    rw [c1p45_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_45) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_45).overflow = false
    rw [c1p45_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_45) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_45).overflow = false
    rw [c1p45_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_45) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_45).overflow = false
    rw [c1p45_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_45) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_45).overflow = false
    rw [c1p45_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_45) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_45).overflow = false
    rw [c1p45_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_45) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_45).overflow = false
    rw [c1p45_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_45) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_45).overflow = false
    rw [c1p45_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_45) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_45).overflow = false
    rw [c1p45_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_45) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_45).overflow = false
    rw [c1p45_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 46. -/
def start_1_46 : Level := canon clock1 46

checkpoints c1p46 := sched1 from start_1_46

theorem period_1_46 : Period clock1 46 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_46 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p46_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_46) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_46).overflow = false
    rw [c1p46_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_46) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_46).overflow = false
    rw [c1p46_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_46) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_46).overflow = false
    rw [c1p46_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_46) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_46).overflow = false
    rw [c1p46_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_46) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_46).overflow = false
    rw [c1p46_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_46) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_46).overflow = false
    rw [c1p46_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_46) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_46).overflow = false
    rw [c1p46_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_46) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_46).overflow = false
    rw [c1p46_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_46) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_46).overflow = false
    rw [c1p46_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_46) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_46).overflow = false
    rw [c1p46_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_46) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_46).overflow = false
    rw [c1p46_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_46) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_46).overflow = false
    rw [c1p46_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_46) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_46).overflow = false
    rw [c1p46_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 47. -/
def start_1_47 : Level := canon clock1 47

checkpoints c1p47 := sched1 from start_1_47

theorem period_1_47 : Period clock1 47 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_47 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p47_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_47) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_47).overflow = false
    rw [c1p47_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_47) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_47).overflow = false
    rw [c1p47_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_47) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_47).overflow = false
    rw [c1p47_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_47) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_47).overflow = false
    rw [c1p47_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_47) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_47).overflow = false
    rw [c1p47_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_47) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_47).overflow = false
    rw [c1p47_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_47) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_47).overflow = false
    rw [c1p47_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_47) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_47).overflow = false
    rw [c1p47_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_47) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_47).overflow = false
    rw [c1p47_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_47) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_47).overflow = false
    rw [c1p47_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_47) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_47).overflow = false
    rw [c1p47_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_47) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_47).overflow = false
    rw [c1p47_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_47) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_47).overflow = false
    rw [c1p47_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 48. -/
def start_1_48 : Level := canon clock1 48

checkpoints c1p48 := sched1 from start_1_48

theorem period_1_48 : Period clock1 48 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_48 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p48_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_48) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_48).overflow = false
    rw [c1p48_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_48) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_48).overflow = false
    rw [c1p48_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_48) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_48).overflow = false
    rw [c1p48_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_48) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_48).overflow = false
    rw [c1p48_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_48) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_48).overflow = false
    rw [c1p48_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_48) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_48).overflow = false
    rw [c1p48_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_48) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_48).overflow = false
    rw [c1p48_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_48) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_48).overflow = false
    rw [c1p48_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_48) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_48).overflow = false
    rw [c1p48_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_48) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_48).overflow = false
    rw [c1p48_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_48) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_48).overflow = false
    rw [c1p48_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_48) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_48).overflow = false
    rw [c1p48_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_48) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_48).overflow = false
    rw [c1p48_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 49. -/
def start_1_49 : Level := canon clock1 49

checkpoints c1p49 := sched1 from start_1_49

theorem period_1_49 : Period clock1 49 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_49 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p49_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_49) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_49).overflow = false
    rw [c1p49_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_49) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_49).overflow = false
    rw [c1p49_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_49) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_49).overflow = false
    rw [c1p49_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_49) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_49).overflow = false
    rw [c1p49_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_49) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_49).overflow = false
    rw [c1p49_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_49) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_49).overflow = false
    rw [c1p49_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_49) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_49).overflow = false
    rw [c1p49_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_49) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_49).overflow = false
    rw [c1p49_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_49) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_49).overflow = false
    rw [c1p49_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_49) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_49).overflow = false
    rw [c1p49_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_49) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_49).overflow = false
    rw [c1p49_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_49) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_49).overflow = false
    rw [c1p49_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_49) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_49).overflow = false
    rw [c1p49_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 50. -/
def start_1_50 : Level := canon clock1 50

checkpoints c1p50 := sched1 from start_1_50

theorem period_1_50 : Period clock1 50 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_50 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p50_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_50) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_50).overflow = false
    rw [c1p50_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_50) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_50).overflow = false
    rw [c1p50_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_50) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_50).overflow = false
    rw [c1p50_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_50) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_50).overflow = false
    rw [c1p50_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_50) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_50).overflow = false
    rw [c1p50_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_50) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_50).overflow = false
    rw [c1p50_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_50) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_50).overflow = false
    rw [c1p50_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_50) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_50).overflow = false
    rw [c1p50_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_50) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_50).overflow = false
    rw [c1p50_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_50) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_50).overflow = false
    rw [c1p50_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_50) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_50).overflow = false
    rw [c1p50_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_50) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_50).overflow = false
    rw [c1p50_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_50) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_50).overflow = false
    rw [c1p50_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 51. -/
def start_1_51 : Level := canon clock1 51

checkpoints c1p51 := sched1 from start_1_51

theorem period_1_51 : Period clock1 51 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_51 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p51_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_51) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_51).overflow = false
    rw [c1p51_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_51) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_51).overflow = false
    rw [c1p51_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_51) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_51).overflow = false
    rw [c1p51_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_51) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_51).overflow = false
    rw [c1p51_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_51) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_51).overflow = false
    rw [c1p51_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_51) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_51).overflow = false
    rw [c1p51_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_51) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_51).overflow = false
    rw [c1p51_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_51) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_51).overflow = false
    rw [c1p51_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_51) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_51).overflow = false
    rw [c1p51_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_51) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_51).overflow = false
    rw [c1p51_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_51) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_51).overflow = false
    rw [c1p51_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_51) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_51).overflow = false
    rw [c1p51_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_51) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_51).overflow = false
    rw [c1p51_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 52. -/
def start_1_52 : Level := canon clock1 52

checkpoints c1p52 := sched1 from start_1_52

theorem period_1_52 : Period clock1 52 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_52 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p52_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_52) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_52).overflow = false
    rw [c1p52_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_52) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_52).overflow = false
    rw [c1p52_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_52) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_52).overflow = false
    rw [c1p52_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_52) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_52).overflow = false
    rw [c1p52_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_52) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_52).overflow = false
    rw [c1p52_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_52) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_52).overflow = false
    rw [c1p52_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_52) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_52).overflow = false
    rw [c1p52_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_52) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_52).overflow = false
    rw [c1p52_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_52) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_52).overflow = false
    rw [c1p52_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_52) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_52).overflow = false
    rw [c1p52_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_52) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_52).overflow = false
    rw [c1p52_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_52) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_52).overflow = false
    rw [c1p52_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_52) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_52).overflow = false
    rw [c1p52_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 53. -/
def start_1_53 : Level := canon clock1 53

checkpoints c1p53 := sched1 from start_1_53

theorem period_1_53 : Period clock1 53 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_53 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p53_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_53) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_53).overflow = false
    rw [c1p53_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_53) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_53).overflow = false
    rw [c1p53_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_53) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_53).overflow = false
    rw [c1p53_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_53) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_53).overflow = false
    rw [c1p53_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_53) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_53).overflow = false
    rw [c1p53_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_53) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_53).overflow = false
    rw [c1p53_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_53) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_53).overflow = false
    rw [c1p53_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_53) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_53).overflow = false
    rw [c1p53_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_53) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_53).overflow = false
    rw [c1p53_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_53) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_53).overflow = false
    rw [c1p53_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_53) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_53).overflow = false
    rw [c1p53_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_53) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_53).overflow = false
    rw [c1p53_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_53) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_53).overflow = false
    rw [c1p53_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 54. -/
def start_1_54 : Level := canon clock1 54

checkpoints c1p54 := sched1 from start_1_54

theorem period_1_54 : Period clock1 54 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_54 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p54_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_54) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_54).overflow = false
    rw [c1p54_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_54) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_54).overflow = false
    rw [c1p54_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_54) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_54).overflow = false
    rw [c1p54_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_54) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_54).overflow = false
    rw [c1p54_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_54) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_54).overflow = false
    rw [c1p54_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_54) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_54).overflow = false
    rw [c1p54_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_54) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_54).overflow = false
    rw [c1p54_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_54) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_54).overflow = false
    rw [c1p54_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_54) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_54).overflow = false
    rw [c1p54_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_54) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_54).overflow = false
    rw [c1p54_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_54) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_54).overflow = false
    rw [c1p54_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_54) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_54).overflow = false
    rw [c1p54_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_54) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_54).overflow = false
    rw [c1p54_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 55. -/
def start_1_55 : Level := canon clock1 55

checkpoints c1p55 := sched1 from start_1_55

theorem period_1_55 : Period clock1 55 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_55 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p55_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_55) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_55).overflow = false
    rw [c1p55_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_55) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_55).overflow = false
    rw [c1p55_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_55) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_55).overflow = false
    rw [c1p55_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_55) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_55).overflow = false
    rw [c1p55_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_55) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_55).overflow = false
    rw [c1p55_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_55) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_55).overflow = false
    rw [c1p55_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_55) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_55).overflow = false
    rw [c1p55_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_55) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_55).overflow = false
    rw [c1p55_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_55) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_55).overflow = false
    rw [c1p55_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_55) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_55).overflow = false
    rw [c1p55_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_55) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_55).overflow = false
    rw [c1p55_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_55) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_55).overflow = false
    rw [c1p55_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_55) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_55).overflow = false
    rw [c1p55_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 56. -/
def start_1_56 : Level := canon clock1 56

checkpoints c1p56 := sched1 from start_1_56

theorem period_1_56 : Period clock1 56 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_56 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p56_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_56) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_56).overflow = false
    rw [c1p56_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_56) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_56).overflow = false
    rw [c1p56_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_56) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_56).overflow = false
    rw [c1p56_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_56) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_56).overflow = false
    rw [c1p56_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_56) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_56).overflow = false
    rw [c1p56_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_56) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_56).overflow = false
    rw [c1p56_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_56) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_56).overflow = false
    rw [c1p56_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_56) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_56).overflow = false
    rw [c1p56_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_56) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_56).overflow = false
    rw [c1p56_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_56) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_56).overflow = false
    rw [c1p56_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_56) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_56).overflow = false
    rw [c1p56_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_56) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_56).overflow = false
    rw [c1p56_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_56) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_56).overflow = false
    rw [c1p56_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 57. -/
def start_1_57 : Level := canon clock1 57

checkpoints c1p57 := sched1 from start_1_57

theorem period_1_57 : Period clock1 57 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_57 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p57_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_57) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_57).overflow = false
    rw [c1p57_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_57) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_57).overflow = false
    rw [c1p57_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_57) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_57).overflow = false
    rw [c1p57_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_57) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_57).overflow = false
    rw [c1p57_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_57) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_57).overflow = false
    rw [c1p57_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_57) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_57).overflow = false
    rw [c1p57_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_57) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_57).overflow = false
    rw [c1p57_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_57) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_57).overflow = false
    rw [c1p57_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_57) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_57).overflow = false
    rw [c1p57_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_57) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_57).overflow = false
    rw [c1p57_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_57) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_57).overflow = false
    rw [c1p57_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_57) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_57).overflow = false
    rw [c1p57_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_57) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_57).overflow = false
    rw [c1p57_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 58. -/
def start_1_58 : Level := canon clock1 58

checkpoints c1p58 := sched1 from start_1_58

theorem period_1_58 : Period clock1 58 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_58 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p58_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_58) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_58).overflow = false
    rw [c1p58_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_58) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_58).overflow = false
    rw [c1p58_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_58) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_58).overflow = false
    rw [c1p58_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_58) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_58).overflow = false
    rw [c1p58_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_58) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_58).overflow = false
    rw [c1p58_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_58) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_58).overflow = false
    rw [c1p58_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_58) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_58).overflow = false
    rw [c1p58_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_58) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_58).overflow = false
    rw [c1p58_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_58) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_58).overflow = false
    rw [c1p58_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_58) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_58).overflow = false
    rw [c1p58_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_58) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_58).overflow = false
    rw [c1p58_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_58) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_58).overflow = false
    rw [c1p58_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_58) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_58).overflow = false
    rw [c1p58_run_13]
    circuit_decide

/-- The clock with 1 item at the start of period 59. -/
def start_1_59 : Level := canon clock1 59

checkpoints c1p59 := sched1 from start_1_59

theorem period_1_59 : Period clock1 59 := by
  refine ⟨?_, fun i hi => ?_⟩
  · change rules.steps 14 start_1_59 = _
    rw [← Rules.runSchedule_idle, ← show sched1 = .idle 14 from rfl, c1p59_run]
    exact Level.eq_of_beqBlocks (by circuit_decide)
  change i < 14 at hi
  rw [steps_eq_take' (s := sched1) rfl (Nat.le_of_lt hi)]
  interval_cases i
  · circuit_decide
  · change observe (rules.runSchedule (List.take 1 sched1) start_1_59) = _ ∧
      (rules.runSchedule (List.take 1 sched1) start_1_59).overflow = false
    rw [c1p59_run_1]
    circuit_decide
  · change observe (rules.runSchedule (List.take 2 sched1) start_1_59) = _ ∧
      (rules.runSchedule (List.take 2 sched1) start_1_59).overflow = false
    rw [c1p59_run_2]
    circuit_decide
  · change observe (rules.runSchedule (List.take 3 sched1) start_1_59) = _ ∧
      (rules.runSchedule (List.take 3 sched1) start_1_59).overflow = false
    rw [c1p59_run_3]
    circuit_decide
  · change observe (rules.runSchedule (List.take 4 sched1) start_1_59) = _ ∧
      (rules.runSchedule (List.take 4 sched1) start_1_59).overflow = false
    rw [c1p59_run_4]
    circuit_decide
  · change observe (rules.runSchedule (List.take 5 sched1) start_1_59) = _ ∧
      (rules.runSchedule (List.take 5 sched1) start_1_59).overflow = false
    rw [c1p59_run_5]
    circuit_decide
  · change observe (rules.runSchedule (List.take 6 sched1) start_1_59) = _ ∧
      (rules.runSchedule (List.take 6 sched1) start_1_59).overflow = false
    rw [c1p59_run_6]
    circuit_decide
  · change observe (rules.runSchedule (List.take 7 sched1) start_1_59) = _ ∧
      (rules.runSchedule (List.take 7 sched1) start_1_59).overflow = false
    rw [c1p59_run_7]
    circuit_decide
  · change observe (rules.runSchedule (List.take 8 sched1) start_1_59) = _ ∧
      (rules.runSchedule (List.take 8 sched1) start_1_59).overflow = false
    rw [c1p59_run_8]
    circuit_decide
  · change observe (rules.runSchedule (List.take 9 sched1) start_1_59) = _ ∧
      (rules.runSchedule (List.take 9 sched1) start_1_59).overflow = false
    rw [c1p59_run_9]
    circuit_decide
  · change observe (rules.runSchedule (List.take 10 sched1) start_1_59) = _ ∧
      (rules.runSchedule (List.take 10 sched1) start_1_59).overflow = false
    rw [c1p59_run_10]
    circuit_decide
  · change observe (rules.runSchedule (List.take 11 sched1) start_1_59) = _ ∧
      (rules.runSchedule (List.take 11 sched1) start_1_59).overflow = false
    rw [c1p59_run_11]
    circuit_decide
  · change observe (rules.runSchedule (List.take 12 sched1) start_1_59) = _ ∧
      (rules.runSchedule (List.take 12 sched1) start_1_59).overflow = false
    rw [c1p59_run_12]
    circuit_decide
  · change observe (rules.runSchedule (List.take 13 sched1) start_1_59) = _ ∧
      (rules.runSchedule (List.take 13 sched1) start_1_59).overflow = false
    rw [c1p59_run_13]
    circuit_decide

theorem periods_1_30 (j : ℕ) (h1 : 30 ≤ j) (h2 : j < 60) :
    Period clock1 j := by
  interval_cases j
  exacts [
    period_1_30, period_1_31, period_1_32, period_1_33, period_1_34, period_1_35, period_1_36,
    period_1_37, period_1_38, period_1_39, period_1_40, period_1_41, period_1_42, period_1_43,
    period_1_44, period_1_45, period_1_46, period_1_47, period_1_48, period_1_49, period_1_50,
    period_1_51, period_1_52, period_1_53, period_1_54, period_1_55, period_1_56, period_1_57,
    period_1_58, period_1_59]

assert_standard_axioms periods_1_30

end Redstone.Exhaustive.HopperClock
