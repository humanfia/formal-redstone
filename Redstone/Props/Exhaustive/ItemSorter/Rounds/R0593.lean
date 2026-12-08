import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `593 ≤ n < 609` (`rounds_593`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 593 items, with the next item in the line. -/
def start_593 : Level := feedIn (canon 593)

checkpoints round593 := roundSchedule from start_593

theorem round_593 : Round 593 :=
  round_of_run rfl round593_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 594 items, with the next item in the line. -/
def start_594 : Level := feedIn (canon 594)

checkpoints round594 := roundSchedule from start_594

theorem round_594 : Round 594 :=
  round_of_run rfl round594_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 595 items, with the next item in the line. -/
def start_595 : Level := feedIn (canon 595)

checkpoints round595 := roundSchedule from start_595

theorem round_595 : Round 595 :=
  round_of_run rfl round595_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 596 items, with the next item in the line. -/
def start_596 : Level := feedIn (canon 596)

checkpoints round596 := roundSchedule from start_596

theorem round_596 : Round 596 :=
  round_of_run rfl round596_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 597 items, with the next item in the line. -/
def start_597 : Level := feedIn (canon 597)

checkpoints round597 := roundSchedule from start_597

theorem round_597 : Round 597 :=
  round_of_run rfl round597_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 598 items, with the next item in the line. -/
def start_598 : Level := feedIn (canon 598)

checkpoints round598 := roundSchedule from start_598

theorem round_598 : Round 598 :=
  round_of_run rfl round598_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 599 items, with the next item in the line. -/
def start_599 : Level := feedIn (canon 599)

checkpoints round599 := roundSchedule from start_599

theorem round_599 : Round 599 :=
  round_of_run rfl round599_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 600 items, with the next item in the line. -/
def start_600 : Level := feedIn (canon 600)

checkpoints round600 := roundSchedule from start_600

theorem round_600 : Round 600 :=
  round_of_run rfl round600_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 601 items, with the next item in the line. -/
def start_601 : Level := feedIn (canon 601)

checkpoints round601 := roundSchedule from start_601

theorem round_601 : Round 601 :=
  round_of_run rfl round601_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 602 items, with the next item in the line. -/
def start_602 : Level := feedIn (canon 602)

checkpoints round602 := roundSchedule from start_602

theorem round_602 : Round 602 :=
  round_of_run rfl round602_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 603 items, with the next item in the line. -/
def start_603 : Level := feedIn (canon 603)

checkpoints round603 := roundSchedule from start_603

theorem round_603 : Round 603 :=
  round_of_run rfl round603_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 604 items, with the next item in the line. -/
def start_604 : Level := feedIn (canon 604)

checkpoints round604 := roundSchedule from start_604

theorem round_604 : Round 604 :=
  round_of_run rfl round604_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 605 items, with the next item in the line. -/
def start_605 : Level := feedIn (canon 605)

checkpoints round605 := roundSchedule from start_605

theorem round_605 : Round 605 :=
  round_of_run rfl round605_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 606 items, with the next item in the line. -/
def start_606 : Level := feedIn (canon 606)

checkpoints round606 := roundSchedule from start_606

theorem round_606 : Round 606 :=
  round_of_run rfl round606_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 607 items, with the next item in the line. -/
def start_607 : Level := feedIn (canon 607)

checkpoints round607 := roundSchedule from start_607

theorem round_607 : Round 607 :=
  round_of_run rfl round607_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 608 items, with the next item in the line. -/
def start_608 : Level := feedIn (canon 608)

checkpoints round608 := roundSchedule from start_608

theorem round_608 : Round 608 :=
  round_of_run rfl round608_run (by circuit_decide) (by circuit_decide)

theorem rounds_593 (n : ℕ) (h1 : 593 ≤ n) (h2 : n < 609) : Round n := by
  interval_cases n
  exacts [
    round_593, round_594, round_595, round_596, round_597, round_598, round_599, round_600,
    round_601, round_602, round_603, round_604, round_605, round_606, round_607, round_608]

assert_standard_axioms rounds_593

end Redstone.Exhaustive.ItemSorter
