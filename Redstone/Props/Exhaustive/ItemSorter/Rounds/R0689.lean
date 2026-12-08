import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `689 ≤ n < 705` (`rounds_689`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 689 items, with the next item in the line. -/
def start_689 : Level := feedIn (canon 689)

checkpoints round689 := roundSchedule from start_689

theorem round_689 : Round 689 :=
  round_of_run rfl round689_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 690 items, with the next item in the line. -/
def start_690 : Level := feedIn (canon 690)

checkpoints round690 := roundSchedule from start_690

theorem round_690 : Round 690 :=
  round_of_run rfl round690_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 691 items, with the next item in the line. -/
def start_691 : Level := feedIn (canon 691)

checkpoints round691 := roundSchedule from start_691

theorem round_691 : Round 691 :=
  round_of_run rfl round691_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 692 items, with the next item in the line. -/
def start_692 : Level := feedIn (canon 692)

checkpoints round692 := roundSchedule from start_692

theorem round_692 : Round 692 :=
  round_of_run rfl round692_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 693 items, with the next item in the line. -/
def start_693 : Level := feedIn (canon 693)

checkpoints round693 := roundSchedule from start_693

theorem round_693 : Round 693 :=
  round_of_run rfl round693_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 694 items, with the next item in the line. -/
def start_694 : Level := feedIn (canon 694)

checkpoints round694 := roundSchedule from start_694

theorem round_694 : Round 694 :=
  round_of_run rfl round694_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 695 items, with the next item in the line. -/
def start_695 : Level := feedIn (canon 695)

checkpoints round695 := roundSchedule from start_695

theorem round_695 : Round 695 :=
  round_of_run rfl round695_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 696 items, with the next item in the line. -/
def start_696 : Level := feedIn (canon 696)

checkpoints round696 := roundSchedule from start_696

theorem round_696 : Round 696 :=
  round_of_run rfl round696_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 697 items, with the next item in the line. -/
def start_697 : Level := feedIn (canon 697)

checkpoints round697 := roundSchedule from start_697

theorem round_697 : Round 697 :=
  round_of_run rfl round697_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 698 items, with the next item in the line. -/
def start_698 : Level := feedIn (canon 698)

checkpoints round698 := roundSchedule from start_698

theorem round_698 : Round 698 :=
  round_of_run rfl round698_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 699 items, with the next item in the line. -/
def start_699 : Level := feedIn (canon 699)

checkpoints round699 := roundSchedule from start_699

theorem round_699 : Round 699 :=
  round_of_run rfl round699_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 700 items, with the next item in the line. -/
def start_700 : Level := feedIn (canon 700)

checkpoints round700 := roundSchedule from start_700

theorem round_700 : Round 700 :=
  round_of_run rfl round700_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 701 items, with the next item in the line. -/
def start_701 : Level := feedIn (canon 701)

checkpoints round701 := roundSchedule from start_701

theorem round_701 : Round 701 :=
  round_of_run rfl round701_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 702 items, with the next item in the line. -/
def start_702 : Level := feedIn (canon 702)

checkpoints round702 := roundSchedule from start_702

theorem round_702 : Round 702 :=
  round_of_run rfl round702_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 703 items, with the next item in the line. -/
def start_703 : Level := feedIn (canon 703)

checkpoints round703 := roundSchedule from start_703

theorem round_703 : Round 703 :=
  round_of_run rfl round703_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 704 items, with the next item in the line. -/
def start_704 : Level := feedIn (canon 704)

checkpoints round704 := roundSchedule from start_704

theorem round_704 : Round 704 :=
  round_of_run rfl round704_run (by circuit_decide) (by circuit_decide)

theorem rounds_689 (n : ℕ) (h1 : 689 ≤ n) (h2 : n < 705) : Round n := by
  interval_cases n
  exacts [
    round_689, round_690, round_691, round_692, round_693, round_694, round_695, round_696,
    round_697, round_698, round_699, round_700, round_701, round_702, round_703, round_704]

assert_standard_axioms rounds_689

end Redstone.Exhaustive.ItemSorter
