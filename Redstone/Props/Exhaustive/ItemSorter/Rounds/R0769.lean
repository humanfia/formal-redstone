import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `769 ≤ n < 785` (`rounds_769`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 769 items, with the next item in the line. -/
def start_769 : Level := feedIn (canon 769)

checkpoints round769 := roundSchedule from start_769

theorem round_769 : Round 769 :=
  round_of_run rfl round769_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 770 items, with the next item in the line. -/
def start_770 : Level := feedIn (canon 770)

checkpoints round770 := roundSchedule from start_770

theorem round_770 : Round 770 :=
  round_of_run rfl round770_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 771 items, with the next item in the line. -/
def start_771 : Level := feedIn (canon 771)

checkpoints round771 := roundSchedule from start_771

theorem round_771 : Round 771 :=
  round_of_run rfl round771_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 772 items, with the next item in the line. -/
def start_772 : Level := feedIn (canon 772)

checkpoints round772 := roundSchedule from start_772

theorem round_772 : Round 772 :=
  round_of_run rfl round772_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 773 items, with the next item in the line. -/
def start_773 : Level := feedIn (canon 773)

checkpoints round773 := roundSchedule from start_773

theorem round_773 : Round 773 :=
  round_of_run rfl round773_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 774 items, with the next item in the line. -/
def start_774 : Level := feedIn (canon 774)

checkpoints round774 := roundSchedule from start_774

theorem round_774 : Round 774 :=
  round_of_run rfl round774_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 775 items, with the next item in the line. -/
def start_775 : Level := feedIn (canon 775)

checkpoints round775 := roundSchedule from start_775

theorem round_775 : Round 775 :=
  round_of_run rfl round775_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 776 items, with the next item in the line. -/
def start_776 : Level := feedIn (canon 776)

checkpoints round776 := roundSchedule from start_776

theorem round_776 : Round 776 :=
  round_of_run rfl round776_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 777 items, with the next item in the line. -/
def start_777 : Level := feedIn (canon 777)

checkpoints round777 := roundSchedule from start_777

theorem round_777 : Round 777 :=
  round_of_run rfl round777_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 778 items, with the next item in the line. -/
def start_778 : Level := feedIn (canon 778)

checkpoints round778 := roundSchedule from start_778

theorem round_778 : Round 778 :=
  round_of_run rfl round778_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 779 items, with the next item in the line. -/
def start_779 : Level := feedIn (canon 779)

checkpoints round779 := roundSchedule from start_779

theorem round_779 : Round 779 :=
  round_of_run rfl round779_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 780 items, with the next item in the line. -/
def start_780 : Level := feedIn (canon 780)

checkpoints round780 := roundSchedule from start_780

theorem round_780 : Round 780 :=
  round_of_run rfl round780_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 781 items, with the next item in the line. -/
def start_781 : Level := feedIn (canon 781)

checkpoints round781 := roundSchedule from start_781

theorem round_781 : Round 781 :=
  round_of_run rfl round781_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 782 items, with the next item in the line. -/
def start_782 : Level := feedIn (canon 782)

checkpoints round782 := roundSchedule from start_782

theorem round_782 : Round 782 :=
  round_of_run rfl round782_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 783 items, with the next item in the line. -/
def start_783 : Level := feedIn (canon 783)

checkpoints round783 := roundSchedule from start_783

theorem round_783 : Round 783 :=
  round_of_run rfl round783_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 784 items, with the next item in the line. -/
def start_784 : Level := feedIn (canon 784)

checkpoints round784 := roundSchedule from start_784

theorem round_784 : Round 784 :=
  round_of_run rfl round784_run (by circuit_decide) (by circuit_decide)

theorem rounds_769 (n : ℕ) (h1 : 769 ≤ n) (h2 : n < 785) : Round n := by
  interval_cases n
  exacts [
    round_769, round_770, round_771, round_772, round_773, round_774, round_775, round_776,
    round_777, round_778, round_779, round_780, round_781, round_782, round_783, round_784]

assert_standard_axioms rounds_769

end Redstone.Exhaustive.ItemSorter
