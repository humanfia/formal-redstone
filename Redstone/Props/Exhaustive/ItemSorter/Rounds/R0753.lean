import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `753 ≤ n < 769` (`rounds_753`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 753 items, with the next item in the line. -/
def start_753 : Level := feedIn (canon 753)

checkpoints round753 := roundSchedule from start_753

theorem round_753 : Round 753 :=
  round_of_run rfl round753_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 754 items, with the next item in the line. -/
def start_754 : Level := feedIn (canon 754)

checkpoints round754 := roundSchedule from start_754

theorem round_754 : Round 754 :=
  round_of_run rfl round754_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 755 items, with the next item in the line. -/
def start_755 : Level := feedIn (canon 755)

checkpoints round755 := roundSchedule from start_755

theorem round_755 : Round 755 :=
  round_of_run rfl round755_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 756 items, with the next item in the line. -/
def start_756 : Level := feedIn (canon 756)

checkpoints round756 := roundSchedule from start_756

theorem round_756 : Round 756 :=
  round_of_run rfl round756_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 757 items, with the next item in the line. -/
def start_757 : Level := feedIn (canon 757)

checkpoints round757 := roundSchedule from start_757

theorem round_757 : Round 757 :=
  round_of_run rfl round757_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 758 items, with the next item in the line. -/
def start_758 : Level := feedIn (canon 758)

checkpoints round758 := roundSchedule from start_758

theorem round_758 : Round 758 :=
  round_of_run rfl round758_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 759 items, with the next item in the line. -/
def start_759 : Level := feedIn (canon 759)

checkpoints round759 := roundSchedule from start_759

theorem round_759 : Round 759 :=
  round_of_run rfl round759_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 760 items, with the next item in the line. -/
def start_760 : Level := feedIn (canon 760)

checkpoints round760 := roundSchedule from start_760

theorem round_760 : Round 760 :=
  round_of_run rfl round760_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 761 items, with the next item in the line. -/
def start_761 : Level := feedIn (canon 761)

checkpoints round761 := roundSchedule from start_761

theorem round_761 : Round 761 :=
  round_of_run rfl round761_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 762 items, with the next item in the line. -/
def start_762 : Level := feedIn (canon 762)

checkpoints round762 := roundSchedule from start_762

theorem round_762 : Round 762 :=
  round_of_run rfl round762_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 763 items, with the next item in the line. -/
def start_763 : Level := feedIn (canon 763)

checkpoints round763 := roundSchedule from start_763

theorem round_763 : Round 763 :=
  round_of_run rfl round763_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 764 items, with the next item in the line. -/
def start_764 : Level := feedIn (canon 764)

checkpoints round764 := roundSchedule from start_764

theorem round_764 : Round 764 :=
  round_of_run rfl round764_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 765 items, with the next item in the line. -/
def start_765 : Level := feedIn (canon 765)

checkpoints round765 := roundSchedule from start_765

theorem round_765 : Round 765 :=
  round_of_run rfl round765_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 766 items, with the next item in the line. -/
def start_766 : Level := feedIn (canon 766)

checkpoints round766 := roundSchedule from start_766

theorem round_766 : Round 766 :=
  round_of_run rfl round766_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 767 items, with the next item in the line. -/
def start_767 : Level := feedIn (canon 767)

checkpoints round767 := roundSchedule from start_767

theorem round_767 : Round 767 :=
  round_of_run rfl round767_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 768 items, with the next item in the line. -/
def start_768 : Level := feedIn (canon 768)

checkpoints round768 := roundSchedule from start_768

theorem round_768 : Round 768 :=
  round_of_run rfl round768_run (by circuit_decide) (by circuit_decide)

theorem rounds_753 (n : ℕ) (h1 : 753 ≤ n) (h2 : n < 769) : Round n := by
  interval_cases n
  exacts [
    round_753, round_754, round_755, round_756, round_757, round_758, round_759, round_760,
    round_761, round_762, round_763, round_764, round_765, round_766, round_767, round_768]

assert_standard_axioms rounds_753

end Redstone.Exhaustive.ItemSorter
