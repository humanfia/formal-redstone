import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `737 ≤ n < 753` (`rounds_737`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 737 items, with the next item in the line. -/
def start_737 : Level := feedIn (canon 737)

checkpoints round737 := roundSchedule from start_737

theorem round_737 : Round 737 :=
  round_of_run rfl round737_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 738 items, with the next item in the line. -/
def start_738 : Level := feedIn (canon 738)

checkpoints round738 := roundSchedule from start_738

theorem round_738 : Round 738 :=
  round_of_run rfl round738_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 739 items, with the next item in the line. -/
def start_739 : Level := feedIn (canon 739)

checkpoints round739 := roundSchedule from start_739

theorem round_739 : Round 739 :=
  round_of_run rfl round739_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 740 items, with the next item in the line. -/
def start_740 : Level := feedIn (canon 740)

checkpoints round740 := roundSchedule from start_740

theorem round_740 : Round 740 :=
  round_of_run rfl round740_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 741 items, with the next item in the line. -/
def start_741 : Level := feedIn (canon 741)

checkpoints round741 := roundSchedule from start_741

theorem round_741 : Round 741 :=
  round_of_run rfl round741_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 742 items, with the next item in the line. -/
def start_742 : Level := feedIn (canon 742)

checkpoints round742 := roundSchedule from start_742

theorem round_742 : Round 742 :=
  round_of_run rfl round742_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 743 items, with the next item in the line. -/
def start_743 : Level := feedIn (canon 743)

checkpoints round743 := roundSchedule from start_743

theorem round_743 : Round 743 :=
  round_of_run rfl round743_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 744 items, with the next item in the line. -/
def start_744 : Level := feedIn (canon 744)

checkpoints round744 := roundSchedule from start_744

theorem round_744 : Round 744 :=
  round_of_run rfl round744_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 745 items, with the next item in the line. -/
def start_745 : Level := feedIn (canon 745)

checkpoints round745 := roundSchedule from start_745

theorem round_745 : Round 745 :=
  round_of_run rfl round745_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 746 items, with the next item in the line. -/
def start_746 : Level := feedIn (canon 746)

checkpoints round746 := roundSchedule from start_746

theorem round_746 : Round 746 :=
  round_of_run rfl round746_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 747 items, with the next item in the line. -/
def start_747 : Level := feedIn (canon 747)

checkpoints round747 := roundSchedule from start_747

theorem round_747 : Round 747 :=
  round_of_run rfl round747_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 748 items, with the next item in the line. -/
def start_748 : Level := feedIn (canon 748)

checkpoints round748 := roundSchedule from start_748

theorem round_748 : Round 748 :=
  round_of_run rfl round748_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 749 items, with the next item in the line. -/
def start_749 : Level := feedIn (canon 749)

checkpoints round749 := roundSchedule from start_749

theorem round_749 : Round 749 :=
  round_of_run rfl round749_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 750 items, with the next item in the line. -/
def start_750 : Level := feedIn (canon 750)

checkpoints round750 := roundSchedule from start_750

theorem round_750 : Round 750 :=
  round_of_run rfl round750_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 751 items, with the next item in the line. -/
def start_751 : Level := feedIn (canon 751)

checkpoints round751 := roundSchedule from start_751

theorem round_751 : Round 751 :=
  round_of_run rfl round751_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 752 items, with the next item in the line. -/
def start_752 : Level := feedIn (canon 752)

checkpoints round752 := roundSchedule from start_752

theorem round_752 : Round 752 :=
  round_of_run rfl round752_run (by circuit_decide) (by circuit_decide)

theorem rounds_737 (n : ℕ) (h1 : 737 ≤ n) (h2 : n < 753) : Round n := by
  interval_cases n
  exacts [
    round_737, round_738, round_739, round_740, round_741, round_742, round_743, round_744,
    round_745, round_746, round_747, round_748, round_749, round_750, round_751, round_752]

assert_standard_axioms rounds_737

end Redstone.Exhaustive.ItemSorter
