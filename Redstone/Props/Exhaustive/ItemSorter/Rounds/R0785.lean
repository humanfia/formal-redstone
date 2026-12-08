import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `785 ≤ n < 801` (`rounds_785`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 785 items, with the next item in the line. -/
def start_785 : Level := feedIn (canon 785)

checkpoints round785 := roundSchedule from start_785

theorem round_785 : Round 785 :=
  round_of_run rfl round785_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 786 items, with the next item in the line. -/
def start_786 : Level := feedIn (canon 786)

checkpoints round786 := roundSchedule from start_786

theorem round_786 : Round 786 :=
  round_of_run rfl round786_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 787 items, with the next item in the line. -/
def start_787 : Level := feedIn (canon 787)

checkpoints round787 := roundSchedule from start_787

theorem round_787 : Round 787 :=
  round_of_run rfl round787_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 788 items, with the next item in the line. -/
def start_788 : Level := feedIn (canon 788)

checkpoints round788 := roundSchedule from start_788

theorem round_788 : Round 788 :=
  round_of_run rfl round788_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 789 items, with the next item in the line. -/
def start_789 : Level := feedIn (canon 789)

checkpoints round789 := roundSchedule from start_789

theorem round_789 : Round 789 :=
  round_of_run rfl round789_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 790 items, with the next item in the line. -/
def start_790 : Level := feedIn (canon 790)

checkpoints round790 := roundSchedule from start_790

theorem round_790 : Round 790 :=
  round_of_run rfl round790_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 791 items, with the next item in the line. -/
def start_791 : Level := feedIn (canon 791)

checkpoints round791 := roundSchedule from start_791

theorem round_791 : Round 791 :=
  round_of_run rfl round791_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 792 items, with the next item in the line. -/
def start_792 : Level := feedIn (canon 792)

checkpoints round792 := roundSchedule from start_792

theorem round_792 : Round 792 :=
  round_of_run rfl round792_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 793 items, with the next item in the line. -/
def start_793 : Level := feedIn (canon 793)

checkpoints round793 := roundSchedule from start_793

theorem round_793 : Round 793 :=
  round_of_run rfl round793_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 794 items, with the next item in the line. -/
def start_794 : Level := feedIn (canon 794)

checkpoints round794 := roundSchedule from start_794

theorem round_794 : Round 794 :=
  round_of_run rfl round794_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 795 items, with the next item in the line. -/
def start_795 : Level := feedIn (canon 795)

checkpoints round795 := roundSchedule from start_795

theorem round_795 : Round 795 :=
  round_of_run rfl round795_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 796 items, with the next item in the line. -/
def start_796 : Level := feedIn (canon 796)

checkpoints round796 := roundSchedule from start_796

theorem round_796 : Round 796 :=
  round_of_run rfl round796_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 797 items, with the next item in the line. -/
def start_797 : Level := feedIn (canon 797)

checkpoints round797 := roundSchedule from start_797

theorem round_797 : Round 797 :=
  round_of_run rfl round797_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 798 items, with the next item in the line. -/
def start_798 : Level := feedIn (canon 798)

checkpoints round798 := roundSchedule from start_798

theorem round_798 : Round 798 :=
  round_of_run rfl round798_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 799 items, with the next item in the line. -/
def start_799 : Level := feedIn (canon 799)

checkpoints round799 := roundSchedule from start_799

theorem round_799 : Round 799 :=
  round_of_run rfl round799_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 800 items, with the next item in the line. -/
def start_800 : Level := feedIn (canon 800)

checkpoints round800 := roundSchedule from start_800

theorem round_800 : Round 800 :=
  round_of_run rfl round800_run (by circuit_decide) (by circuit_decide)

theorem rounds_785 (n : ℕ) (h1 : 785 ≤ n) (h2 : n < 801) : Round n := by
  interval_cases n
  exacts [
    round_785, round_786, round_787, round_788, round_789, round_790, round_791, round_792,
    round_793, round_794, round_795, round_796, round_797, round_798, round_799, round_800]

assert_standard_axioms rounds_785

end Redstone.Exhaustive.ItemSorter
