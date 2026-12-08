import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `817 ≤ n < 833` (`rounds_817`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 817 items, with the next item in the line. -/
def start_817 : Level := feedIn (canon 817)

checkpoints round817 := roundSchedule from start_817

theorem round_817 : Round 817 :=
  round_of_run rfl round817_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 818 items, with the next item in the line. -/
def start_818 : Level := feedIn (canon 818)

checkpoints round818 := roundSchedule from start_818

theorem round_818 : Round 818 :=
  round_of_run rfl round818_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 819 items, with the next item in the line. -/
def start_819 : Level := feedIn (canon 819)

checkpoints round819 := roundSchedule from start_819

theorem round_819 : Round 819 :=
  round_of_run rfl round819_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 820 items, with the next item in the line. -/
def start_820 : Level := feedIn (canon 820)

checkpoints round820 := roundSchedule from start_820

theorem round_820 : Round 820 :=
  round_of_run rfl round820_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 821 items, with the next item in the line. -/
def start_821 : Level := feedIn (canon 821)

checkpoints round821 := roundSchedule from start_821

theorem round_821 : Round 821 :=
  round_of_run rfl round821_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 822 items, with the next item in the line. -/
def start_822 : Level := feedIn (canon 822)

checkpoints round822 := roundSchedule from start_822

theorem round_822 : Round 822 :=
  round_of_run rfl round822_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 823 items, with the next item in the line. -/
def start_823 : Level := feedIn (canon 823)

checkpoints round823 := roundSchedule from start_823

theorem round_823 : Round 823 :=
  round_of_run rfl round823_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 824 items, with the next item in the line. -/
def start_824 : Level := feedIn (canon 824)

checkpoints round824 := roundSchedule from start_824

theorem round_824 : Round 824 :=
  round_of_run rfl round824_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 825 items, with the next item in the line. -/
def start_825 : Level := feedIn (canon 825)

checkpoints round825 := roundSchedule from start_825

theorem round_825 : Round 825 :=
  round_of_run rfl round825_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 826 items, with the next item in the line. -/
def start_826 : Level := feedIn (canon 826)

checkpoints round826 := roundSchedule from start_826

theorem round_826 : Round 826 :=
  round_of_run rfl round826_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 827 items, with the next item in the line. -/
def start_827 : Level := feedIn (canon 827)

checkpoints round827 := roundSchedule from start_827

theorem round_827 : Round 827 :=
  round_of_run rfl round827_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 828 items, with the next item in the line. -/
def start_828 : Level := feedIn (canon 828)

checkpoints round828 := roundSchedule from start_828

theorem round_828 : Round 828 :=
  round_of_run rfl round828_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 829 items, with the next item in the line. -/
def start_829 : Level := feedIn (canon 829)

checkpoints round829 := roundSchedule from start_829

theorem round_829 : Round 829 :=
  round_of_run rfl round829_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 830 items, with the next item in the line. -/
def start_830 : Level := feedIn (canon 830)

checkpoints round830 := roundSchedule from start_830

theorem round_830 : Round 830 :=
  round_of_run rfl round830_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 831 items, with the next item in the line. -/
def start_831 : Level := feedIn (canon 831)

checkpoints round831 := roundSchedule from start_831

theorem round_831 : Round 831 :=
  round_of_run rfl round831_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 832 items, with the next item in the line. -/
def start_832 : Level := feedIn (canon 832)

checkpoints round832 := roundSchedule from start_832

theorem round_832 : Round 832 :=
  round_of_run rfl round832_run (by circuit_decide) (by circuit_decide)

theorem rounds_817 (n : ℕ) (h1 : 817 ≤ n) (h2 : n < 833) : Round n := by
  interval_cases n
  exacts [
    round_817, round_818, round_819, round_820, round_821, round_822, round_823, round_824,
    round_825, round_826, round_827, round_828, round_829, round_830, round_831, round_832]

assert_standard_axioms rounds_817

end Redstone.Exhaustive.ItemSorter
