import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `833 ≤ n < 849` (`rounds_833`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 833 items, with the next item in the line. -/
def start_833 : Level := feedIn (canon 833)

checkpoints round833 := roundSchedule from start_833

theorem round_833 : Round 833 :=
  round_of_run rfl round833_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 834 items, with the next item in the line. -/
def start_834 : Level := feedIn (canon 834)

checkpoints round834 := roundSchedule from start_834

theorem round_834 : Round 834 :=
  round_of_run rfl round834_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 835 items, with the next item in the line. -/
def start_835 : Level := feedIn (canon 835)

checkpoints round835 := roundSchedule from start_835

theorem round_835 : Round 835 :=
  round_of_run rfl round835_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 836 items, with the next item in the line. -/
def start_836 : Level := feedIn (canon 836)

checkpoints round836 := roundSchedule from start_836

theorem round_836 : Round 836 :=
  round_of_run rfl round836_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 837 items, with the next item in the line. -/
def start_837 : Level := feedIn (canon 837)

checkpoints round837 := roundSchedule from start_837

theorem round_837 : Round 837 :=
  round_of_run rfl round837_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 838 items, with the next item in the line. -/
def start_838 : Level := feedIn (canon 838)

checkpoints round838 := roundSchedule from start_838

theorem round_838 : Round 838 :=
  round_of_run rfl round838_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 839 items, with the next item in the line. -/
def start_839 : Level := feedIn (canon 839)

checkpoints round839 := roundSchedule from start_839

theorem round_839 : Round 839 :=
  round_of_run rfl round839_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 840 items, with the next item in the line. -/
def start_840 : Level := feedIn (canon 840)

checkpoints round840 := roundSchedule from start_840

theorem round_840 : Round 840 :=
  round_of_run rfl round840_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 841 items, with the next item in the line. -/
def start_841 : Level := feedIn (canon 841)

checkpoints round841 := roundSchedule from start_841

theorem round_841 : Round 841 :=
  round_of_run rfl round841_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 842 items, with the next item in the line. -/
def start_842 : Level := feedIn (canon 842)

checkpoints round842 := roundSchedule from start_842

theorem round_842 : Round 842 :=
  round_of_run rfl round842_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 843 items, with the next item in the line. -/
def start_843 : Level := feedIn (canon 843)

checkpoints round843 := roundSchedule from start_843

theorem round_843 : Round 843 :=
  round_of_run rfl round843_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 844 items, with the next item in the line. -/
def start_844 : Level := feedIn (canon 844)

checkpoints round844 := roundSchedule from start_844

theorem round_844 : Round 844 :=
  round_of_run rfl round844_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 845 items, with the next item in the line. -/
def start_845 : Level := feedIn (canon 845)

checkpoints round845 := roundSchedule from start_845

theorem round_845 : Round 845 :=
  round_of_run rfl round845_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 846 items, with the next item in the line. -/
def start_846 : Level := feedIn (canon 846)

checkpoints round846 := roundSchedule from start_846

theorem round_846 : Round 846 :=
  round_of_run rfl round846_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 847 items, with the next item in the line. -/
def start_847 : Level := feedIn (canon 847)

checkpoints round847 := roundSchedule from start_847

theorem round_847 : Round 847 :=
  round_of_run rfl round847_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 848 items, with the next item in the line. -/
def start_848 : Level := feedIn (canon 848)

checkpoints round848 := roundSchedule from start_848

theorem round_848 : Round 848 :=
  round_of_run rfl round848_run (by circuit_decide) (by circuit_decide)

theorem rounds_833 (n : ℕ) (h1 : 833 ≤ n) (h2 : n < 849) : Round n := by
  interval_cases n
  exacts [
    round_833, round_834, round_835, round_836, round_837, round_838, round_839, round_840,
    round_841, round_842, round_843, round_844, round_845, round_846, round_847, round_848]

assert_standard_axioms rounds_833

end Redstone.Exhaustive.ItemSorter
