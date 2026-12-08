import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `849 ≤ n < 865` (`rounds_849`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 849 items, with the next item in the line. -/
def start_849 : Level := feedIn (canon 849)

checkpoints round849 := roundSchedule from start_849

theorem round_849 : Round 849 :=
  round_of_run rfl round849_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 850 items, with the next item in the line. -/
def start_850 : Level := feedIn (canon 850)

checkpoints round850 := roundSchedule from start_850

theorem round_850 : Round 850 :=
  round_of_run rfl round850_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 851 items, with the next item in the line. -/
def start_851 : Level := feedIn (canon 851)

checkpoints round851 := roundSchedule from start_851

theorem round_851 : Round 851 :=
  round_of_run rfl round851_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 852 items, with the next item in the line. -/
def start_852 : Level := feedIn (canon 852)

checkpoints round852 := roundSchedule from start_852

theorem round_852 : Round 852 :=
  round_of_run rfl round852_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 853 items, with the next item in the line. -/
def start_853 : Level := feedIn (canon 853)

checkpoints round853 := roundSchedule from start_853

theorem round_853 : Round 853 :=
  round_of_run rfl round853_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 854 items, with the next item in the line. -/
def start_854 : Level := feedIn (canon 854)

checkpoints round854 := roundSchedule from start_854

theorem round_854 : Round 854 :=
  round_of_run rfl round854_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 855 items, with the next item in the line. -/
def start_855 : Level := feedIn (canon 855)

checkpoints round855 := roundSchedule from start_855

theorem round_855 : Round 855 :=
  round_of_run rfl round855_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 856 items, with the next item in the line. -/
def start_856 : Level := feedIn (canon 856)

checkpoints round856 := roundSchedule from start_856

theorem round_856 : Round 856 :=
  round_of_run rfl round856_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 857 items, with the next item in the line. -/
def start_857 : Level := feedIn (canon 857)

checkpoints round857 := roundSchedule from start_857

theorem round_857 : Round 857 :=
  round_of_run rfl round857_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 858 items, with the next item in the line. -/
def start_858 : Level := feedIn (canon 858)

checkpoints round858 := roundSchedule from start_858

theorem round_858 : Round 858 :=
  round_of_run rfl round858_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 859 items, with the next item in the line. -/
def start_859 : Level := feedIn (canon 859)

checkpoints round859 := roundSchedule from start_859

theorem round_859 : Round 859 :=
  round_of_run rfl round859_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 860 items, with the next item in the line. -/
def start_860 : Level := feedIn (canon 860)

checkpoints round860 := roundSchedule from start_860

theorem round_860 : Round 860 :=
  round_of_run rfl round860_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 861 items, with the next item in the line. -/
def start_861 : Level := feedIn (canon 861)

checkpoints round861 := roundSchedule from start_861

theorem round_861 : Round 861 :=
  round_of_run rfl round861_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 862 items, with the next item in the line. -/
def start_862 : Level := feedIn (canon 862)

checkpoints round862 := roundSchedule from start_862

theorem round_862 : Round 862 :=
  round_of_run rfl round862_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 863 items, with the next item in the line. -/
def start_863 : Level := feedIn (canon 863)

checkpoints round863 := roundSchedule from start_863

theorem round_863 : Round 863 :=
  round_of_run rfl round863_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 864 items, with the next item in the line. -/
def start_864 : Level := feedIn (canon 864)

checkpoints round864 := roundSchedule from start_864

theorem round_864 : Round 864 :=
  round_of_run rfl round864_run (by circuit_decide) (by circuit_decide)

theorem rounds_849 (n : ℕ) (h1 : 849 ≤ n) (h2 : n < 865) : Round n := by
  interval_cases n
  exacts [
    round_849, round_850, round_851, round_852, round_853, round_854, round_855, round_856,
    round_857, round_858, round_859, round_860, round_861, round_862, round_863, round_864]

assert_standard_axioms rounds_849

end Redstone.Exhaustive.ItemSorter
