import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `897 ≤ n < 913` (`rounds_897`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 897 items, with the next item in the line. -/
def start_897 : Level := feedIn (canon 897)

checkpoints round897 := roundSchedule from start_897

theorem round_897 : Round 897 :=
  round_of_run rfl round897_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 898 items, with the next item in the line. -/
def start_898 : Level := feedIn (canon 898)

checkpoints round898 := roundSchedule from start_898

theorem round_898 : Round 898 :=
  round_of_run rfl round898_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 899 items, with the next item in the line. -/
def start_899 : Level := feedIn (canon 899)

checkpoints round899 := roundSchedule from start_899

theorem round_899 : Round 899 :=
  round_of_run rfl round899_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 900 items, with the next item in the line. -/
def start_900 : Level := feedIn (canon 900)

checkpoints round900 := roundSchedule from start_900

theorem round_900 : Round 900 :=
  round_of_run rfl round900_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 901 items, with the next item in the line. -/
def start_901 : Level := feedIn (canon 901)

checkpoints round901 := roundSchedule from start_901

theorem round_901 : Round 901 :=
  round_of_run rfl round901_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 902 items, with the next item in the line. -/
def start_902 : Level := feedIn (canon 902)

checkpoints round902 := roundSchedule from start_902

theorem round_902 : Round 902 :=
  round_of_run rfl round902_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 903 items, with the next item in the line. -/
def start_903 : Level := feedIn (canon 903)

checkpoints round903 := roundSchedule from start_903

theorem round_903 : Round 903 :=
  round_of_run rfl round903_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 904 items, with the next item in the line. -/
def start_904 : Level := feedIn (canon 904)

checkpoints round904 := roundSchedule from start_904

theorem round_904 : Round 904 :=
  round_of_run rfl round904_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 905 items, with the next item in the line. -/
def start_905 : Level := feedIn (canon 905)

checkpoints round905 := roundSchedule from start_905

theorem round_905 : Round 905 :=
  round_of_run rfl round905_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 906 items, with the next item in the line. -/
def start_906 : Level := feedIn (canon 906)

checkpoints round906 := roundSchedule from start_906

theorem round_906 : Round 906 :=
  round_of_run rfl round906_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 907 items, with the next item in the line. -/
def start_907 : Level := feedIn (canon 907)

checkpoints round907 := roundSchedule from start_907

theorem round_907 : Round 907 :=
  round_of_run rfl round907_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 908 items, with the next item in the line. -/
def start_908 : Level := feedIn (canon 908)

checkpoints round908 := roundSchedule from start_908

theorem round_908 : Round 908 :=
  round_of_run rfl round908_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 909 items, with the next item in the line. -/
def start_909 : Level := feedIn (canon 909)

checkpoints round909 := roundSchedule from start_909

theorem round_909 : Round 909 :=
  round_of_run rfl round909_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 910 items, with the next item in the line. -/
def start_910 : Level := feedIn (canon 910)

checkpoints round910 := roundSchedule from start_910

theorem round_910 : Round 910 :=
  round_of_run rfl round910_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 911 items, with the next item in the line. -/
def start_911 : Level := feedIn (canon 911)

checkpoints round911 := roundSchedule from start_911

theorem round_911 : Round 911 :=
  round_of_run rfl round911_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 912 items, with the next item in the line. -/
def start_912 : Level := feedIn (canon 912)

checkpoints round912 := roundSchedule from start_912

theorem round_912 : Round 912 :=
  round_of_run rfl round912_run (by circuit_decide) (by circuit_decide)

theorem rounds_897 (n : ℕ) (h1 : 897 ≤ n) (h2 : n < 913) : Round n := by
  interval_cases n
  exacts [
    round_897, round_898, round_899, round_900, round_901, round_902, round_903, round_904,
    round_905, round_906, round_907, round_908, round_909, round_910, round_911, round_912]

assert_standard_axioms rounds_897

end Redstone.Exhaustive.ItemSorter
