import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `913 ≤ n < 929` (`rounds_913`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 913 items, with the next item in the line. -/
def start_913 : Level := feedIn (canon 913)

checkpoints round913 := roundSchedule from start_913

theorem round_913 : Round 913 :=
  round_of_run rfl round913_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 914 items, with the next item in the line. -/
def start_914 : Level := feedIn (canon 914)

checkpoints round914 := roundSchedule from start_914

theorem round_914 : Round 914 :=
  round_of_run rfl round914_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 915 items, with the next item in the line. -/
def start_915 : Level := feedIn (canon 915)

checkpoints round915 := roundSchedule from start_915

theorem round_915 : Round 915 :=
  round_of_run rfl round915_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 916 items, with the next item in the line. -/
def start_916 : Level := feedIn (canon 916)

checkpoints round916 := roundSchedule from start_916

theorem round_916 : Round 916 :=
  round_of_run rfl round916_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 917 items, with the next item in the line. -/
def start_917 : Level := feedIn (canon 917)

checkpoints round917 := roundSchedule from start_917

theorem round_917 : Round 917 :=
  round_of_run rfl round917_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 918 items, with the next item in the line. -/
def start_918 : Level := feedIn (canon 918)

checkpoints round918 := roundSchedule from start_918

theorem round_918 : Round 918 :=
  round_of_run rfl round918_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 919 items, with the next item in the line. -/
def start_919 : Level := feedIn (canon 919)

checkpoints round919 := roundSchedule from start_919

theorem round_919 : Round 919 :=
  round_of_run rfl round919_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 920 items, with the next item in the line. -/
def start_920 : Level := feedIn (canon 920)

checkpoints round920 := roundSchedule from start_920

theorem round_920 : Round 920 :=
  round_of_run rfl round920_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 921 items, with the next item in the line. -/
def start_921 : Level := feedIn (canon 921)

checkpoints round921 := roundSchedule from start_921

theorem round_921 : Round 921 :=
  round_of_run rfl round921_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 922 items, with the next item in the line. -/
def start_922 : Level := feedIn (canon 922)

checkpoints round922 := roundSchedule from start_922

theorem round_922 : Round 922 :=
  round_of_run rfl round922_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 923 items, with the next item in the line. -/
def start_923 : Level := feedIn (canon 923)

checkpoints round923 := roundSchedule from start_923

theorem round_923 : Round 923 :=
  round_of_run rfl round923_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 924 items, with the next item in the line. -/
def start_924 : Level := feedIn (canon 924)

checkpoints round924 := roundSchedule from start_924

theorem round_924 : Round 924 :=
  round_of_run rfl round924_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 925 items, with the next item in the line. -/
def start_925 : Level := feedIn (canon 925)

checkpoints round925 := roundSchedule from start_925

theorem round_925 : Round 925 :=
  round_of_run rfl round925_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 926 items, with the next item in the line. -/
def start_926 : Level := feedIn (canon 926)

checkpoints round926 := roundSchedule from start_926

theorem round_926 : Round 926 :=
  round_of_run rfl round926_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 927 items, with the next item in the line. -/
def start_927 : Level := feedIn (canon 927)

checkpoints round927 := roundSchedule from start_927

theorem round_927 : Round 927 :=
  round_of_run rfl round927_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 928 items, with the next item in the line. -/
def start_928 : Level := feedIn (canon 928)

checkpoints round928 := roundSchedule from start_928

theorem round_928 : Round 928 :=
  round_of_run rfl round928_run (by circuit_decide) (by circuit_decide)

theorem rounds_913 (n : ℕ) (h1 : 913 ≤ n) (h2 : n < 929) : Round n := by
  interval_cases n
  exacts [
    round_913, round_914, round_915, round_916, round_917, round_918, round_919, round_920,
    round_921, round_922, round_923, round_924, round_925, round_926, round_927, round_928]

assert_standard_axioms rounds_913

end Redstone.Exhaustive.ItemSorter
