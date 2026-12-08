import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1057 ≤ n < 1073` (`rounds_1057`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1057 items, with the next item in the line. -/
def start_1057 : Level := feedIn (canon 1057)

checkpoints round1057 := roundSchedule from start_1057

theorem round_1057 : Round 1057 :=
  round_of_run rfl round1057_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1058 items, with the next item in the line. -/
def start_1058 : Level := feedIn (canon 1058)

checkpoints round1058 := roundSchedule from start_1058

theorem round_1058 : Round 1058 :=
  round_of_run rfl round1058_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1059 items, with the next item in the line. -/
def start_1059 : Level := feedIn (canon 1059)

checkpoints round1059 := roundSchedule from start_1059

theorem round_1059 : Round 1059 :=
  round_of_run rfl round1059_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1060 items, with the next item in the line. -/
def start_1060 : Level := feedIn (canon 1060)

checkpoints round1060 := roundSchedule from start_1060

theorem round_1060 : Round 1060 :=
  round_of_run rfl round1060_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1061 items, with the next item in the line. -/
def start_1061 : Level := feedIn (canon 1061)

checkpoints round1061 := roundSchedule from start_1061

theorem round_1061 : Round 1061 :=
  round_of_run rfl round1061_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1062 items, with the next item in the line. -/
def start_1062 : Level := feedIn (canon 1062)

checkpoints round1062 := roundSchedule from start_1062

theorem round_1062 : Round 1062 :=
  round_of_run rfl round1062_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1063 items, with the next item in the line. -/
def start_1063 : Level := feedIn (canon 1063)

checkpoints round1063 := roundSchedule from start_1063

theorem round_1063 : Round 1063 :=
  round_of_run rfl round1063_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1064 items, with the next item in the line. -/
def start_1064 : Level := feedIn (canon 1064)

checkpoints round1064 := roundSchedule from start_1064

theorem round_1064 : Round 1064 :=
  round_of_run rfl round1064_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1065 items, with the next item in the line. -/
def start_1065 : Level := feedIn (canon 1065)

checkpoints round1065 := roundSchedule from start_1065

theorem round_1065 : Round 1065 :=
  round_of_run rfl round1065_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1066 items, with the next item in the line. -/
def start_1066 : Level := feedIn (canon 1066)

checkpoints round1066 := roundSchedule from start_1066

theorem round_1066 : Round 1066 :=
  round_of_run rfl round1066_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1067 items, with the next item in the line. -/
def start_1067 : Level := feedIn (canon 1067)

checkpoints round1067 := roundSchedule from start_1067

theorem round_1067 : Round 1067 :=
  round_of_run rfl round1067_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1068 items, with the next item in the line. -/
def start_1068 : Level := feedIn (canon 1068)

checkpoints round1068 := roundSchedule from start_1068

theorem round_1068 : Round 1068 :=
  round_of_run rfl round1068_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1069 items, with the next item in the line. -/
def start_1069 : Level := feedIn (canon 1069)

checkpoints round1069 := roundSchedule from start_1069

theorem round_1069 : Round 1069 :=
  round_of_run rfl round1069_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1070 items, with the next item in the line. -/
def start_1070 : Level := feedIn (canon 1070)

checkpoints round1070 := roundSchedule from start_1070

theorem round_1070 : Round 1070 :=
  round_of_run rfl round1070_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1071 items, with the next item in the line. -/
def start_1071 : Level := feedIn (canon 1071)

checkpoints round1071 := roundSchedule from start_1071

theorem round_1071 : Round 1071 :=
  round_of_run rfl round1071_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1072 items, with the next item in the line. -/
def start_1072 : Level := feedIn (canon 1072)

checkpoints round1072 := roundSchedule from start_1072

theorem round_1072 : Round 1072 :=
  round_of_run rfl round1072_run (by circuit_decide) (by circuit_decide)

theorem rounds_1057 (n : ℕ) (h1 : 1057 ≤ n) (h2 : n < 1073) : Round n := by
  interval_cases n
  exacts [
    round_1057, round_1058, round_1059, round_1060, round_1061, round_1062, round_1063, round_1064,
    round_1065, round_1066, round_1067, round_1068, round_1069, round_1070, round_1071, round_1072]

assert_standard_axioms rounds_1057

end Redstone.Exhaustive.ItemSorter
