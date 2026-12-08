import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1089 ≤ n < 1105` (`rounds_1089`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1089 items, with the next item in the line. -/
def start_1089 : Level := feedIn (canon 1089)

checkpoints round1089 := roundSchedule from start_1089

theorem round_1089 : Round 1089 :=
  round_of_run rfl round1089_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1090 items, with the next item in the line. -/
def start_1090 : Level := feedIn (canon 1090)

checkpoints round1090 := roundSchedule from start_1090

theorem round_1090 : Round 1090 :=
  round_of_run rfl round1090_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1091 items, with the next item in the line. -/
def start_1091 : Level := feedIn (canon 1091)

checkpoints round1091 := roundSchedule from start_1091

theorem round_1091 : Round 1091 :=
  round_of_run rfl round1091_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1092 items, with the next item in the line. -/
def start_1092 : Level := feedIn (canon 1092)

checkpoints round1092 := roundSchedule from start_1092

theorem round_1092 : Round 1092 :=
  round_of_run rfl round1092_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1093 items, with the next item in the line. -/
def start_1093 : Level := feedIn (canon 1093)

checkpoints round1093 := roundSchedule from start_1093

theorem round_1093 : Round 1093 :=
  round_of_run rfl round1093_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1094 items, with the next item in the line. -/
def start_1094 : Level := feedIn (canon 1094)

checkpoints round1094 := roundSchedule from start_1094

theorem round_1094 : Round 1094 :=
  round_of_run rfl round1094_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1095 items, with the next item in the line. -/
def start_1095 : Level := feedIn (canon 1095)

checkpoints round1095 := roundSchedule from start_1095

theorem round_1095 : Round 1095 :=
  round_of_run rfl round1095_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1096 items, with the next item in the line. -/
def start_1096 : Level := feedIn (canon 1096)

checkpoints round1096 := roundSchedule from start_1096

theorem round_1096 : Round 1096 :=
  round_of_run rfl round1096_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1097 items, with the next item in the line. -/
def start_1097 : Level := feedIn (canon 1097)

checkpoints round1097 := roundSchedule from start_1097

theorem round_1097 : Round 1097 :=
  round_of_run rfl round1097_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1098 items, with the next item in the line. -/
def start_1098 : Level := feedIn (canon 1098)

checkpoints round1098 := roundSchedule from start_1098

theorem round_1098 : Round 1098 :=
  round_of_run rfl round1098_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1099 items, with the next item in the line. -/
def start_1099 : Level := feedIn (canon 1099)

checkpoints round1099 := roundSchedule from start_1099

theorem round_1099 : Round 1099 :=
  round_of_run rfl round1099_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1100 items, with the next item in the line. -/
def start_1100 : Level := feedIn (canon 1100)

checkpoints round1100 := roundSchedule from start_1100

theorem round_1100 : Round 1100 :=
  round_of_run rfl round1100_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1101 items, with the next item in the line. -/
def start_1101 : Level := feedIn (canon 1101)

checkpoints round1101 := roundSchedule from start_1101

theorem round_1101 : Round 1101 :=
  round_of_run rfl round1101_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1102 items, with the next item in the line. -/
def start_1102 : Level := feedIn (canon 1102)

checkpoints round1102 := roundSchedule from start_1102

theorem round_1102 : Round 1102 :=
  round_of_run rfl round1102_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1103 items, with the next item in the line. -/
def start_1103 : Level := feedIn (canon 1103)

checkpoints round1103 := roundSchedule from start_1103

theorem round_1103 : Round 1103 :=
  round_of_run rfl round1103_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1104 items, with the next item in the line. -/
def start_1104 : Level := feedIn (canon 1104)

checkpoints round1104 := roundSchedule from start_1104

theorem round_1104 : Round 1104 :=
  round_of_run rfl round1104_run (by circuit_decide) (by circuit_decide)

theorem rounds_1089 (n : ℕ) (h1 : 1089 ≤ n) (h2 : n < 1105) : Round n := by
  interval_cases n
  exacts [
    round_1089, round_1090, round_1091, round_1092, round_1093, round_1094, round_1095, round_1096,
    round_1097, round_1098, round_1099, round_1100, round_1101, round_1102, round_1103, round_1104]

assert_standard_axioms rounds_1089

end Redstone.Exhaustive.ItemSorter
