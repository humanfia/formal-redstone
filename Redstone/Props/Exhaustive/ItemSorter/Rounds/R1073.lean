import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1073 ≤ n < 1089` (`rounds_1073`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1073 items, with the next item in the line. -/
def start_1073 : Level := feedIn (canon 1073)

checkpoints round1073 := roundSchedule from start_1073

theorem round_1073 : Round 1073 :=
  round_of_run rfl round1073_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1074 items, with the next item in the line. -/
def start_1074 : Level := feedIn (canon 1074)

checkpoints round1074 := roundSchedule from start_1074

theorem round_1074 : Round 1074 :=
  round_of_run rfl round1074_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1075 items, with the next item in the line. -/
def start_1075 : Level := feedIn (canon 1075)

checkpoints round1075 := roundSchedule from start_1075

theorem round_1075 : Round 1075 :=
  round_of_run rfl round1075_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1076 items, with the next item in the line. -/
def start_1076 : Level := feedIn (canon 1076)

checkpoints round1076 := roundSchedule from start_1076

theorem round_1076 : Round 1076 :=
  round_of_run rfl round1076_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1077 items, with the next item in the line. -/
def start_1077 : Level := feedIn (canon 1077)

checkpoints round1077 := roundSchedule from start_1077

theorem round_1077 : Round 1077 :=
  round_of_run rfl round1077_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1078 items, with the next item in the line. -/
def start_1078 : Level := feedIn (canon 1078)

checkpoints round1078 := roundSchedule from start_1078

theorem round_1078 : Round 1078 :=
  round_of_run rfl round1078_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1079 items, with the next item in the line. -/
def start_1079 : Level := feedIn (canon 1079)

checkpoints round1079 := roundSchedule from start_1079

theorem round_1079 : Round 1079 :=
  round_of_run rfl round1079_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1080 items, with the next item in the line. -/
def start_1080 : Level := feedIn (canon 1080)

checkpoints round1080 := roundSchedule from start_1080

theorem round_1080 : Round 1080 :=
  round_of_run rfl round1080_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1081 items, with the next item in the line. -/
def start_1081 : Level := feedIn (canon 1081)

checkpoints round1081 := roundSchedule from start_1081

theorem round_1081 : Round 1081 :=
  round_of_run rfl round1081_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1082 items, with the next item in the line. -/
def start_1082 : Level := feedIn (canon 1082)

checkpoints round1082 := roundSchedule from start_1082

theorem round_1082 : Round 1082 :=
  round_of_run rfl round1082_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1083 items, with the next item in the line. -/
def start_1083 : Level := feedIn (canon 1083)

checkpoints round1083 := roundSchedule from start_1083

theorem round_1083 : Round 1083 :=
  round_of_run rfl round1083_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1084 items, with the next item in the line. -/
def start_1084 : Level := feedIn (canon 1084)

checkpoints round1084 := roundSchedule from start_1084

theorem round_1084 : Round 1084 :=
  round_of_run rfl round1084_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1085 items, with the next item in the line. -/
def start_1085 : Level := feedIn (canon 1085)

checkpoints round1085 := roundSchedule from start_1085

theorem round_1085 : Round 1085 :=
  round_of_run rfl round1085_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1086 items, with the next item in the line. -/
def start_1086 : Level := feedIn (canon 1086)

checkpoints round1086 := roundSchedule from start_1086

theorem round_1086 : Round 1086 :=
  round_of_run rfl round1086_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1087 items, with the next item in the line. -/
def start_1087 : Level := feedIn (canon 1087)

checkpoints round1087 := roundSchedule from start_1087

theorem round_1087 : Round 1087 :=
  round_of_run rfl round1087_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1088 items, with the next item in the line. -/
def start_1088 : Level := feedIn (canon 1088)

checkpoints round1088 := roundSchedule from start_1088

theorem round_1088 : Round 1088 :=
  round_of_run rfl round1088_run (by circuit_decide) (by circuit_decide)

theorem rounds_1073 (n : ℕ) (h1 : 1073 ≤ n) (h2 : n < 1089) : Round n := by
  interval_cases n
  exacts [
    round_1073, round_1074, round_1075, round_1076, round_1077, round_1078, round_1079, round_1080,
    round_1081, round_1082, round_1083, round_1084, round_1085, round_1086, round_1087, round_1088]

assert_standard_axioms rounds_1073

end Redstone.Exhaustive.ItemSorter
