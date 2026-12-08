import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1121 ≤ n < 1137` (`rounds_1121`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1121 items, with the next item in the line. -/
def start_1121 : Level := feedIn (canon 1121)

checkpoints round1121 := roundSchedule from start_1121

theorem round_1121 : Round 1121 :=
  round_of_run rfl round1121_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1122 items, with the next item in the line. -/
def start_1122 : Level := feedIn (canon 1122)

checkpoints round1122 := roundSchedule from start_1122

theorem round_1122 : Round 1122 :=
  round_of_run rfl round1122_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1123 items, with the next item in the line. -/
def start_1123 : Level := feedIn (canon 1123)

checkpoints round1123 := roundSchedule from start_1123

theorem round_1123 : Round 1123 :=
  round_of_run rfl round1123_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1124 items, with the next item in the line. -/
def start_1124 : Level := feedIn (canon 1124)

checkpoints round1124 := roundSchedule from start_1124

theorem round_1124 : Round 1124 :=
  round_of_run rfl round1124_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1125 items, with the next item in the line. -/
def start_1125 : Level := feedIn (canon 1125)

checkpoints round1125 := roundSchedule from start_1125

theorem round_1125 : Round 1125 :=
  round_of_run rfl round1125_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1126 items, with the next item in the line. -/
def start_1126 : Level := feedIn (canon 1126)

checkpoints round1126 := roundSchedule from start_1126

theorem round_1126 : Round 1126 :=
  round_of_run rfl round1126_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1127 items, with the next item in the line. -/
def start_1127 : Level := feedIn (canon 1127)

checkpoints round1127 := roundSchedule from start_1127

theorem round_1127 : Round 1127 :=
  round_of_run rfl round1127_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1128 items, with the next item in the line. -/
def start_1128 : Level := feedIn (canon 1128)

checkpoints round1128 := roundSchedule from start_1128

theorem round_1128 : Round 1128 :=
  round_of_run rfl round1128_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1129 items, with the next item in the line. -/
def start_1129 : Level := feedIn (canon 1129)

checkpoints round1129 := roundSchedule from start_1129

theorem round_1129 : Round 1129 :=
  round_of_run rfl round1129_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1130 items, with the next item in the line. -/
def start_1130 : Level := feedIn (canon 1130)

checkpoints round1130 := roundSchedule from start_1130

theorem round_1130 : Round 1130 :=
  round_of_run rfl round1130_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1131 items, with the next item in the line. -/
def start_1131 : Level := feedIn (canon 1131)

checkpoints round1131 := roundSchedule from start_1131

theorem round_1131 : Round 1131 :=
  round_of_run rfl round1131_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1132 items, with the next item in the line. -/
def start_1132 : Level := feedIn (canon 1132)

checkpoints round1132 := roundSchedule from start_1132

theorem round_1132 : Round 1132 :=
  round_of_run rfl round1132_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1133 items, with the next item in the line. -/
def start_1133 : Level := feedIn (canon 1133)

checkpoints round1133 := roundSchedule from start_1133

theorem round_1133 : Round 1133 :=
  round_of_run rfl round1133_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1134 items, with the next item in the line. -/
def start_1134 : Level := feedIn (canon 1134)

checkpoints round1134 := roundSchedule from start_1134

theorem round_1134 : Round 1134 :=
  round_of_run rfl round1134_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1135 items, with the next item in the line. -/
def start_1135 : Level := feedIn (canon 1135)

checkpoints round1135 := roundSchedule from start_1135

theorem round_1135 : Round 1135 :=
  round_of_run rfl round1135_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1136 items, with the next item in the line. -/
def start_1136 : Level := feedIn (canon 1136)

checkpoints round1136 := roundSchedule from start_1136

theorem round_1136 : Round 1136 :=
  round_of_run rfl round1136_run (by circuit_decide) (by circuit_decide)

theorem rounds_1121 (n : ℕ) (h1 : 1121 ≤ n) (h2 : n < 1137) : Round n := by
  interval_cases n
  exacts [
    round_1121, round_1122, round_1123, round_1124, round_1125, round_1126, round_1127, round_1128,
    round_1129, round_1130, round_1131, round_1132, round_1133, round_1134, round_1135, round_1136]

assert_standard_axioms rounds_1121

end Redstone.Exhaustive.ItemSorter
