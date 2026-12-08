import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1105 ≤ n < 1121` (`rounds_1105`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1105 items, with the next item in the line. -/
def start_1105 : Level := feedIn (canon 1105)

checkpoints round1105 := roundSchedule from start_1105

theorem round_1105 : Round 1105 :=
  round_of_run rfl round1105_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1106 items, with the next item in the line. -/
def start_1106 : Level := feedIn (canon 1106)

checkpoints round1106 := roundSchedule from start_1106

theorem round_1106 : Round 1106 :=
  round_of_run rfl round1106_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1107 items, with the next item in the line. -/
def start_1107 : Level := feedIn (canon 1107)

checkpoints round1107 := roundSchedule from start_1107

theorem round_1107 : Round 1107 :=
  round_of_run rfl round1107_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1108 items, with the next item in the line. -/
def start_1108 : Level := feedIn (canon 1108)

checkpoints round1108 := roundSchedule from start_1108

theorem round_1108 : Round 1108 :=
  round_of_run rfl round1108_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1109 items, with the next item in the line. -/
def start_1109 : Level := feedIn (canon 1109)

checkpoints round1109 := roundSchedule from start_1109

theorem round_1109 : Round 1109 :=
  round_of_run rfl round1109_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1110 items, with the next item in the line. -/
def start_1110 : Level := feedIn (canon 1110)

checkpoints round1110 := roundSchedule from start_1110

theorem round_1110 : Round 1110 :=
  round_of_run rfl round1110_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1111 items, with the next item in the line. -/
def start_1111 : Level := feedIn (canon 1111)

checkpoints round1111 := roundSchedule from start_1111

theorem round_1111 : Round 1111 :=
  round_of_run rfl round1111_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1112 items, with the next item in the line. -/
def start_1112 : Level := feedIn (canon 1112)

checkpoints round1112 := roundSchedule from start_1112

theorem round_1112 : Round 1112 :=
  round_of_run rfl round1112_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1113 items, with the next item in the line. -/
def start_1113 : Level := feedIn (canon 1113)

checkpoints round1113 := roundSchedule from start_1113

theorem round_1113 : Round 1113 :=
  round_of_run rfl round1113_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1114 items, with the next item in the line. -/
def start_1114 : Level := feedIn (canon 1114)

checkpoints round1114 := roundSchedule from start_1114

theorem round_1114 : Round 1114 :=
  round_of_run rfl round1114_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1115 items, with the next item in the line. -/
def start_1115 : Level := feedIn (canon 1115)

checkpoints round1115 := roundSchedule from start_1115

theorem round_1115 : Round 1115 :=
  round_of_run rfl round1115_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1116 items, with the next item in the line. -/
def start_1116 : Level := feedIn (canon 1116)

checkpoints round1116 := roundSchedule from start_1116

theorem round_1116 : Round 1116 :=
  round_of_run rfl round1116_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1117 items, with the next item in the line. -/
def start_1117 : Level := feedIn (canon 1117)

checkpoints round1117 := roundSchedule from start_1117

theorem round_1117 : Round 1117 :=
  round_of_run rfl round1117_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1118 items, with the next item in the line. -/
def start_1118 : Level := feedIn (canon 1118)

checkpoints round1118 := roundSchedule from start_1118

theorem round_1118 : Round 1118 :=
  round_of_run rfl round1118_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1119 items, with the next item in the line. -/
def start_1119 : Level := feedIn (canon 1119)

checkpoints round1119 := roundSchedule from start_1119

theorem round_1119 : Round 1119 :=
  round_of_run rfl round1119_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1120 items, with the next item in the line. -/
def start_1120 : Level := feedIn (canon 1120)

checkpoints round1120 := roundSchedule from start_1120

theorem round_1120 : Round 1120 :=
  round_of_run rfl round1120_run (by circuit_decide) (by circuit_decide)

theorem rounds_1105 (n : ℕ) (h1 : 1105 ≤ n) (h2 : n < 1121) : Round n := by
  interval_cases n
  exacts [
    round_1105, round_1106, round_1107, round_1108, round_1109, round_1110, round_1111, round_1112,
    round_1113, round_1114, round_1115, round_1116, round_1117, round_1118, round_1119, round_1120]

assert_standard_axioms rounds_1105

end Redstone.Exhaustive.ItemSorter
