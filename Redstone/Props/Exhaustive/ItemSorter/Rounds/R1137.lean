import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1137 ≤ n < 1153` (`rounds_1137`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1137 items, with the next item in the line. -/
def start_1137 : Level := feedIn (canon 1137)

checkpoints round1137 := roundSchedule from start_1137

theorem round_1137 : Round 1137 :=
  round_of_run rfl round1137_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1138 items, with the next item in the line. -/
def start_1138 : Level := feedIn (canon 1138)

checkpoints round1138 := roundSchedule from start_1138

theorem round_1138 : Round 1138 :=
  round_of_run rfl round1138_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1139 items, with the next item in the line. -/
def start_1139 : Level := feedIn (canon 1139)

checkpoints round1139 := roundSchedule from start_1139

theorem round_1139 : Round 1139 :=
  round_of_run rfl round1139_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1140 items, with the next item in the line. -/
def start_1140 : Level := feedIn (canon 1140)

checkpoints round1140 := roundSchedule from start_1140

theorem round_1140 : Round 1140 :=
  round_of_run rfl round1140_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1141 items, with the next item in the line. -/
def start_1141 : Level := feedIn (canon 1141)

checkpoints round1141 := roundSchedule from start_1141

theorem round_1141 : Round 1141 :=
  round_of_run rfl round1141_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1142 items, with the next item in the line. -/
def start_1142 : Level := feedIn (canon 1142)

checkpoints round1142 := roundSchedule from start_1142

theorem round_1142 : Round 1142 :=
  round_of_run rfl round1142_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1143 items, with the next item in the line. -/
def start_1143 : Level := feedIn (canon 1143)

checkpoints round1143 := roundSchedule from start_1143

theorem round_1143 : Round 1143 :=
  round_of_run rfl round1143_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1144 items, with the next item in the line. -/
def start_1144 : Level := feedIn (canon 1144)

checkpoints round1144 := roundSchedule from start_1144

theorem round_1144 : Round 1144 :=
  round_of_run rfl round1144_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1145 items, with the next item in the line. -/
def start_1145 : Level := feedIn (canon 1145)

checkpoints round1145 := roundSchedule from start_1145

theorem round_1145 : Round 1145 :=
  round_of_run rfl round1145_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1146 items, with the next item in the line. -/
def start_1146 : Level := feedIn (canon 1146)

checkpoints round1146 := roundSchedule from start_1146

theorem round_1146 : Round 1146 :=
  round_of_run rfl round1146_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1147 items, with the next item in the line. -/
def start_1147 : Level := feedIn (canon 1147)

checkpoints round1147 := roundSchedule from start_1147

theorem round_1147 : Round 1147 :=
  round_of_run rfl round1147_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1148 items, with the next item in the line. -/
def start_1148 : Level := feedIn (canon 1148)

checkpoints round1148 := roundSchedule from start_1148

theorem round_1148 : Round 1148 :=
  round_of_run rfl round1148_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1149 items, with the next item in the line. -/
def start_1149 : Level := feedIn (canon 1149)

checkpoints round1149 := roundSchedule from start_1149

theorem round_1149 : Round 1149 :=
  round_of_run rfl round1149_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1150 items, with the next item in the line. -/
def start_1150 : Level := feedIn (canon 1150)

checkpoints round1150 := roundSchedule from start_1150

theorem round_1150 : Round 1150 :=
  round_of_run rfl round1150_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1151 items, with the next item in the line. -/
def start_1151 : Level := feedIn (canon 1151)

checkpoints round1151 := roundSchedule from start_1151

theorem round_1151 : Round 1151 :=
  round_of_run rfl round1151_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1152 items, with the next item in the line. -/
def start_1152 : Level := feedIn (canon 1152)

checkpoints round1152 := roundSchedule from start_1152

theorem round_1152 : Round 1152 :=
  round_of_run rfl round1152_run (by circuit_decide) (by circuit_decide)

theorem rounds_1137 (n : ℕ) (h1 : 1137 ≤ n) (h2 : n < 1153) : Round n := by
  interval_cases n
  exacts [
    round_1137, round_1138, round_1139, round_1140, round_1141, round_1142, round_1143, round_1144,
    round_1145, round_1146, round_1147, round_1148, round_1149, round_1150, round_1151, round_1152]

assert_standard_axioms rounds_1137

end Redstone.Exhaustive.ItemSorter
