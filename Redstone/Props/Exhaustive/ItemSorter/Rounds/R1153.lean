import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1153 ≤ n < 1169` (`rounds_1153`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1153 items, with the next item in the line. -/
def start_1153 : Level := feedIn (canon 1153)

checkpoints round1153 := roundSchedule from start_1153

theorem round_1153 : Round 1153 :=
  round_of_run rfl round1153_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1154 items, with the next item in the line. -/
def start_1154 : Level := feedIn (canon 1154)

checkpoints round1154 := roundSchedule from start_1154

theorem round_1154 : Round 1154 :=
  round_of_run rfl round1154_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1155 items, with the next item in the line. -/
def start_1155 : Level := feedIn (canon 1155)

checkpoints round1155 := roundSchedule from start_1155

theorem round_1155 : Round 1155 :=
  round_of_run rfl round1155_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1156 items, with the next item in the line. -/
def start_1156 : Level := feedIn (canon 1156)

checkpoints round1156 := roundSchedule from start_1156

theorem round_1156 : Round 1156 :=
  round_of_run rfl round1156_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1157 items, with the next item in the line. -/
def start_1157 : Level := feedIn (canon 1157)

checkpoints round1157 := roundSchedule from start_1157

theorem round_1157 : Round 1157 :=
  round_of_run rfl round1157_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1158 items, with the next item in the line. -/
def start_1158 : Level := feedIn (canon 1158)

checkpoints round1158 := roundSchedule from start_1158

theorem round_1158 : Round 1158 :=
  round_of_run rfl round1158_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1159 items, with the next item in the line. -/
def start_1159 : Level := feedIn (canon 1159)

checkpoints round1159 := roundSchedule from start_1159

theorem round_1159 : Round 1159 :=
  round_of_run rfl round1159_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1160 items, with the next item in the line. -/
def start_1160 : Level := feedIn (canon 1160)

checkpoints round1160 := roundSchedule from start_1160

theorem round_1160 : Round 1160 :=
  round_of_run rfl round1160_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1161 items, with the next item in the line. -/
def start_1161 : Level := feedIn (canon 1161)

checkpoints round1161 := roundSchedule from start_1161

theorem round_1161 : Round 1161 :=
  round_of_run rfl round1161_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1162 items, with the next item in the line. -/
def start_1162 : Level := feedIn (canon 1162)

checkpoints round1162 := roundSchedule from start_1162

theorem round_1162 : Round 1162 :=
  round_of_run rfl round1162_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1163 items, with the next item in the line. -/
def start_1163 : Level := feedIn (canon 1163)

checkpoints round1163 := roundSchedule from start_1163

theorem round_1163 : Round 1163 :=
  round_of_run rfl round1163_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1164 items, with the next item in the line. -/
def start_1164 : Level := feedIn (canon 1164)

checkpoints round1164 := roundSchedule from start_1164

theorem round_1164 : Round 1164 :=
  round_of_run rfl round1164_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1165 items, with the next item in the line. -/
def start_1165 : Level := feedIn (canon 1165)

checkpoints round1165 := roundSchedule from start_1165

theorem round_1165 : Round 1165 :=
  round_of_run rfl round1165_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1166 items, with the next item in the line. -/
def start_1166 : Level := feedIn (canon 1166)

checkpoints round1166 := roundSchedule from start_1166

theorem round_1166 : Round 1166 :=
  round_of_run rfl round1166_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1167 items, with the next item in the line. -/
def start_1167 : Level := feedIn (canon 1167)

checkpoints round1167 := roundSchedule from start_1167

theorem round_1167 : Round 1167 :=
  round_of_run rfl round1167_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1168 items, with the next item in the line. -/
def start_1168 : Level := feedIn (canon 1168)

checkpoints round1168 := roundSchedule from start_1168

theorem round_1168 : Round 1168 :=
  round_of_run rfl round1168_run (by circuit_decide) (by circuit_decide)

theorem rounds_1153 (n : ℕ) (h1 : 1153 ≤ n) (h2 : n < 1169) : Round n := by
  interval_cases n
  exacts [
    round_1153, round_1154, round_1155, round_1156, round_1157, round_1158, round_1159, round_1160,
    round_1161, round_1162, round_1163, round_1164, round_1165, round_1166, round_1167, round_1168]

assert_standard_axioms rounds_1153

end Redstone.Exhaustive.ItemSorter
