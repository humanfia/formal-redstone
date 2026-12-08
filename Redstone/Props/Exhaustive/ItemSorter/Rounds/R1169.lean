import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1169 ≤ n < 1185` (`rounds_1169`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1169 items, with the next item in the line. -/
def start_1169 : Level := feedIn (canon 1169)

checkpoints round1169 := roundSchedule from start_1169

theorem round_1169 : Round 1169 :=
  round_of_run rfl round1169_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1170 items, with the next item in the line. -/
def start_1170 : Level := feedIn (canon 1170)

checkpoints round1170 := roundSchedule from start_1170

theorem round_1170 : Round 1170 :=
  round_of_run rfl round1170_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1171 items, with the next item in the line. -/
def start_1171 : Level := feedIn (canon 1171)

checkpoints round1171 := roundSchedule from start_1171

theorem round_1171 : Round 1171 :=
  round_of_run rfl round1171_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1172 items, with the next item in the line. -/
def start_1172 : Level := feedIn (canon 1172)

checkpoints round1172 := roundSchedule from start_1172

theorem round_1172 : Round 1172 :=
  round_of_run rfl round1172_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1173 items, with the next item in the line. -/
def start_1173 : Level := feedIn (canon 1173)

checkpoints round1173 := roundSchedule from start_1173

theorem round_1173 : Round 1173 :=
  round_of_run rfl round1173_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1174 items, with the next item in the line. -/
def start_1174 : Level := feedIn (canon 1174)

checkpoints round1174 := roundSchedule from start_1174

theorem round_1174 : Round 1174 :=
  round_of_run rfl round1174_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1175 items, with the next item in the line. -/
def start_1175 : Level := feedIn (canon 1175)

checkpoints round1175 := roundSchedule from start_1175

theorem round_1175 : Round 1175 :=
  round_of_run rfl round1175_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1176 items, with the next item in the line. -/
def start_1176 : Level := feedIn (canon 1176)

checkpoints round1176 := roundSchedule from start_1176

theorem round_1176 : Round 1176 :=
  round_of_run rfl round1176_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1177 items, with the next item in the line. -/
def start_1177 : Level := feedIn (canon 1177)

checkpoints round1177 := roundSchedule from start_1177

theorem round_1177 : Round 1177 :=
  round_of_run rfl round1177_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1178 items, with the next item in the line. -/
def start_1178 : Level := feedIn (canon 1178)

checkpoints round1178 := roundSchedule from start_1178

theorem round_1178 : Round 1178 :=
  round_of_run rfl round1178_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1179 items, with the next item in the line. -/
def start_1179 : Level := feedIn (canon 1179)

checkpoints round1179 := roundSchedule from start_1179

theorem round_1179 : Round 1179 :=
  round_of_run rfl round1179_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1180 items, with the next item in the line. -/
def start_1180 : Level := feedIn (canon 1180)

checkpoints round1180 := roundSchedule from start_1180

theorem round_1180 : Round 1180 :=
  round_of_run rfl round1180_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1181 items, with the next item in the line. -/
def start_1181 : Level := feedIn (canon 1181)

checkpoints round1181 := roundSchedule from start_1181

theorem round_1181 : Round 1181 :=
  round_of_run rfl round1181_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1182 items, with the next item in the line. -/
def start_1182 : Level := feedIn (canon 1182)

checkpoints round1182 := roundSchedule from start_1182

theorem round_1182 : Round 1182 :=
  round_of_run rfl round1182_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1183 items, with the next item in the line. -/
def start_1183 : Level := feedIn (canon 1183)

checkpoints round1183 := roundSchedule from start_1183

theorem round_1183 : Round 1183 :=
  round_of_run rfl round1183_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1184 items, with the next item in the line. -/
def start_1184 : Level := feedIn (canon 1184)

checkpoints round1184 := roundSchedule from start_1184

theorem round_1184 : Round 1184 :=
  round_of_run rfl round1184_run (by circuit_decide) (by circuit_decide)

theorem rounds_1169 (n : ℕ) (h1 : 1169 ≤ n) (h2 : n < 1185) : Round n := by
  interval_cases n
  exacts [
    round_1169, round_1170, round_1171, round_1172, round_1173, round_1174, round_1175, round_1176,
    round_1177, round_1178, round_1179, round_1180, round_1181, round_1182, round_1183, round_1184]

assert_standard_axioms rounds_1169

end Redstone.Exhaustive.ItemSorter
