import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1185 ≤ n < 1201` (`rounds_1185`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1185 items, with the next item in the line. -/
def start_1185 : Level := feedIn (canon 1185)

checkpoints round1185 := roundSchedule from start_1185

theorem round_1185 : Round 1185 :=
  round_of_run rfl round1185_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1186 items, with the next item in the line. -/
def start_1186 : Level := feedIn (canon 1186)

checkpoints round1186 := roundSchedule from start_1186

theorem round_1186 : Round 1186 :=
  round_of_run rfl round1186_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1187 items, with the next item in the line. -/
def start_1187 : Level := feedIn (canon 1187)

checkpoints round1187 := roundSchedule from start_1187

theorem round_1187 : Round 1187 :=
  round_of_run rfl round1187_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1188 items, with the next item in the line. -/
def start_1188 : Level := feedIn (canon 1188)

checkpoints round1188 := roundSchedule from start_1188

theorem round_1188 : Round 1188 :=
  round_of_run rfl round1188_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1189 items, with the next item in the line. -/
def start_1189 : Level := feedIn (canon 1189)

checkpoints round1189 := roundSchedule from start_1189

theorem round_1189 : Round 1189 :=
  round_of_run rfl round1189_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1190 items, with the next item in the line. -/
def start_1190 : Level := feedIn (canon 1190)

checkpoints round1190 := roundSchedule from start_1190

theorem round_1190 : Round 1190 :=
  round_of_run rfl round1190_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1191 items, with the next item in the line. -/
def start_1191 : Level := feedIn (canon 1191)

checkpoints round1191 := roundSchedule from start_1191

theorem round_1191 : Round 1191 :=
  round_of_run rfl round1191_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1192 items, with the next item in the line. -/
def start_1192 : Level := feedIn (canon 1192)

checkpoints round1192 := roundSchedule from start_1192

theorem round_1192 : Round 1192 :=
  round_of_run rfl round1192_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1193 items, with the next item in the line. -/
def start_1193 : Level := feedIn (canon 1193)

checkpoints round1193 := roundSchedule from start_1193

theorem round_1193 : Round 1193 :=
  round_of_run rfl round1193_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1194 items, with the next item in the line. -/
def start_1194 : Level := feedIn (canon 1194)

checkpoints round1194 := roundSchedule from start_1194

theorem round_1194 : Round 1194 :=
  round_of_run rfl round1194_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1195 items, with the next item in the line. -/
def start_1195 : Level := feedIn (canon 1195)

checkpoints round1195 := roundSchedule from start_1195

theorem round_1195 : Round 1195 :=
  round_of_run rfl round1195_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1196 items, with the next item in the line. -/
def start_1196 : Level := feedIn (canon 1196)

checkpoints round1196 := roundSchedule from start_1196

theorem round_1196 : Round 1196 :=
  round_of_run rfl round1196_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1197 items, with the next item in the line. -/
def start_1197 : Level := feedIn (canon 1197)

checkpoints round1197 := roundSchedule from start_1197

theorem round_1197 : Round 1197 :=
  round_of_run rfl round1197_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1198 items, with the next item in the line. -/
def start_1198 : Level := feedIn (canon 1198)

checkpoints round1198 := roundSchedule from start_1198

theorem round_1198 : Round 1198 :=
  round_of_run rfl round1198_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1199 items, with the next item in the line. -/
def start_1199 : Level := feedIn (canon 1199)

checkpoints round1199 := roundSchedule from start_1199

theorem round_1199 : Round 1199 :=
  round_of_run rfl round1199_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1200 items, with the next item in the line. -/
def start_1200 : Level := feedIn (canon 1200)

checkpoints round1200 := roundSchedule from start_1200

theorem round_1200 : Round 1200 :=
  round_of_run rfl round1200_run (by circuit_decide) (by circuit_decide)

theorem rounds_1185 (n : ℕ) (h1 : 1185 ≤ n) (h2 : n < 1201) : Round n := by
  interval_cases n
  exacts [
    round_1185, round_1186, round_1187, round_1188, round_1189, round_1190, round_1191, round_1192,
    round_1193, round_1194, round_1195, round_1196, round_1197, round_1198, round_1199, round_1200]

assert_standard_axioms rounds_1185

end Redstone.Exhaustive.ItemSorter
