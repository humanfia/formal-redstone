import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1217 ≤ n < 1233` (`rounds_1217`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1217 items, with the next item in the line. -/
def start_1217 : Level := feedIn (canon 1217)

checkpoints round1217 := roundSchedule from start_1217

theorem round_1217 : Round 1217 :=
  round_of_run rfl round1217_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1218 items, with the next item in the line. -/
def start_1218 : Level := feedIn (canon 1218)

checkpoints round1218 := roundSchedule from start_1218

theorem round_1218 : Round 1218 :=
  round_of_run rfl round1218_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1219 items, with the next item in the line. -/
def start_1219 : Level := feedIn (canon 1219)

checkpoints round1219 := roundSchedule from start_1219

theorem round_1219 : Round 1219 :=
  round_of_run rfl round1219_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1220 items, with the next item in the line. -/
def start_1220 : Level := feedIn (canon 1220)

checkpoints round1220 := roundSchedule from start_1220

theorem round_1220 : Round 1220 :=
  round_of_run rfl round1220_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1221 items, with the next item in the line. -/
def start_1221 : Level := feedIn (canon 1221)

checkpoints round1221 := roundSchedule from start_1221

theorem round_1221 : Round 1221 :=
  round_of_run rfl round1221_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1222 items, with the next item in the line. -/
def start_1222 : Level := feedIn (canon 1222)

checkpoints round1222 := roundSchedule from start_1222

theorem round_1222 : Round 1222 :=
  round_of_run rfl round1222_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1223 items, with the next item in the line. -/
def start_1223 : Level := feedIn (canon 1223)

checkpoints round1223 := roundSchedule from start_1223

theorem round_1223 : Round 1223 :=
  round_of_run rfl round1223_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1224 items, with the next item in the line. -/
def start_1224 : Level := feedIn (canon 1224)

checkpoints round1224 := roundSchedule from start_1224

theorem round_1224 : Round 1224 :=
  round_of_run rfl round1224_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1225 items, with the next item in the line. -/
def start_1225 : Level := feedIn (canon 1225)

checkpoints round1225 := roundSchedule from start_1225

theorem round_1225 : Round 1225 :=
  round_of_run rfl round1225_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1226 items, with the next item in the line. -/
def start_1226 : Level := feedIn (canon 1226)

checkpoints round1226 := roundSchedule from start_1226

theorem round_1226 : Round 1226 :=
  round_of_run rfl round1226_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1227 items, with the next item in the line. -/
def start_1227 : Level := feedIn (canon 1227)

checkpoints round1227 := roundSchedule from start_1227

theorem round_1227 : Round 1227 :=
  round_of_run rfl round1227_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1228 items, with the next item in the line. -/
def start_1228 : Level := feedIn (canon 1228)

checkpoints round1228 := roundSchedule from start_1228

theorem round_1228 : Round 1228 :=
  round_of_run rfl round1228_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1229 items, with the next item in the line. -/
def start_1229 : Level := feedIn (canon 1229)

checkpoints round1229 := roundSchedule from start_1229

theorem round_1229 : Round 1229 :=
  round_of_run rfl round1229_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1230 items, with the next item in the line. -/
def start_1230 : Level := feedIn (canon 1230)

checkpoints round1230 := roundSchedule from start_1230

theorem round_1230 : Round 1230 :=
  round_of_run rfl round1230_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1231 items, with the next item in the line. -/
def start_1231 : Level := feedIn (canon 1231)

checkpoints round1231 := roundSchedule from start_1231

theorem round_1231 : Round 1231 :=
  round_of_run rfl round1231_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1232 items, with the next item in the line. -/
def start_1232 : Level := feedIn (canon 1232)

checkpoints round1232 := roundSchedule from start_1232

theorem round_1232 : Round 1232 :=
  round_of_run rfl round1232_run (by circuit_decide) (by circuit_decide)

theorem rounds_1217 (n : ℕ) (h1 : 1217 ≤ n) (h2 : n < 1233) : Round n := by
  interval_cases n
  exacts [
    round_1217, round_1218, round_1219, round_1220, round_1221, round_1222, round_1223, round_1224,
    round_1225, round_1226, round_1227, round_1228, round_1229, round_1230, round_1231, round_1232]

assert_standard_axioms rounds_1217

end Redstone.Exhaustive.ItemSorter
