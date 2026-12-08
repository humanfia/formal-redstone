import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1233 ≤ n < 1249` (`rounds_1233`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1233 items, with the next item in the line. -/
def start_1233 : Level := feedIn (canon 1233)

checkpoints round1233 := roundSchedule from start_1233

theorem round_1233 : Round 1233 :=
  round_of_run rfl round1233_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1234 items, with the next item in the line. -/
def start_1234 : Level := feedIn (canon 1234)

checkpoints round1234 := roundSchedule from start_1234

theorem round_1234 : Round 1234 :=
  round_of_run rfl round1234_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1235 items, with the next item in the line. -/
def start_1235 : Level := feedIn (canon 1235)

checkpoints round1235 := roundSchedule from start_1235

theorem round_1235 : Round 1235 :=
  round_of_run rfl round1235_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1236 items, with the next item in the line. -/
def start_1236 : Level := feedIn (canon 1236)

checkpoints round1236 := roundSchedule from start_1236

theorem round_1236 : Round 1236 :=
  round_of_run rfl round1236_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1237 items, with the next item in the line. -/
def start_1237 : Level := feedIn (canon 1237)

checkpoints round1237 := roundSchedule from start_1237

theorem round_1237 : Round 1237 :=
  round_of_run rfl round1237_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1238 items, with the next item in the line. -/
def start_1238 : Level := feedIn (canon 1238)

checkpoints round1238 := roundSchedule from start_1238

theorem round_1238 : Round 1238 :=
  round_of_run rfl round1238_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1239 items, with the next item in the line. -/
def start_1239 : Level := feedIn (canon 1239)

checkpoints round1239 := roundSchedule from start_1239

theorem round_1239 : Round 1239 :=
  round_of_run rfl round1239_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1240 items, with the next item in the line. -/
def start_1240 : Level := feedIn (canon 1240)

checkpoints round1240 := roundSchedule from start_1240

theorem round_1240 : Round 1240 :=
  round_of_run rfl round1240_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1241 items, with the next item in the line. -/
def start_1241 : Level := feedIn (canon 1241)

checkpoints round1241 := roundSchedule from start_1241

theorem round_1241 : Round 1241 :=
  round_of_run rfl round1241_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1242 items, with the next item in the line. -/
def start_1242 : Level := feedIn (canon 1242)

checkpoints round1242 := roundSchedule from start_1242

theorem round_1242 : Round 1242 :=
  round_of_run rfl round1242_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1243 items, with the next item in the line. -/
def start_1243 : Level := feedIn (canon 1243)

checkpoints round1243 := roundSchedule from start_1243

theorem round_1243 : Round 1243 :=
  round_of_run rfl round1243_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1244 items, with the next item in the line. -/
def start_1244 : Level := feedIn (canon 1244)

checkpoints round1244 := roundSchedule from start_1244

theorem round_1244 : Round 1244 :=
  round_of_run rfl round1244_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1245 items, with the next item in the line. -/
def start_1245 : Level := feedIn (canon 1245)

checkpoints round1245 := roundSchedule from start_1245

theorem round_1245 : Round 1245 :=
  round_of_run rfl round1245_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1246 items, with the next item in the line. -/
def start_1246 : Level := feedIn (canon 1246)

checkpoints round1246 := roundSchedule from start_1246

theorem round_1246 : Round 1246 :=
  round_of_run rfl round1246_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1247 items, with the next item in the line. -/
def start_1247 : Level := feedIn (canon 1247)

checkpoints round1247 := roundSchedule from start_1247

theorem round_1247 : Round 1247 :=
  round_of_run rfl round1247_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1248 items, with the next item in the line. -/
def start_1248 : Level := feedIn (canon 1248)

checkpoints round1248 := roundSchedule from start_1248

theorem round_1248 : Round 1248 :=
  round_of_run rfl round1248_run (by circuit_decide) (by circuit_decide)

theorem rounds_1233 (n : ℕ) (h1 : 1233 ≤ n) (h2 : n < 1249) : Round n := by
  interval_cases n
  exacts [
    round_1233, round_1234, round_1235, round_1236, round_1237, round_1238, round_1239, round_1240,
    round_1241, round_1242, round_1243, round_1244, round_1245, round_1246, round_1247, round_1248]

assert_standard_axioms rounds_1233

end Redstone.Exhaustive.ItemSorter
