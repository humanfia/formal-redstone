import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1281 ≤ n < 1297` (`rounds_1281`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1281 items, with the next item in the line. -/
def start_1281 : Level := feedIn (canon 1281)

checkpoints round1281 := roundSchedule from start_1281

theorem round_1281 : Round 1281 :=
  round_of_run rfl round1281_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1282 items, with the next item in the line. -/
def start_1282 : Level := feedIn (canon 1282)

checkpoints round1282 := roundSchedule from start_1282

theorem round_1282 : Round 1282 :=
  round_of_run rfl round1282_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1283 items, with the next item in the line. -/
def start_1283 : Level := feedIn (canon 1283)

checkpoints round1283 := roundSchedule from start_1283

theorem round_1283 : Round 1283 :=
  round_of_run rfl round1283_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1284 items, with the next item in the line. -/
def start_1284 : Level := feedIn (canon 1284)

checkpoints round1284 := roundSchedule from start_1284

theorem round_1284 : Round 1284 :=
  round_of_run rfl round1284_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1285 items, with the next item in the line. -/
def start_1285 : Level := feedIn (canon 1285)

checkpoints round1285 := roundSchedule from start_1285

theorem round_1285 : Round 1285 :=
  round_of_run rfl round1285_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1286 items, with the next item in the line. -/
def start_1286 : Level := feedIn (canon 1286)

checkpoints round1286 := roundSchedule from start_1286

theorem round_1286 : Round 1286 :=
  round_of_run rfl round1286_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1287 items, with the next item in the line. -/
def start_1287 : Level := feedIn (canon 1287)

checkpoints round1287 := roundSchedule from start_1287

theorem round_1287 : Round 1287 :=
  round_of_run rfl round1287_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1288 items, with the next item in the line. -/
def start_1288 : Level := feedIn (canon 1288)

checkpoints round1288 := roundSchedule from start_1288

theorem round_1288 : Round 1288 :=
  round_of_run rfl round1288_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1289 items, with the next item in the line. -/
def start_1289 : Level := feedIn (canon 1289)

checkpoints round1289 := roundSchedule from start_1289

theorem round_1289 : Round 1289 :=
  round_of_run rfl round1289_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1290 items, with the next item in the line. -/
def start_1290 : Level := feedIn (canon 1290)

checkpoints round1290 := roundSchedule from start_1290

theorem round_1290 : Round 1290 :=
  round_of_run rfl round1290_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1291 items, with the next item in the line. -/
def start_1291 : Level := feedIn (canon 1291)

checkpoints round1291 := roundSchedule from start_1291

theorem round_1291 : Round 1291 :=
  round_of_run rfl round1291_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1292 items, with the next item in the line. -/
def start_1292 : Level := feedIn (canon 1292)

checkpoints round1292 := roundSchedule from start_1292

theorem round_1292 : Round 1292 :=
  round_of_run rfl round1292_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1293 items, with the next item in the line. -/
def start_1293 : Level := feedIn (canon 1293)

checkpoints round1293 := roundSchedule from start_1293

theorem round_1293 : Round 1293 :=
  round_of_run rfl round1293_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1294 items, with the next item in the line. -/
def start_1294 : Level := feedIn (canon 1294)

checkpoints round1294 := roundSchedule from start_1294

theorem round_1294 : Round 1294 :=
  round_of_run rfl round1294_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1295 items, with the next item in the line. -/
def start_1295 : Level := feedIn (canon 1295)

checkpoints round1295 := roundSchedule from start_1295

theorem round_1295 : Round 1295 :=
  round_of_run rfl round1295_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1296 items, with the next item in the line. -/
def start_1296 : Level := feedIn (canon 1296)

checkpoints round1296 := roundSchedule from start_1296

theorem round_1296 : Round 1296 :=
  round_of_run rfl round1296_run (by circuit_decide) (by circuit_decide)

theorem rounds_1281 (n : ℕ) (h1 : 1281 ≤ n) (h2 : n < 1297) : Round n := by
  interval_cases n
  exacts [
    round_1281, round_1282, round_1283, round_1284, round_1285, round_1286, round_1287, round_1288,
    round_1289, round_1290, round_1291, round_1292, round_1293, round_1294, round_1295, round_1296]

assert_standard_axioms rounds_1281

end Redstone.Exhaustive.ItemSorter
