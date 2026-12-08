import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1297 ≤ n < 1313` (`rounds_1297`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1297 items, with the next item in the line. -/
def start_1297 : Level := feedIn (canon 1297)

checkpoints round1297 := roundSchedule from start_1297

theorem round_1297 : Round 1297 :=
  round_of_run rfl round1297_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1298 items, with the next item in the line. -/
def start_1298 : Level := feedIn (canon 1298)

checkpoints round1298 := roundSchedule from start_1298

theorem round_1298 : Round 1298 :=
  round_of_run rfl round1298_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1299 items, with the next item in the line. -/
def start_1299 : Level := feedIn (canon 1299)

checkpoints round1299 := roundSchedule from start_1299

theorem round_1299 : Round 1299 :=
  round_of_run rfl round1299_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1300 items, with the next item in the line. -/
def start_1300 : Level := feedIn (canon 1300)

checkpoints round1300 := roundSchedule from start_1300

theorem round_1300 : Round 1300 :=
  round_of_run rfl round1300_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1301 items, with the next item in the line. -/
def start_1301 : Level := feedIn (canon 1301)

checkpoints round1301 := roundSchedule from start_1301

theorem round_1301 : Round 1301 :=
  round_of_run rfl round1301_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1302 items, with the next item in the line. -/
def start_1302 : Level := feedIn (canon 1302)

checkpoints round1302 := roundSchedule from start_1302

theorem round_1302 : Round 1302 :=
  round_of_run rfl round1302_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1303 items, with the next item in the line. -/
def start_1303 : Level := feedIn (canon 1303)

checkpoints round1303 := roundSchedule from start_1303

theorem round_1303 : Round 1303 :=
  round_of_run rfl round1303_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1304 items, with the next item in the line. -/
def start_1304 : Level := feedIn (canon 1304)

checkpoints round1304 := roundSchedule from start_1304

theorem round_1304 : Round 1304 :=
  round_of_run rfl round1304_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1305 items, with the next item in the line. -/
def start_1305 : Level := feedIn (canon 1305)

checkpoints round1305 := roundSchedule from start_1305

theorem round_1305 : Round 1305 :=
  round_of_run rfl round1305_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1306 items, with the next item in the line. -/
def start_1306 : Level := feedIn (canon 1306)

checkpoints round1306 := roundSchedule from start_1306

theorem round_1306 : Round 1306 :=
  round_of_run rfl round1306_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1307 items, with the next item in the line. -/
def start_1307 : Level := feedIn (canon 1307)

checkpoints round1307 := roundSchedule from start_1307

theorem round_1307 : Round 1307 :=
  round_of_run rfl round1307_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1308 items, with the next item in the line. -/
def start_1308 : Level := feedIn (canon 1308)

checkpoints round1308 := roundSchedule from start_1308

theorem round_1308 : Round 1308 :=
  round_of_run rfl round1308_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1309 items, with the next item in the line. -/
def start_1309 : Level := feedIn (canon 1309)

checkpoints round1309 := roundSchedule from start_1309

theorem round_1309 : Round 1309 :=
  round_of_run rfl round1309_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1310 items, with the next item in the line. -/
def start_1310 : Level := feedIn (canon 1310)

checkpoints round1310 := roundSchedule from start_1310

theorem round_1310 : Round 1310 :=
  round_of_run rfl round1310_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1311 items, with the next item in the line. -/
def start_1311 : Level := feedIn (canon 1311)

checkpoints round1311 := roundSchedule from start_1311

theorem round_1311 : Round 1311 :=
  round_of_run rfl round1311_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1312 items, with the next item in the line. -/
def start_1312 : Level := feedIn (canon 1312)

checkpoints round1312 := roundSchedule from start_1312

theorem round_1312 : Round 1312 :=
  round_of_run rfl round1312_run (by circuit_decide) (by circuit_decide)

theorem rounds_1297 (n : ℕ) (h1 : 1297 ≤ n) (h2 : n < 1313) : Round n := by
  interval_cases n
  exacts [
    round_1297, round_1298, round_1299, round_1300, round_1301, round_1302, round_1303, round_1304,
    round_1305, round_1306, round_1307, round_1308, round_1309, round_1310, round_1311, round_1312]

assert_standard_axioms rounds_1297

end Redstone.Exhaustive.ItemSorter
