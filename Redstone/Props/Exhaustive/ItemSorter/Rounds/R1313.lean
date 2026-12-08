import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1313 ≤ n < 1329` (`rounds_1313`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1313 items, with the next item in the line. -/
def start_1313 : Level := feedIn (canon 1313)

checkpoints round1313 := roundSchedule from start_1313

theorem round_1313 : Round 1313 :=
  round_of_run rfl round1313_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1314 items, with the next item in the line. -/
def start_1314 : Level := feedIn (canon 1314)

checkpoints round1314 := roundSchedule from start_1314

theorem round_1314 : Round 1314 :=
  round_of_run rfl round1314_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1315 items, with the next item in the line. -/
def start_1315 : Level := feedIn (canon 1315)

checkpoints round1315 := roundSchedule from start_1315

theorem round_1315 : Round 1315 :=
  round_of_run rfl round1315_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1316 items, with the next item in the line. -/
def start_1316 : Level := feedIn (canon 1316)

checkpoints round1316 := roundSchedule from start_1316

theorem round_1316 : Round 1316 :=
  round_of_run rfl round1316_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1317 items, with the next item in the line. -/
def start_1317 : Level := feedIn (canon 1317)

checkpoints round1317 := roundSchedule from start_1317

theorem round_1317 : Round 1317 :=
  round_of_run rfl round1317_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1318 items, with the next item in the line. -/
def start_1318 : Level := feedIn (canon 1318)

checkpoints round1318 := roundSchedule from start_1318

theorem round_1318 : Round 1318 :=
  round_of_run rfl round1318_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1319 items, with the next item in the line. -/
def start_1319 : Level := feedIn (canon 1319)

checkpoints round1319 := roundSchedule from start_1319

theorem round_1319 : Round 1319 :=
  round_of_run rfl round1319_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1320 items, with the next item in the line. -/
def start_1320 : Level := feedIn (canon 1320)

checkpoints round1320 := roundSchedule from start_1320

theorem round_1320 : Round 1320 :=
  round_of_run rfl round1320_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1321 items, with the next item in the line. -/
def start_1321 : Level := feedIn (canon 1321)

checkpoints round1321 := roundSchedule from start_1321

theorem round_1321 : Round 1321 :=
  round_of_run rfl round1321_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1322 items, with the next item in the line. -/
def start_1322 : Level := feedIn (canon 1322)

checkpoints round1322 := roundSchedule from start_1322

theorem round_1322 : Round 1322 :=
  round_of_run rfl round1322_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1323 items, with the next item in the line. -/
def start_1323 : Level := feedIn (canon 1323)

checkpoints round1323 := roundSchedule from start_1323

theorem round_1323 : Round 1323 :=
  round_of_run rfl round1323_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1324 items, with the next item in the line. -/
def start_1324 : Level := feedIn (canon 1324)

checkpoints round1324 := roundSchedule from start_1324

theorem round_1324 : Round 1324 :=
  round_of_run rfl round1324_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1325 items, with the next item in the line. -/
def start_1325 : Level := feedIn (canon 1325)

checkpoints round1325 := roundSchedule from start_1325

theorem round_1325 : Round 1325 :=
  round_of_run rfl round1325_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1326 items, with the next item in the line. -/
def start_1326 : Level := feedIn (canon 1326)

checkpoints round1326 := roundSchedule from start_1326

theorem round_1326 : Round 1326 :=
  round_of_run rfl round1326_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1327 items, with the next item in the line. -/
def start_1327 : Level := feedIn (canon 1327)

checkpoints round1327 := roundSchedule from start_1327

theorem round_1327 : Round 1327 :=
  round_of_run rfl round1327_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1328 items, with the next item in the line. -/
def start_1328 : Level := feedIn (canon 1328)

checkpoints round1328 := roundSchedule from start_1328

theorem round_1328 : Round 1328 :=
  round_of_run rfl round1328_run (by circuit_decide) (by circuit_decide)

theorem rounds_1313 (n : ℕ) (h1 : 1313 ≤ n) (h2 : n < 1329) : Round n := by
  interval_cases n
  exacts [
    round_1313, round_1314, round_1315, round_1316, round_1317, round_1318, round_1319, round_1320,
    round_1321, round_1322, round_1323, round_1324, round_1325, round_1326, round_1327, round_1328]

assert_standard_axioms rounds_1313

end Redstone.Exhaustive.ItemSorter
