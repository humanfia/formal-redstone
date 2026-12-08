import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1345 ≤ n < 1361` (`rounds_1345`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1345 items, with the next item in the line. -/
def start_1345 : Level := feedIn (canon 1345)

checkpoints round1345 := roundSchedule from start_1345

theorem round_1345 : Round 1345 :=
  round_of_run rfl round1345_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1346 items, with the next item in the line. -/
def start_1346 : Level := feedIn (canon 1346)

checkpoints round1346 := roundSchedule from start_1346

theorem round_1346 : Round 1346 :=
  round_of_run rfl round1346_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1347 items, with the next item in the line. -/
def start_1347 : Level := feedIn (canon 1347)

checkpoints round1347 := roundSchedule from start_1347

theorem round_1347 : Round 1347 :=
  round_of_run rfl round1347_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1348 items, with the next item in the line. -/
def start_1348 : Level := feedIn (canon 1348)

checkpoints round1348 := roundSchedule from start_1348

theorem round_1348 : Round 1348 :=
  round_of_run rfl round1348_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1349 items, with the next item in the line. -/
def start_1349 : Level := feedIn (canon 1349)

checkpoints round1349 := roundSchedule from start_1349

theorem round_1349 : Round 1349 :=
  round_of_run rfl round1349_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1350 items, with the next item in the line. -/
def start_1350 : Level := feedIn (canon 1350)

checkpoints round1350 := roundSchedule from start_1350

theorem round_1350 : Round 1350 :=
  round_of_run rfl round1350_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1351 items, with the next item in the line. -/
def start_1351 : Level := feedIn (canon 1351)

checkpoints round1351 := roundSchedule from start_1351

theorem round_1351 : Round 1351 :=
  round_of_run rfl round1351_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1352 items, with the next item in the line. -/
def start_1352 : Level := feedIn (canon 1352)

checkpoints round1352 := roundSchedule from start_1352

theorem round_1352 : Round 1352 :=
  round_of_run rfl round1352_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1353 items, with the next item in the line. -/
def start_1353 : Level := feedIn (canon 1353)

checkpoints round1353 := roundSchedule from start_1353

theorem round_1353 : Round 1353 :=
  round_of_run rfl round1353_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1354 items, with the next item in the line. -/
def start_1354 : Level := feedIn (canon 1354)

checkpoints round1354 := roundSchedule from start_1354

theorem round_1354 : Round 1354 :=
  round_of_run rfl round1354_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1355 items, with the next item in the line. -/
def start_1355 : Level := feedIn (canon 1355)

checkpoints round1355 := roundSchedule from start_1355

theorem round_1355 : Round 1355 :=
  round_of_run rfl round1355_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1356 items, with the next item in the line. -/
def start_1356 : Level := feedIn (canon 1356)

checkpoints round1356 := roundSchedule from start_1356

theorem round_1356 : Round 1356 :=
  round_of_run rfl round1356_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1357 items, with the next item in the line. -/
def start_1357 : Level := feedIn (canon 1357)

checkpoints round1357 := roundSchedule from start_1357

theorem round_1357 : Round 1357 :=
  round_of_run rfl round1357_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1358 items, with the next item in the line. -/
def start_1358 : Level := feedIn (canon 1358)

checkpoints round1358 := roundSchedule from start_1358

theorem round_1358 : Round 1358 :=
  round_of_run rfl round1358_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1359 items, with the next item in the line. -/
def start_1359 : Level := feedIn (canon 1359)

checkpoints round1359 := roundSchedule from start_1359

theorem round_1359 : Round 1359 :=
  round_of_run rfl round1359_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1360 items, with the next item in the line. -/
def start_1360 : Level := feedIn (canon 1360)

checkpoints round1360 := roundSchedule from start_1360

theorem round_1360 : Round 1360 :=
  round_of_run rfl round1360_run (by circuit_decide) (by circuit_decide)

theorem rounds_1345 (n : ℕ) (h1 : 1345 ≤ n) (h2 : n < 1361) : Round n := by
  interval_cases n
  exacts [
    round_1345, round_1346, round_1347, round_1348, round_1349, round_1350, round_1351, round_1352,
    round_1353, round_1354, round_1355, round_1356, round_1357, round_1358, round_1359, round_1360]

assert_standard_axioms rounds_1345

end Redstone.Exhaustive.ItemSorter
