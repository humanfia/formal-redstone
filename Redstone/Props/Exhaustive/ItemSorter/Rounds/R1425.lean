import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1425 ≤ n < 1441` (`rounds_1425`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1425 items, with the next item in the line. -/
def start_1425 : Level := feedIn (canon 1425)

checkpoints round1425 := roundSchedule from start_1425

theorem round_1425 : Round 1425 :=
  round_of_run rfl round1425_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1426 items, with the next item in the line. -/
def start_1426 : Level := feedIn (canon 1426)

checkpoints round1426 := roundSchedule from start_1426

theorem round_1426 : Round 1426 :=
  round_of_run rfl round1426_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1427 items, with the next item in the line. -/
def start_1427 : Level := feedIn (canon 1427)

checkpoints round1427 := roundSchedule from start_1427

theorem round_1427 : Round 1427 :=
  round_of_run rfl round1427_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1428 items, with the next item in the line. -/
def start_1428 : Level := feedIn (canon 1428)

checkpoints round1428 := roundSchedule from start_1428

theorem round_1428 : Round 1428 :=
  round_of_run rfl round1428_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1429 items, with the next item in the line. -/
def start_1429 : Level := feedIn (canon 1429)

checkpoints round1429 := roundSchedule from start_1429

theorem round_1429 : Round 1429 :=
  round_of_run rfl round1429_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1430 items, with the next item in the line. -/
def start_1430 : Level := feedIn (canon 1430)

checkpoints round1430 := roundSchedule from start_1430

theorem round_1430 : Round 1430 :=
  round_of_run rfl round1430_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1431 items, with the next item in the line. -/
def start_1431 : Level := feedIn (canon 1431)

checkpoints round1431 := roundSchedule from start_1431

theorem round_1431 : Round 1431 :=
  round_of_run rfl round1431_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1432 items, with the next item in the line. -/
def start_1432 : Level := feedIn (canon 1432)

checkpoints round1432 := roundSchedule from start_1432

theorem round_1432 : Round 1432 :=
  round_of_run rfl round1432_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1433 items, with the next item in the line. -/
def start_1433 : Level := feedIn (canon 1433)

checkpoints round1433 := roundSchedule from start_1433

theorem round_1433 : Round 1433 :=
  round_of_run rfl round1433_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1434 items, with the next item in the line. -/
def start_1434 : Level := feedIn (canon 1434)

checkpoints round1434 := roundSchedule from start_1434

theorem round_1434 : Round 1434 :=
  round_of_run rfl round1434_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1435 items, with the next item in the line. -/
def start_1435 : Level := feedIn (canon 1435)

checkpoints round1435 := roundSchedule from start_1435

theorem round_1435 : Round 1435 :=
  round_of_run rfl round1435_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1436 items, with the next item in the line. -/
def start_1436 : Level := feedIn (canon 1436)

checkpoints round1436 := roundSchedule from start_1436

theorem round_1436 : Round 1436 :=
  round_of_run rfl round1436_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1437 items, with the next item in the line. -/
def start_1437 : Level := feedIn (canon 1437)

checkpoints round1437 := roundSchedule from start_1437

theorem round_1437 : Round 1437 :=
  round_of_run rfl round1437_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1438 items, with the next item in the line. -/
def start_1438 : Level := feedIn (canon 1438)

checkpoints round1438 := roundSchedule from start_1438

theorem round_1438 : Round 1438 :=
  round_of_run rfl round1438_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1439 items, with the next item in the line. -/
def start_1439 : Level := feedIn (canon 1439)

checkpoints round1439 := roundSchedule from start_1439

theorem round_1439 : Round 1439 :=
  round_of_run rfl round1439_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1440 items, with the next item in the line. -/
def start_1440 : Level := feedIn (canon 1440)

checkpoints round1440 := roundSchedule from start_1440

theorem round_1440 : Round 1440 :=
  round_of_run rfl round1440_run (by circuit_decide) (by circuit_decide)

theorem rounds_1425 (n : ℕ) (h1 : 1425 ≤ n) (h2 : n < 1441) : Round n := by
  interval_cases n
  exacts [
    round_1425, round_1426, round_1427, round_1428, round_1429, round_1430, round_1431, round_1432,
    round_1433, round_1434, round_1435, round_1436, round_1437, round_1438, round_1439, round_1440]

assert_standard_axioms rounds_1425

end Redstone.Exhaustive.ItemSorter
