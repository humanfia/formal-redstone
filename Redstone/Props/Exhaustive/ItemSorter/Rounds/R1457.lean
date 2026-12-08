import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1457 ≤ n < 1473` (`rounds_1457`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1457 items, with the next item in the line. -/
def start_1457 : Level := feedIn (canon 1457)

checkpoints round1457 := roundSchedule from start_1457

theorem round_1457 : Round 1457 :=
  round_of_run rfl round1457_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1458 items, with the next item in the line. -/
def start_1458 : Level := feedIn (canon 1458)

checkpoints round1458 := roundSchedule from start_1458

theorem round_1458 : Round 1458 :=
  round_of_run rfl round1458_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1459 items, with the next item in the line. -/
def start_1459 : Level := feedIn (canon 1459)

checkpoints round1459 := roundSchedule from start_1459

theorem round_1459 : Round 1459 :=
  round_of_run rfl round1459_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1460 items, with the next item in the line. -/
def start_1460 : Level := feedIn (canon 1460)

checkpoints round1460 := roundSchedule from start_1460

theorem round_1460 : Round 1460 :=
  round_of_run rfl round1460_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1461 items, with the next item in the line. -/
def start_1461 : Level := feedIn (canon 1461)

checkpoints round1461 := roundSchedule from start_1461

theorem round_1461 : Round 1461 :=
  round_of_run rfl round1461_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1462 items, with the next item in the line. -/
def start_1462 : Level := feedIn (canon 1462)

checkpoints round1462 := roundSchedule from start_1462

theorem round_1462 : Round 1462 :=
  round_of_run rfl round1462_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1463 items, with the next item in the line. -/
def start_1463 : Level := feedIn (canon 1463)

checkpoints round1463 := roundSchedule from start_1463

theorem round_1463 : Round 1463 :=
  round_of_run rfl round1463_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1464 items, with the next item in the line. -/
def start_1464 : Level := feedIn (canon 1464)

checkpoints round1464 := roundSchedule from start_1464

theorem round_1464 : Round 1464 :=
  round_of_run rfl round1464_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1465 items, with the next item in the line. -/
def start_1465 : Level := feedIn (canon 1465)

checkpoints round1465 := roundSchedule from start_1465

theorem round_1465 : Round 1465 :=
  round_of_run rfl round1465_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1466 items, with the next item in the line. -/
def start_1466 : Level := feedIn (canon 1466)

checkpoints round1466 := roundSchedule from start_1466

theorem round_1466 : Round 1466 :=
  round_of_run rfl round1466_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1467 items, with the next item in the line. -/
def start_1467 : Level := feedIn (canon 1467)

checkpoints round1467 := roundSchedule from start_1467

theorem round_1467 : Round 1467 :=
  round_of_run rfl round1467_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1468 items, with the next item in the line. -/
def start_1468 : Level := feedIn (canon 1468)

checkpoints round1468 := roundSchedule from start_1468

theorem round_1468 : Round 1468 :=
  round_of_run rfl round1468_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1469 items, with the next item in the line. -/
def start_1469 : Level := feedIn (canon 1469)

checkpoints round1469 := roundSchedule from start_1469

theorem round_1469 : Round 1469 :=
  round_of_run rfl round1469_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1470 items, with the next item in the line. -/
def start_1470 : Level := feedIn (canon 1470)

checkpoints round1470 := roundSchedule from start_1470

theorem round_1470 : Round 1470 :=
  round_of_run rfl round1470_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1471 items, with the next item in the line. -/
def start_1471 : Level := feedIn (canon 1471)

checkpoints round1471 := roundSchedule from start_1471

theorem round_1471 : Round 1471 :=
  round_of_run rfl round1471_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1472 items, with the next item in the line. -/
def start_1472 : Level := feedIn (canon 1472)

checkpoints round1472 := roundSchedule from start_1472

theorem round_1472 : Round 1472 :=
  round_of_run rfl round1472_run (by circuit_decide) (by circuit_decide)

theorem rounds_1457 (n : ℕ) (h1 : 1457 ≤ n) (h2 : n < 1473) : Round n := by
  interval_cases n
  exacts [
    round_1457, round_1458, round_1459, round_1460, round_1461, round_1462, round_1463, round_1464,
    round_1465, round_1466, round_1467, round_1468, round_1469, round_1470, round_1471, round_1472]

assert_standard_axioms rounds_1457

end Redstone.Exhaustive.ItemSorter
