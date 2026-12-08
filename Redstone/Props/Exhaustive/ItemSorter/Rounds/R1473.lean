import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1473 ≤ n < 1489` (`rounds_1473`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1473 items, with the next item in the line. -/
def start_1473 : Level := feedIn (canon 1473)

checkpoints round1473 := roundSchedule from start_1473

theorem round_1473 : Round 1473 :=
  round_of_run rfl round1473_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1474 items, with the next item in the line. -/
def start_1474 : Level := feedIn (canon 1474)

checkpoints round1474 := roundSchedule from start_1474

theorem round_1474 : Round 1474 :=
  round_of_run rfl round1474_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1475 items, with the next item in the line. -/
def start_1475 : Level := feedIn (canon 1475)

checkpoints round1475 := roundSchedule from start_1475

theorem round_1475 : Round 1475 :=
  round_of_run rfl round1475_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1476 items, with the next item in the line. -/
def start_1476 : Level := feedIn (canon 1476)

checkpoints round1476 := roundSchedule from start_1476

theorem round_1476 : Round 1476 :=
  round_of_run rfl round1476_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1477 items, with the next item in the line. -/
def start_1477 : Level := feedIn (canon 1477)

checkpoints round1477 := roundSchedule from start_1477

theorem round_1477 : Round 1477 :=
  round_of_run rfl round1477_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1478 items, with the next item in the line. -/
def start_1478 : Level := feedIn (canon 1478)

checkpoints round1478 := roundSchedule from start_1478

theorem round_1478 : Round 1478 :=
  round_of_run rfl round1478_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1479 items, with the next item in the line. -/
def start_1479 : Level := feedIn (canon 1479)

checkpoints round1479 := roundSchedule from start_1479

theorem round_1479 : Round 1479 :=
  round_of_run rfl round1479_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1480 items, with the next item in the line. -/
def start_1480 : Level := feedIn (canon 1480)

checkpoints round1480 := roundSchedule from start_1480

theorem round_1480 : Round 1480 :=
  round_of_run rfl round1480_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1481 items, with the next item in the line. -/
def start_1481 : Level := feedIn (canon 1481)

checkpoints round1481 := roundSchedule from start_1481

theorem round_1481 : Round 1481 :=
  round_of_run rfl round1481_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1482 items, with the next item in the line. -/
def start_1482 : Level := feedIn (canon 1482)

checkpoints round1482 := roundSchedule from start_1482

theorem round_1482 : Round 1482 :=
  round_of_run rfl round1482_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1483 items, with the next item in the line. -/
def start_1483 : Level := feedIn (canon 1483)

checkpoints round1483 := roundSchedule from start_1483

theorem round_1483 : Round 1483 :=
  round_of_run rfl round1483_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1484 items, with the next item in the line. -/
def start_1484 : Level := feedIn (canon 1484)

checkpoints round1484 := roundSchedule from start_1484

theorem round_1484 : Round 1484 :=
  round_of_run rfl round1484_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1485 items, with the next item in the line. -/
def start_1485 : Level := feedIn (canon 1485)

checkpoints round1485 := roundSchedule from start_1485

theorem round_1485 : Round 1485 :=
  round_of_run rfl round1485_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1486 items, with the next item in the line. -/
def start_1486 : Level := feedIn (canon 1486)

checkpoints round1486 := roundSchedule from start_1486

theorem round_1486 : Round 1486 :=
  round_of_run rfl round1486_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1487 items, with the next item in the line. -/
def start_1487 : Level := feedIn (canon 1487)

checkpoints round1487 := roundSchedule from start_1487

theorem round_1487 : Round 1487 :=
  round_of_run rfl round1487_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1488 items, with the next item in the line. -/
def start_1488 : Level := feedIn (canon 1488)

checkpoints round1488 := roundSchedule from start_1488

theorem round_1488 : Round 1488 :=
  round_of_run rfl round1488_run (by circuit_decide) (by circuit_decide)

theorem rounds_1473 (n : ℕ) (h1 : 1473 ≤ n) (h2 : n < 1489) : Round n := by
  interval_cases n
  exacts [
    round_1473, round_1474, round_1475, round_1476, round_1477, round_1478, round_1479, round_1480,
    round_1481, round_1482, round_1483, round_1484, round_1485, round_1486, round_1487, round_1488]

assert_standard_axioms rounds_1473

end Redstone.Exhaustive.ItemSorter
