import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1441 ≤ n < 1457` (`rounds_1441`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1441 items, with the next item in the line. -/
def start_1441 : Level := feedIn (canon 1441)

checkpoints round1441 := roundSchedule from start_1441

theorem round_1441 : Round 1441 :=
  round_of_run rfl round1441_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1442 items, with the next item in the line. -/
def start_1442 : Level := feedIn (canon 1442)

checkpoints round1442 := roundSchedule from start_1442

theorem round_1442 : Round 1442 :=
  round_of_run rfl round1442_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1443 items, with the next item in the line. -/
def start_1443 : Level := feedIn (canon 1443)

checkpoints round1443 := roundSchedule from start_1443

theorem round_1443 : Round 1443 :=
  round_of_run rfl round1443_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1444 items, with the next item in the line. -/
def start_1444 : Level := feedIn (canon 1444)

checkpoints round1444 := roundSchedule from start_1444

theorem round_1444 : Round 1444 :=
  round_of_run rfl round1444_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1445 items, with the next item in the line. -/
def start_1445 : Level := feedIn (canon 1445)

checkpoints round1445 := roundSchedule from start_1445

theorem round_1445 : Round 1445 :=
  round_of_run rfl round1445_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1446 items, with the next item in the line. -/
def start_1446 : Level := feedIn (canon 1446)

checkpoints round1446 := roundSchedule from start_1446

theorem round_1446 : Round 1446 :=
  round_of_run rfl round1446_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1447 items, with the next item in the line. -/
def start_1447 : Level := feedIn (canon 1447)

checkpoints round1447 := roundSchedule from start_1447

theorem round_1447 : Round 1447 :=
  round_of_run rfl round1447_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1448 items, with the next item in the line. -/
def start_1448 : Level := feedIn (canon 1448)

checkpoints round1448 := roundSchedule from start_1448

theorem round_1448 : Round 1448 :=
  round_of_run rfl round1448_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1449 items, with the next item in the line. -/
def start_1449 : Level := feedIn (canon 1449)

checkpoints round1449 := roundSchedule from start_1449

theorem round_1449 : Round 1449 :=
  round_of_run rfl round1449_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1450 items, with the next item in the line. -/
def start_1450 : Level := feedIn (canon 1450)

checkpoints round1450 := roundSchedule from start_1450

theorem round_1450 : Round 1450 :=
  round_of_run rfl round1450_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1451 items, with the next item in the line. -/
def start_1451 : Level := feedIn (canon 1451)

checkpoints round1451 := roundSchedule from start_1451

theorem round_1451 : Round 1451 :=
  round_of_run rfl round1451_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1452 items, with the next item in the line. -/
def start_1452 : Level := feedIn (canon 1452)

checkpoints round1452 := roundSchedule from start_1452

theorem round_1452 : Round 1452 :=
  round_of_run rfl round1452_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1453 items, with the next item in the line. -/
def start_1453 : Level := feedIn (canon 1453)

checkpoints round1453 := roundSchedule from start_1453

theorem round_1453 : Round 1453 :=
  round_of_run rfl round1453_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1454 items, with the next item in the line. -/
def start_1454 : Level := feedIn (canon 1454)

checkpoints round1454 := roundSchedule from start_1454

theorem round_1454 : Round 1454 :=
  round_of_run rfl round1454_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1455 items, with the next item in the line. -/
def start_1455 : Level := feedIn (canon 1455)

checkpoints round1455 := roundSchedule from start_1455

theorem round_1455 : Round 1455 :=
  round_of_run rfl round1455_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1456 items, with the next item in the line. -/
def start_1456 : Level := feedIn (canon 1456)

checkpoints round1456 := roundSchedule from start_1456

theorem round_1456 : Round 1456 :=
  round_of_run rfl round1456_run (by circuit_decide) (by circuit_decide)

theorem rounds_1441 (n : ℕ) (h1 : 1441 ≤ n) (h2 : n < 1457) : Round n := by
  interval_cases n
  exacts [
    round_1441, round_1442, round_1443, round_1444, round_1445, round_1446, round_1447, round_1448,
    round_1449, round_1450, round_1451, round_1452, round_1453, round_1454, round_1455, round_1456]

assert_standard_axioms rounds_1441

end Redstone.Exhaustive.ItemSorter
