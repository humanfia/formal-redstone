import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1489 ≤ n < 1505` (`rounds_1489`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1489 items, with the next item in the line. -/
def start_1489 : Level := feedIn (canon 1489)

checkpoints round1489 := roundSchedule from start_1489

theorem round_1489 : Round 1489 :=
  round_of_run rfl round1489_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1490 items, with the next item in the line. -/
def start_1490 : Level := feedIn (canon 1490)

checkpoints round1490 := roundSchedule from start_1490

theorem round_1490 : Round 1490 :=
  round_of_run rfl round1490_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1491 items, with the next item in the line. -/
def start_1491 : Level := feedIn (canon 1491)

checkpoints round1491 := roundSchedule from start_1491

theorem round_1491 : Round 1491 :=
  round_of_run rfl round1491_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1492 items, with the next item in the line. -/
def start_1492 : Level := feedIn (canon 1492)

checkpoints round1492 := roundSchedule from start_1492

theorem round_1492 : Round 1492 :=
  round_of_run rfl round1492_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1493 items, with the next item in the line. -/
def start_1493 : Level := feedIn (canon 1493)

checkpoints round1493 := roundSchedule from start_1493

theorem round_1493 : Round 1493 :=
  round_of_run rfl round1493_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1494 items, with the next item in the line. -/
def start_1494 : Level := feedIn (canon 1494)

checkpoints round1494 := roundSchedule from start_1494

theorem round_1494 : Round 1494 :=
  round_of_run rfl round1494_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1495 items, with the next item in the line. -/
def start_1495 : Level := feedIn (canon 1495)

checkpoints round1495 := roundSchedule from start_1495

theorem round_1495 : Round 1495 :=
  round_of_run rfl round1495_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1496 items, with the next item in the line. -/
def start_1496 : Level := feedIn (canon 1496)

checkpoints round1496 := roundSchedule from start_1496

theorem round_1496 : Round 1496 :=
  round_of_run rfl round1496_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1497 items, with the next item in the line. -/
def start_1497 : Level := feedIn (canon 1497)

checkpoints round1497 := roundSchedule from start_1497

theorem round_1497 : Round 1497 :=
  round_of_run rfl round1497_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1498 items, with the next item in the line. -/
def start_1498 : Level := feedIn (canon 1498)

checkpoints round1498 := roundSchedule from start_1498

theorem round_1498 : Round 1498 :=
  round_of_run rfl round1498_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1499 items, with the next item in the line. -/
def start_1499 : Level := feedIn (canon 1499)

checkpoints round1499 := roundSchedule from start_1499

theorem round_1499 : Round 1499 :=
  round_of_run rfl round1499_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1500 items, with the next item in the line. -/
def start_1500 : Level := feedIn (canon 1500)

checkpoints round1500 := roundSchedule from start_1500

theorem round_1500 : Round 1500 :=
  round_of_run rfl round1500_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1501 items, with the next item in the line. -/
def start_1501 : Level := feedIn (canon 1501)

checkpoints round1501 := roundSchedule from start_1501

theorem round_1501 : Round 1501 :=
  round_of_run rfl round1501_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1502 items, with the next item in the line. -/
def start_1502 : Level := feedIn (canon 1502)

checkpoints round1502 := roundSchedule from start_1502

theorem round_1502 : Round 1502 :=
  round_of_run rfl round1502_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1503 items, with the next item in the line. -/
def start_1503 : Level := feedIn (canon 1503)

checkpoints round1503 := roundSchedule from start_1503

theorem round_1503 : Round 1503 :=
  round_of_run rfl round1503_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1504 items, with the next item in the line. -/
def start_1504 : Level := feedIn (canon 1504)

checkpoints round1504 := roundSchedule from start_1504

theorem round_1504 : Round 1504 :=
  round_of_run rfl round1504_run (by circuit_decide) (by circuit_decide)

theorem rounds_1489 (n : ℕ) (h1 : 1489 ≤ n) (h2 : n < 1505) : Round n := by
  interval_cases n
  exacts [
    round_1489, round_1490, round_1491, round_1492, round_1493, round_1494, round_1495, round_1496,
    round_1497, round_1498, round_1499, round_1500, round_1501, round_1502, round_1503, round_1504]

assert_standard_axioms rounds_1489

end Redstone.Exhaustive.ItemSorter
