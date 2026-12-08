import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1521 ≤ n < 1537` (`rounds_1521`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1521 items, with the next item in the line. -/
def start_1521 : Level := feedIn (canon 1521)

checkpoints round1521 := roundSchedule from start_1521

theorem round_1521 : Round 1521 :=
  round_of_run rfl round1521_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1522 items, with the next item in the line. -/
def start_1522 : Level := feedIn (canon 1522)

checkpoints round1522 := roundSchedule from start_1522

theorem round_1522 : Round 1522 :=
  round_of_run rfl round1522_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1523 items, with the next item in the line. -/
def start_1523 : Level := feedIn (canon 1523)

checkpoints round1523 := roundSchedule from start_1523

theorem round_1523 : Round 1523 :=
  round_of_run rfl round1523_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1524 items, with the next item in the line. -/
def start_1524 : Level := feedIn (canon 1524)

checkpoints round1524 := roundSchedule from start_1524

theorem round_1524 : Round 1524 :=
  round_of_run rfl round1524_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1525 items, with the next item in the line. -/
def start_1525 : Level := feedIn (canon 1525)

checkpoints round1525 := roundSchedule from start_1525

theorem round_1525 : Round 1525 :=
  round_of_run rfl round1525_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1526 items, with the next item in the line. -/
def start_1526 : Level := feedIn (canon 1526)

checkpoints round1526 := roundSchedule from start_1526

theorem round_1526 : Round 1526 :=
  round_of_run rfl round1526_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1527 items, with the next item in the line. -/
def start_1527 : Level := feedIn (canon 1527)

checkpoints round1527 := roundSchedule from start_1527

theorem round_1527 : Round 1527 :=
  round_of_run rfl round1527_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1528 items, with the next item in the line. -/
def start_1528 : Level := feedIn (canon 1528)

checkpoints round1528 := roundSchedule from start_1528

theorem round_1528 : Round 1528 :=
  round_of_run rfl round1528_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1529 items, with the next item in the line. -/
def start_1529 : Level := feedIn (canon 1529)

checkpoints round1529 := roundSchedule from start_1529

theorem round_1529 : Round 1529 :=
  round_of_run rfl round1529_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1530 items, with the next item in the line. -/
def start_1530 : Level := feedIn (canon 1530)

checkpoints round1530 := roundSchedule from start_1530

theorem round_1530 : Round 1530 :=
  round_of_run rfl round1530_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1531 items, with the next item in the line. -/
def start_1531 : Level := feedIn (canon 1531)

checkpoints round1531 := roundSchedule from start_1531

theorem round_1531 : Round 1531 :=
  round_of_run rfl round1531_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1532 items, with the next item in the line. -/
def start_1532 : Level := feedIn (canon 1532)

checkpoints round1532 := roundSchedule from start_1532

theorem round_1532 : Round 1532 :=
  round_of_run rfl round1532_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1533 items, with the next item in the line. -/
def start_1533 : Level := feedIn (canon 1533)

checkpoints round1533 := roundSchedule from start_1533

theorem round_1533 : Round 1533 :=
  round_of_run rfl round1533_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1534 items, with the next item in the line. -/
def start_1534 : Level := feedIn (canon 1534)

checkpoints round1534 := roundSchedule from start_1534

theorem round_1534 : Round 1534 :=
  round_of_run rfl round1534_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1535 items, with the next item in the line. -/
def start_1535 : Level := feedIn (canon 1535)

checkpoints round1535 := roundSchedule from start_1535

theorem round_1535 : Round 1535 :=
  round_of_run rfl round1535_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1536 items, with the next item in the line. -/
def start_1536 : Level := feedIn (canon 1536)

checkpoints round1536 := roundSchedule from start_1536

theorem round_1536 : Round 1536 :=
  round_of_run rfl round1536_run (by circuit_decide) (by circuit_decide)

theorem rounds_1521 (n : ℕ) (h1 : 1521 ≤ n) (h2 : n < 1537) : Round n := by
  interval_cases n
  exacts [
    round_1521, round_1522, round_1523, round_1524, round_1525, round_1526, round_1527, round_1528,
    round_1529, round_1530, round_1531, round_1532, round_1533, round_1534, round_1535, round_1536]

assert_standard_axioms rounds_1521

end Redstone.Exhaustive.ItemSorter
