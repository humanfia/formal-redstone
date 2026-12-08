import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1537 ≤ n < 1553` (`rounds_1537`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1537 items, with the next item in the line. -/
def start_1537 : Level := feedIn (canon 1537)

checkpoints round1537 := roundSchedule from start_1537

theorem round_1537 : Round 1537 :=
  round_of_run rfl round1537_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1538 items, with the next item in the line. -/
def start_1538 : Level := feedIn (canon 1538)

checkpoints round1538 := roundSchedule from start_1538

theorem round_1538 : Round 1538 :=
  round_of_run rfl round1538_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1539 items, with the next item in the line. -/
def start_1539 : Level := feedIn (canon 1539)

checkpoints round1539 := roundSchedule from start_1539

theorem round_1539 : Round 1539 :=
  round_of_run rfl round1539_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1540 items, with the next item in the line. -/
def start_1540 : Level := feedIn (canon 1540)

checkpoints round1540 := roundSchedule from start_1540

theorem round_1540 : Round 1540 :=
  round_of_run rfl round1540_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1541 items, with the next item in the line. -/
def start_1541 : Level := feedIn (canon 1541)

checkpoints round1541 := roundSchedule from start_1541

theorem round_1541 : Round 1541 :=
  round_of_run rfl round1541_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1542 items, with the next item in the line. -/
def start_1542 : Level := feedIn (canon 1542)

checkpoints round1542 := roundSchedule from start_1542

theorem round_1542 : Round 1542 :=
  round_of_run rfl round1542_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1543 items, with the next item in the line. -/
def start_1543 : Level := feedIn (canon 1543)

checkpoints round1543 := roundSchedule from start_1543

theorem round_1543 : Round 1543 :=
  round_of_run rfl round1543_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1544 items, with the next item in the line. -/
def start_1544 : Level := feedIn (canon 1544)

checkpoints round1544 := roundSchedule from start_1544

theorem round_1544 : Round 1544 :=
  round_of_run rfl round1544_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1545 items, with the next item in the line. -/
def start_1545 : Level := feedIn (canon 1545)

checkpoints round1545 := roundSchedule from start_1545

theorem round_1545 : Round 1545 :=
  round_of_run rfl round1545_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1546 items, with the next item in the line. -/
def start_1546 : Level := feedIn (canon 1546)

checkpoints round1546 := roundSchedule from start_1546

theorem round_1546 : Round 1546 :=
  round_of_run rfl round1546_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1547 items, with the next item in the line. -/
def start_1547 : Level := feedIn (canon 1547)

checkpoints round1547 := roundSchedule from start_1547

theorem round_1547 : Round 1547 :=
  round_of_run rfl round1547_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1548 items, with the next item in the line. -/
def start_1548 : Level := feedIn (canon 1548)

checkpoints round1548 := roundSchedule from start_1548

theorem round_1548 : Round 1548 :=
  round_of_run rfl round1548_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1549 items, with the next item in the line. -/
def start_1549 : Level := feedIn (canon 1549)

checkpoints round1549 := roundSchedule from start_1549

theorem round_1549 : Round 1549 :=
  round_of_run rfl round1549_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1550 items, with the next item in the line. -/
def start_1550 : Level := feedIn (canon 1550)

checkpoints round1550 := roundSchedule from start_1550

theorem round_1550 : Round 1550 :=
  round_of_run rfl round1550_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1551 items, with the next item in the line. -/
def start_1551 : Level := feedIn (canon 1551)

checkpoints round1551 := roundSchedule from start_1551

theorem round_1551 : Round 1551 :=
  round_of_run rfl round1551_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1552 items, with the next item in the line. -/
def start_1552 : Level := feedIn (canon 1552)

checkpoints round1552 := roundSchedule from start_1552

theorem round_1552 : Round 1552 :=
  round_of_run rfl round1552_run (by circuit_decide) (by circuit_decide)

theorem rounds_1537 (n : ℕ) (h1 : 1537 ≤ n) (h2 : n < 1553) : Round n := by
  interval_cases n
  exacts [
    round_1537, round_1538, round_1539, round_1540, round_1541, round_1542, round_1543, round_1544,
    round_1545, round_1546, round_1547, round_1548, round_1549, round_1550, round_1551, round_1552]

assert_standard_axioms rounds_1537

end Redstone.Exhaustive.ItemSorter
