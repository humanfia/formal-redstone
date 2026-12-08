import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1569 ≤ n < 1585` (`rounds_1569`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1569 items, with the next item in the line. -/
def start_1569 : Level := feedIn (canon 1569)

checkpoints round1569 := roundSchedule from start_1569

theorem round_1569 : Round 1569 :=
  round_of_run rfl round1569_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1570 items, with the next item in the line. -/
def start_1570 : Level := feedIn (canon 1570)

checkpoints round1570 := roundSchedule from start_1570

theorem round_1570 : Round 1570 :=
  round_of_run rfl round1570_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1571 items, with the next item in the line. -/
def start_1571 : Level := feedIn (canon 1571)

checkpoints round1571 := roundSchedule from start_1571

theorem round_1571 : Round 1571 :=
  round_of_run rfl round1571_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1572 items, with the next item in the line. -/
def start_1572 : Level := feedIn (canon 1572)

checkpoints round1572 := roundSchedule from start_1572

theorem round_1572 : Round 1572 :=
  round_of_run rfl round1572_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1573 items, with the next item in the line. -/
def start_1573 : Level := feedIn (canon 1573)

checkpoints round1573 := roundSchedule from start_1573

theorem round_1573 : Round 1573 :=
  round_of_run rfl round1573_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1574 items, with the next item in the line. -/
def start_1574 : Level := feedIn (canon 1574)

checkpoints round1574 := roundSchedule from start_1574

theorem round_1574 : Round 1574 :=
  round_of_run rfl round1574_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1575 items, with the next item in the line. -/
def start_1575 : Level := feedIn (canon 1575)

checkpoints round1575 := roundSchedule from start_1575

theorem round_1575 : Round 1575 :=
  round_of_run rfl round1575_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1576 items, with the next item in the line. -/
def start_1576 : Level := feedIn (canon 1576)

checkpoints round1576 := roundSchedule from start_1576

theorem round_1576 : Round 1576 :=
  round_of_run rfl round1576_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1577 items, with the next item in the line. -/
def start_1577 : Level := feedIn (canon 1577)

checkpoints round1577 := roundSchedule from start_1577

theorem round_1577 : Round 1577 :=
  round_of_run rfl round1577_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1578 items, with the next item in the line. -/
def start_1578 : Level := feedIn (canon 1578)

checkpoints round1578 := roundSchedule from start_1578

theorem round_1578 : Round 1578 :=
  round_of_run rfl round1578_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1579 items, with the next item in the line. -/
def start_1579 : Level := feedIn (canon 1579)

checkpoints round1579 := roundSchedule from start_1579

theorem round_1579 : Round 1579 :=
  round_of_run rfl round1579_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1580 items, with the next item in the line. -/
def start_1580 : Level := feedIn (canon 1580)

checkpoints round1580 := roundSchedule from start_1580

theorem round_1580 : Round 1580 :=
  round_of_run rfl round1580_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1581 items, with the next item in the line. -/
def start_1581 : Level := feedIn (canon 1581)

checkpoints round1581 := roundSchedule from start_1581

theorem round_1581 : Round 1581 :=
  round_of_run rfl round1581_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1582 items, with the next item in the line. -/
def start_1582 : Level := feedIn (canon 1582)

checkpoints round1582 := roundSchedule from start_1582

theorem round_1582 : Round 1582 :=
  round_of_run rfl round1582_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1583 items, with the next item in the line. -/
def start_1583 : Level := feedIn (canon 1583)

checkpoints round1583 := roundSchedule from start_1583

theorem round_1583 : Round 1583 :=
  round_of_run rfl round1583_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1584 items, with the next item in the line. -/
def start_1584 : Level := feedIn (canon 1584)

checkpoints round1584 := roundSchedule from start_1584

theorem round_1584 : Round 1584 :=
  round_of_run rfl round1584_run (by circuit_decide) (by circuit_decide)

theorem rounds_1569 (n : ℕ) (h1 : 1569 ≤ n) (h2 : n < 1585) : Round n := by
  interval_cases n
  exacts [
    round_1569, round_1570, round_1571, round_1572, round_1573, round_1574, round_1575, round_1576,
    round_1577, round_1578, round_1579, round_1580, round_1581, round_1582, round_1583, round_1584]

assert_standard_axioms rounds_1569

end Redstone.Exhaustive.ItemSorter
