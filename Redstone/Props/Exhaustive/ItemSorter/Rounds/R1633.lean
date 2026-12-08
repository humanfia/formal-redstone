import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1633 ≤ n < 1649` (`rounds_1633`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1633 items, with the next item in the line. -/
def start_1633 : Level := feedIn (canon 1633)

checkpoints round1633 := roundSchedule from start_1633

theorem round_1633 : Round 1633 :=
  round_of_run rfl round1633_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1634 items, with the next item in the line. -/
def start_1634 : Level := feedIn (canon 1634)

checkpoints round1634 := roundSchedule from start_1634

theorem round_1634 : Round 1634 :=
  round_of_run rfl round1634_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1635 items, with the next item in the line. -/
def start_1635 : Level := feedIn (canon 1635)

checkpoints round1635 := roundSchedule from start_1635

theorem round_1635 : Round 1635 :=
  round_of_run rfl round1635_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1636 items, with the next item in the line. -/
def start_1636 : Level := feedIn (canon 1636)

checkpoints round1636 := roundSchedule from start_1636

theorem round_1636 : Round 1636 :=
  round_of_run rfl round1636_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1637 items, with the next item in the line. -/
def start_1637 : Level := feedIn (canon 1637)

checkpoints round1637 := roundSchedule from start_1637

theorem round_1637 : Round 1637 :=
  round_of_run rfl round1637_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1638 items, with the next item in the line. -/
def start_1638 : Level := feedIn (canon 1638)

checkpoints round1638 := roundSchedule from start_1638

theorem round_1638 : Round 1638 :=
  round_of_run rfl round1638_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1639 items, with the next item in the line. -/
def start_1639 : Level := feedIn (canon 1639)

checkpoints round1639 := roundSchedule from start_1639

theorem round_1639 : Round 1639 :=
  round_of_run rfl round1639_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1640 items, with the next item in the line. -/
def start_1640 : Level := feedIn (canon 1640)

checkpoints round1640 := roundSchedule from start_1640

theorem round_1640 : Round 1640 :=
  round_of_run rfl round1640_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1641 items, with the next item in the line. -/
def start_1641 : Level := feedIn (canon 1641)

checkpoints round1641 := roundSchedule from start_1641

theorem round_1641 : Round 1641 :=
  round_of_run rfl round1641_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1642 items, with the next item in the line. -/
def start_1642 : Level := feedIn (canon 1642)

checkpoints round1642 := roundSchedule from start_1642

theorem round_1642 : Round 1642 :=
  round_of_run rfl round1642_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1643 items, with the next item in the line. -/
def start_1643 : Level := feedIn (canon 1643)

checkpoints round1643 := roundSchedule from start_1643

theorem round_1643 : Round 1643 :=
  round_of_run rfl round1643_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1644 items, with the next item in the line. -/
def start_1644 : Level := feedIn (canon 1644)

checkpoints round1644 := roundSchedule from start_1644

theorem round_1644 : Round 1644 :=
  round_of_run rfl round1644_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1645 items, with the next item in the line. -/
def start_1645 : Level := feedIn (canon 1645)

checkpoints round1645 := roundSchedule from start_1645

theorem round_1645 : Round 1645 :=
  round_of_run rfl round1645_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1646 items, with the next item in the line. -/
def start_1646 : Level := feedIn (canon 1646)

checkpoints round1646 := roundSchedule from start_1646

theorem round_1646 : Round 1646 :=
  round_of_run rfl round1646_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1647 items, with the next item in the line. -/
def start_1647 : Level := feedIn (canon 1647)

checkpoints round1647 := roundSchedule from start_1647

theorem round_1647 : Round 1647 :=
  round_of_run rfl round1647_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1648 items, with the next item in the line. -/
def start_1648 : Level := feedIn (canon 1648)

checkpoints round1648 := roundSchedule from start_1648

theorem round_1648 : Round 1648 :=
  round_of_run rfl round1648_run (by circuit_decide) (by circuit_decide)

theorem rounds_1633 (n : ℕ) (h1 : 1633 ≤ n) (h2 : n < 1649) : Round n := by
  interval_cases n
  exacts [
    round_1633, round_1634, round_1635, round_1636, round_1637, round_1638, round_1639, round_1640,
    round_1641, round_1642, round_1643, round_1644, round_1645, round_1646, round_1647, round_1648]

assert_standard_axioms rounds_1633

end Redstone.Exhaustive.ItemSorter
