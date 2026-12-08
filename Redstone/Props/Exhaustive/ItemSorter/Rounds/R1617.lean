import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1617 ≤ n < 1633` (`rounds_1617`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1617 items, with the next item in the line. -/
def start_1617 : Level := feedIn (canon 1617)

checkpoints round1617 := roundSchedule from start_1617

theorem round_1617 : Round 1617 :=
  round_of_run rfl round1617_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1618 items, with the next item in the line. -/
def start_1618 : Level := feedIn (canon 1618)

checkpoints round1618 := roundSchedule from start_1618

theorem round_1618 : Round 1618 :=
  round_of_run rfl round1618_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1619 items, with the next item in the line. -/
def start_1619 : Level := feedIn (canon 1619)

checkpoints round1619 := roundSchedule from start_1619

theorem round_1619 : Round 1619 :=
  round_of_run rfl round1619_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1620 items, with the next item in the line. -/
def start_1620 : Level := feedIn (canon 1620)

checkpoints round1620 := roundSchedule from start_1620

theorem round_1620 : Round 1620 :=
  round_of_run rfl round1620_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1621 items, with the next item in the line. -/
def start_1621 : Level := feedIn (canon 1621)

checkpoints round1621 := roundSchedule from start_1621

theorem round_1621 : Round 1621 :=
  round_of_run rfl round1621_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1622 items, with the next item in the line. -/
def start_1622 : Level := feedIn (canon 1622)

checkpoints round1622 := roundSchedule from start_1622

theorem round_1622 : Round 1622 :=
  round_of_run rfl round1622_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1623 items, with the next item in the line. -/
def start_1623 : Level := feedIn (canon 1623)

checkpoints round1623 := roundSchedule from start_1623

theorem round_1623 : Round 1623 :=
  round_of_run rfl round1623_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1624 items, with the next item in the line. -/
def start_1624 : Level := feedIn (canon 1624)

checkpoints round1624 := roundSchedule from start_1624

theorem round_1624 : Round 1624 :=
  round_of_run rfl round1624_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1625 items, with the next item in the line. -/
def start_1625 : Level := feedIn (canon 1625)

checkpoints round1625 := roundSchedule from start_1625

theorem round_1625 : Round 1625 :=
  round_of_run rfl round1625_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1626 items, with the next item in the line. -/
def start_1626 : Level := feedIn (canon 1626)

checkpoints round1626 := roundSchedule from start_1626

theorem round_1626 : Round 1626 :=
  round_of_run rfl round1626_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1627 items, with the next item in the line. -/
def start_1627 : Level := feedIn (canon 1627)

checkpoints round1627 := roundSchedule from start_1627

theorem round_1627 : Round 1627 :=
  round_of_run rfl round1627_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1628 items, with the next item in the line. -/
def start_1628 : Level := feedIn (canon 1628)

checkpoints round1628 := roundSchedule from start_1628

theorem round_1628 : Round 1628 :=
  round_of_run rfl round1628_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1629 items, with the next item in the line. -/
def start_1629 : Level := feedIn (canon 1629)

checkpoints round1629 := roundSchedule from start_1629

theorem round_1629 : Round 1629 :=
  round_of_run rfl round1629_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1630 items, with the next item in the line. -/
def start_1630 : Level := feedIn (canon 1630)

checkpoints round1630 := roundSchedule from start_1630

theorem round_1630 : Round 1630 :=
  round_of_run rfl round1630_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1631 items, with the next item in the line. -/
def start_1631 : Level := feedIn (canon 1631)

checkpoints round1631 := roundSchedule from start_1631

theorem round_1631 : Round 1631 :=
  round_of_run rfl round1631_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1632 items, with the next item in the line. -/
def start_1632 : Level := feedIn (canon 1632)

checkpoints round1632 := roundSchedule from start_1632

theorem round_1632 : Round 1632 :=
  round_of_run rfl round1632_run (by circuit_decide) (by circuit_decide)

theorem rounds_1617 (n : ℕ) (h1 : 1617 ≤ n) (h2 : n < 1633) : Round n := by
  interval_cases n
  exacts [
    round_1617, round_1618, round_1619, round_1620, round_1621, round_1622, round_1623, round_1624,
    round_1625, round_1626, round_1627, round_1628, round_1629, round_1630, round_1631, round_1632]

assert_standard_axioms rounds_1617

end Redstone.Exhaustive.ItemSorter
