import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1665 ≤ n < 1681` (`rounds_1665`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1665 items, with the next item in the line. -/
def start_1665 : Level := feedIn (canon 1665)

checkpoints round1665 := roundSchedule from start_1665

theorem round_1665 : Round 1665 :=
  round_of_run rfl round1665_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1666 items, with the next item in the line. -/
def start_1666 : Level := feedIn (canon 1666)

checkpoints round1666 := roundSchedule from start_1666

theorem round_1666 : Round 1666 :=
  round_of_run rfl round1666_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1667 items, with the next item in the line. -/
def start_1667 : Level := feedIn (canon 1667)

checkpoints round1667 := roundSchedule from start_1667

theorem round_1667 : Round 1667 :=
  round_of_run rfl round1667_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1668 items, with the next item in the line. -/
def start_1668 : Level := feedIn (canon 1668)

checkpoints round1668 := roundSchedule from start_1668

theorem round_1668 : Round 1668 :=
  round_of_run rfl round1668_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1669 items, with the next item in the line. -/
def start_1669 : Level := feedIn (canon 1669)

checkpoints round1669 := roundSchedule from start_1669

theorem round_1669 : Round 1669 :=
  round_of_run rfl round1669_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1670 items, with the next item in the line. -/
def start_1670 : Level := feedIn (canon 1670)

checkpoints round1670 := roundSchedule from start_1670

theorem round_1670 : Round 1670 :=
  round_of_run rfl round1670_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1671 items, with the next item in the line. -/
def start_1671 : Level := feedIn (canon 1671)

checkpoints round1671 := roundSchedule from start_1671

theorem round_1671 : Round 1671 :=
  round_of_run rfl round1671_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1672 items, with the next item in the line. -/
def start_1672 : Level := feedIn (canon 1672)

checkpoints round1672 := roundSchedule from start_1672

theorem round_1672 : Round 1672 :=
  round_of_run rfl round1672_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1673 items, with the next item in the line. -/
def start_1673 : Level := feedIn (canon 1673)

checkpoints round1673 := roundSchedule from start_1673

theorem round_1673 : Round 1673 :=
  round_of_run rfl round1673_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1674 items, with the next item in the line. -/
def start_1674 : Level := feedIn (canon 1674)

checkpoints round1674 := roundSchedule from start_1674

theorem round_1674 : Round 1674 :=
  round_of_run rfl round1674_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1675 items, with the next item in the line. -/
def start_1675 : Level := feedIn (canon 1675)

checkpoints round1675 := roundSchedule from start_1675

theorem round_1675 : Round 1675 :=
  round_of_run rfl round1675_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1676 items, with the next item in the line. -/
def start_1676 : Level := feedIn (canon 1676)

checkpoints round1676 := roundSchedule from start_1676

theorem round_1676 : Round 1676 :=
  round_of_run rfl round1676_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1677 items, with the next item in the line. -/
def start_1677 : Level := feedIn (canon 1677)

checkpoints round1677 := roundSchedule from start_1677

theorem round_1677 : Round 1677 :=
  round_of_run rfl round1677_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1678 items, with the next item in the line. -/
def start_1678 : Level := feedIn (canon 1678)

checkpoints round1678 := roundSchedule from start_1678

theorem round_1678 : Round 1678 :=
  round_of_run rfl round1678_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1679 items, with the next item in the line. -/
def start_1679 : Level := feedIn (canon 1679)

checkpoints round1679 := roundSchedule from start_1679

theorem round_1679 : Round 1679 :=
  round_of_run rfl round1679_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1680 items, with the next item in the line. -/
def start_1680 : Level := feedIn (canon 1680)

checkpoints round1680 := roundSchedule from start_1680

theorem round_1680 : Round 1680 :=
  round_of_run rfl round1680_run (by circuit_decide) (by circuit_decide)

theorem rounds_1665 (n : ℕ) (h1 : 1665 ≤ n) (h2 : n < 1681) : Round n := by
  interval_cases n
  exacts [
    round_1665, round_1666, round_1667, round_1668, round_1669, round_1670, round_1671, round_1672,
    round_1673, round_1674, round_1675, round_1676, round_1677, round_1678, round_1679, round_1680]

assert_standard_axioms rounds_1665

end Redstone.Exhaustive.ItemSorter
