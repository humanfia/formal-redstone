import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1681 ≤ n < 1697` (`rounds_1681`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1681 items, with the next item in the line. -/
def start_1681 : Level := feedIn (canon 1681)

checkpoints round1681 := roundSchedule from start_1681

theorem round_1681 : Round 1681 :=
  round_of_run rfl round1681_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1682 items, with the next item in the line. -/
def start_1682 : Level := feedIn (canon 1682)

checkpoints round1682 := roundSchedule from start_1682

theorem round_1682 : Round 1682 :=
  round_of_run rfl round1682_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1683 items, with the next item in the line. -/
def start_1683 : Level := feedIn (canon 1683)

checkpoints round1683 := roundSchedule from start_1683

theorem round_1683 : Round 1683 :=
  round_of_run rfl round1683_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1684 items, with the next item in the line. -/
def start_1684 : Level := feedIn (canon 1684)

checkpoints round1684 := roundSchedule from start_1684

theorem round_1684 : Round 1684 :=
  round_of_run rfl round1684_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1685 items, with the next item in the line. -/
def start_1685 : Level := feedIn (canon 1685)

checkpoints round1685 := roundSchedule from start_1685

theorem round_1685 : Round 1685 :=
  round_of_run rfl round1685_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1686 items, with the next item in the line. -/
def start_1686 : Level := feedIn (canon 1686)

checkpoints round1686 := roundSchedule from start_1686

theorem round_1686 : Round 1686 :=
  round_of_run rfl round1686_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1687 items, with the next item in the line. -/
def start_1687 : Level := feedIn (canon 1687)

checkpoints round1687 := roundSchedule from start_1687

theorem round_1687 : Round 1687 :=
  round_of_run rfl round1687_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1688 items, with the next item in the line. -/
def start_1688 : Level := feedIn (canon 1688)

checkpoints round1688 := roundSchedule from start_1688

theorem round_1688 : Round 1688 :=
  round_of_run rfl round1688_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1689 items, with the next item in the line. -/
def start_1689 : Level := feedIn (canon 1689)

checkpoints round1689 := roundSchedule from start_1689

theorem round_1689 : Round 1689 :=
  round_of_run rfl round1689_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1690 items, with the next item in the line. -/
def start_1690 : Level := feedIn (canon 1690)

checkpoints round1690 := roundSchedule from start_1690

theorem round_1690 : Round 1690 :=
  round_of_run rfl round1690_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1691 items, with the next item in the line. -/
def start_1691 : Level := feedIn (canon 1691)

checkpoints round1691 := roundSchedule from start_1691

theorem round_1691 : Round 1691 :=
  round_of_run rfl round1691_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1692 items, with the next item in the line. -/
def start_1692 : Level := feedIn (canon 1692)

checkpoints round1692 := roundSchedule from start_1692

theorem round_1692 : Round 1692 :=
  round_of_run rfl round1692_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1693 items, with the next item in the line. -/
def start_1693 : Level := feedIn (canon 1693)

checkpoints round1693 := roundSchedule from start_1693

theorem round_1693 : Round 1693 :=
  round_of_run rfl round1693_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1694 items, with the next item in the line. -/
def start_1694 : Level := feedIn (canon 1694)

checkpoints round1694 := roundSchedule from start_1694

theorem round_1694 : Round 1694 :=
  round_of_run rfl round1694_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1695 items, with the next item in the line. -/
def start_1695 : Level := feedIn (canon 1695)

checkpoints round1695 := roundSchedule from start_1695

theorem round_1695 : Round 1695 :=
  round_of_run rfl round1695_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1696 items, with the next item in the line. -/
def start_1696 : Level := feedIn (canon 1696)

checkpoints round1696 := roundSchedule from start_1696

theorem round_1696 : Round 1696 :=
  round_of_run rfl round1696_run (by circuit_decide) (by circuit_decide)

theorem rounds_1681 (n : ℕ) (h1 : 1681 ≤ n) (h2 : n < 1697) : Round n := by
  interval_cases n
  exacts [
    round_1681, round_1682, round_1683, round_1684, round_1685, round_1686, round_1687, round_1688,
    round_1689, round_1690, round_1691, round_1692, round_1693, round_1694, round_1695, round_1696]

assert_standard_axioms rounds_1681

end Redstone.Exhaustive.ItemSorter
