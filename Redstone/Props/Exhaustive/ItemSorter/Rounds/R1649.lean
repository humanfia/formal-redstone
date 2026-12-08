import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1649 ≤ n < 1665` (`rounds_1649`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1649 items, with the next item in the line. -/
def start_1649 : Level := feedIn (canon 1649)

checkpoints round1649 := roundSchedule from start_1649

theorem round_1649 : Round 1649 :=
  round_of_run rfl round1649_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1650 items, with the next item in the line. -/
def start_1650 : Level := feedIn (canon 1650)

checkpoints round1650 := roundSchedule from start_1650

theorem round_1650 : Round 1650 :=
  round_of_run rfl round1650_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1651 items, with the next item in the line. -/
def start_1651 : Level := feedIn (canon 1651)

checkpoints round1651 := roundSchedule from start_1651

theorem round_1651 : Round 1651 :=
  round_of_run rfl round1651_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1652 items, with the next item in the line. -/
def start_1652 : Level := feedIn (canon 1652)

checkpoints round1652 := roundSchedule from start_1652

theorem round_1652 : Round 1652 :=
  round_of_run rfl round1652_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1653 items, with the next item in the line. -/
def start_1653 : Level := feedIn (canon 1653)

checkpoints round1653 := roundSchedule from start_1653

theorem round_1653 : Round 1653 :=
  round_of_run rfl round1653_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1654 items, with the next item in the line. -/
def start_1654 : Level := feedIn (canon 1654)

checkpoints round1654 := roundSchedule from start_1654

theorem round_1654 : Round 1654 :=
  round_of_run rfl round1654_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1655 items, with the next item in the line. -/
def start_1655 : Level := feedIn (canon 1655)

checkpoints round1655 := roundSchedule from start_1655

theorem round_1655 : Round 1655 :=
  round_of_run rfl round1655_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1656 items, with the next item in the line. -/
def start_1656 : Level := feedIn (canon 1656)

checkpoints round1656 := roundSchedule from start_1656

theorem round_1656 : Round 1656 :=
  round_of_run rfl round1656_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1657 items, with the next item in the line. -/
def start_1657 : Level := feedIn (canon 1657)

checkpoints round1657 := roundSchedule from start_1657

theorem round_1657 : Round 1657 :=
  round_of_run rfl round1657_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1658 items, with the next item in the line. -/
def start_1658 : Level := feedIn (canon 1658)

checkpoints round1658 := roundSchedule from start_1658

theorem round_1658 : Round 1658 :=
  round_of_run rfl round1658_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1659 items, with the next item in the line. -/
def start_1659 : Level := feedIn (canon 1659)

checkpoints round1659 := roundSchedule from start_1659

theorem round_1659 : Round 1659 :=
  round_of_run rfl round1659_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1660 items, with the next item in the line. -/
def start_1660 : Level := feedIn (canon 1660)

checkpoints round1660 := roundSchedule from start_1660

theorem round_1660 : Round 1660 :=
  round_of_run rfl round1660_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1661 items, with the next item in the line. -/
def start_1661 : Level := feedIn (canon 1661)

checkpoints round1661 := roundSchedule from start_1661

theorem round_1661 : Round 1661 :=
  round_of_run rfl round1661_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1662 items, with the next item in the line. -/
def start_1662 : Level := feedIn (canon 1662)

checkpoints round1662 := roundSchedule from start_1662

theorem round_1662 : Round 1662 :=
  round_of_run rfl round1662_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1663 items, with the next item in the line. -/
def start_1663 : Level := feedIn (canon 1663)

checkpoints round1663 := roundSchedule from start_1663

theorem round_1663 : Round 1663 :=
  round_of_run rfl round1663_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1664 items, with the next item in the line. -/
def start_1664 : Level := feedIn (canon 1664)

checkpoints round1664 := roundSchedule from start_1664

theorem round_1664 : Round 1664 :=
  round_of_run rfl round1664_run (by circuit_decide) (by circuit_decide)

theorem rounds_1649 (n : ℕ) (h1 : 1649 ≤ n) (h2 : n < 1665) : Round n := by
  interval_cases n
  exacts [
    round_1649, round_1650, round_1651, round_1652, round_1653, round_1654, round_1655, round_1656,
    round_1657, round_1658, round_1659, round_1660, round_1661, round_1662, round_1663, round_1664]

assert_standard_axioms rounds_1649

end Redstone.Exhaustive.ItemSorter
