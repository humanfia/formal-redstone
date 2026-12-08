import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1697 ≤ n < 1713` (`rounds_1697`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1697 items, with the next item in the line. -/
def start_1697 : Level := feedIn (canon 1697)

checkpoints round1697 := roundSchedule from start_1697

theorem round_1697 : Round 1697 :=
  round_of_run rfl round1697_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1698 items, with the next item in the line. -/
def start_1698 : Level := feedIn (canon 1698)

checkpoints round1698 := roundSchedule from start_1698

theorem round_1698 : Round 1698 :=
  round_of_run rfl round1698_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1699 items, with the next item in the line. -/
def start_1699 : Level := feedIn (canon 1699)

checkpoints round1699 := roundSchedule from start_1699

theorem round_1699 : Round 1699 :=
  round_of_run rfl round1699_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1700 items, with the next item in the line. -/
def start_1700 : Level := feedIn (canon 1700)

checkpoints round1700 := roundSchedule from start_1700

theorem round_1700 : Round 1700 :=
  round_of_run rfl round1700_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1701 items, with the next item in the line. -/
def start_1701 : Level := feedIn (canon 1701)

checkpoints round1701 := roundSchedule from start_1701

theorem round_1701 : Round 1701 :=
  round_of_run rfl round1701_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1702 items, with the next item in the line. -/
def start_1702 : Level := feedIn (canon 1702)

checkpoints round1702 := roundSchedule from start_1702

theorem round_1702 : Round 1702 :=
  round_of_run rfl round1702_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1703 items, with the next item in the line. -/
def start_1703 : Level := feedIn (canon 1703)

checkpoints round1703 := roundSchedule from start_1703

theorem round_1703 : Round 1703 :=
  round_of_run rfl round1703_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1704 items, with the next item in the line. -/
def start_1704 : Level := feedIn (canon 1704)

checkpoints round1704 := roundSchedule from start_1704

theorem round_1704 : Round 1704 :=
  round_of_run rfl round1704_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1705 items, with the next item in the line. -/
def start_1705 : Level := feedIn (canon 1705)

checkpoints round1705 := roundSchedule from start_1705

theorem round_1705 : Round 1705 :=
  round_of_run rfl round1705_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1706 items, with the next item in the line. -/
def start_1706 : Level := feedIn (canon 1706)

checkpoints round1706 := roundSchedule from start_1706

theorem round_1706 : Round 1706 :=
  round_of_run rfl round1706_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1707 items, with the next item in the line. -/
def start_1707 : Level := feedIn (canon 1707)

checkpoints round1707 := roundSchedule from start_1707

theorem round_1707 : Round 1707 :=
  round_of_run rfl round1707_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1708 items, with the next item in the line. -/
def start_1708 : Level := feedIn (canon 1708)

checkpoints round1708 := roundSchedule from start_1708

theorem round_1708 : Round 1708 :=
  round_of_run rfl round1708_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1709 items, with the next item in the line. -/
def start_1709 : Level := feedIn (canon 1709)

checkpoints round1709 := roundSchedule from start_1709

theorem round_1709 : Round 1709 :=
  round_of_run rfl round1709_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1710 items, with the next item in the line. -/
def start_1710 : Level := feedIn (canon 1710)

checkpoints round1710 := roundSchedule from start_1710

theorem round_1710 : Round 1710 :=
  round_of_run rfl round1710_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1711 items, with the next item in the line. -/
def start_1711 : Level := feedIn (canon 1711)

checkpoints round1711 := roundSchedule from start_1711

theorem round_1711 : Round 1711 :=
  round_of_run rfl round1711_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1712 items, with the next item in the line. -/
def start_1712 : Level := feedIn (canon 1712)

checkpoints round1712 := roundSchedule from start_1712

theorem round_1712 : Round 1712 :=
  round_of_run rfl round1712_run (by circuit_decide) (by circuit_decide)

theorem rounds_1697 (n : ℕ) (h1 : 1697 ≤ n) (h2 : n < 1713) : Round n := by
  interval_cases n
  exacts [
    round_1697, round_1698, round_1699, round_1700, round_1701, round_1702, round_1703, round_1704,
    round_1705, round_1706, round_1707, round_1708, round_1709, round_1710, round_1711, round_1712]

assert_standard_axioms rounds_1697

end Redstone.Exhaustive.ItemSorter
