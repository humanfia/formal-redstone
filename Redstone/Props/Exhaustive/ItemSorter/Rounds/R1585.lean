import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1585 ≤ n < 1601` (`rounds_1585`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1585 items, with the next item in the line. -/
def start_1585 : Level := feedIn (canon 1585)

checkpoints round1585 := roundSchedule from start_1585

theorem round_1585 : Round 1585 :=
  round_of_run rfl round1585_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1586 items, with the next item in the line. -/
def start_1586 : Level := feedIn (canon 1586)

checkpoints round1586 := roundSchedule from start_1586

theorem round_1586 : Round 1586 :=
  round_of_run rfl round1586_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1587 items, with the next item in the line. -/
def start_1587 : Level := feedIn (canon 1587)

checkpoints round1587 := roundSchedule from start_1587

theorem round_1587 : Round 1587 :=
  round_of_run rfl round1587_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1588 items, with the next item in the line. -/
def start_1588 : Level := feedIn (canon 1588)

checkpoints round1588 := roundSchedule from start_1588

theorem round_1588 : Round 1588 :=
  round_of_run rfl round1588_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1589 items, with the next item in the line. -/
def start_1589 : Level := feedIn (canon 1589)

checkpoints round1589 := roundSchedule from start_1589

theorem round_1589 : Round 1589 :=
  round_of_run rfl round1589_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1590 items, with the next item in the line. -/
def start_1590 : Level := feedIn (canon 1590)

checkpoints round1590 := roundSchedule from start_1590

theorem round_1590 : Round 1590 :=
  round_of_run rfl round1590_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1591 items, with the next item in the line. -/
def start_1591 : Level := feedIn (canon 1591)

checkpoints round1591 := roundSchedule from start_1591

theorem round_1591 : Round 1591 :=
  round_of_run rfl round1591_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1592 items, with the next item in the line. -/
def start_1592 : Level := feedIn (canon 1592)

checkpoints round1592 := roundSchedule from start_1592

theorem round_1592 : Round 1592 :=
  round_of_run rfl round1592_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1593 items, with the next item in the line. -/
def start_1593 : Level := feedIn (canon 1593)

checkpoints round1593 := roundSchedule from start_1593

theorem round_1593 : Round 1593 :=
  round_of_run rfl round1593_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1594 items, with the next item in the line. -/
def start_1594 : Level := feedIn (canon 1594)

checkpoints round1594 := roundSchedule from start_1594

theorem round_1594 : Round 1594 :=
  round_of_run rfl round1594_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1595 items, with the next item in the line. -/
def start_1595 : Level := feedIn (canon 1595)

checkpoints round1595 := roundSchedule from start_1595

theorem round_1595 : Round 1595 :=
  round_of_run rfl round1595_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1596 items, with the next item in the line. -/
def start_1596 : Level := feedIn (canon 1596)

checkpoints round1596 := roundSchedule from start_1596

theorem round_1596 : Round 1596 :=
  round_of_run rfl round1596_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1597 items, with the next item in the line. -/
def start_1597 : Level := feedIn (canon 1597)

checkpoints round1597 := roundSchedule from start_1597

theorem round_1597 : Round 1597 :=
  round_of_run rfl round1597_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1598 items, with the next item in the line. -/
def start_1598 : Level := feedIn (canon 1598)

checkpoints round1598 := roundSchedule from start_1598

theorem round_1598 : Round 1598 :=
  round_of_run rfl round1598_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1599 items, with the next item in the line. -/
def start_1599 : Level := feedIn (canon 1599)

checkpoints round1599 := roundSchedule from start_1599

theorem round_1599 : Round 1599 :=
  round_of_run rfl round1599_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1600 items, with the next item in the line. -/
def start_1600 : Level := feedIn (canon 1600)

checkpoints round1600 := roundSchedule from start_1600

theorem round_1600 : Round 1600 :=
  round_of_run rfl round1600_run (by circuit_decide) (by circuit_decide)

theorem rounds_1585 (n : ℕ) (h1 : 1585 ≤ n) (h2 : n < 1601) : Round n := by
  interval_cases n
  exacts [
    round_1585, round_1586, round_1587, round_1588, round_1589, round_1590, round_1591, round_1592,
    round_1593, round_1594, round_1595, round_1596, round_1597, round_1598, round_1599, round_1600]

assert_standard_axioms rounds_1585

end Redstone.Exhaustive.ItemSorter
