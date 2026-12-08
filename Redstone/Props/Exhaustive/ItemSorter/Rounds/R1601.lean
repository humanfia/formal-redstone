import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1601 ≤ n < 1617` (`rounds_1601`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1601 items, with the next item in the line. -/
def start_1601 : Level := feedIn (canon 1601)

checkpoints round1601 := roundSchedule from start_1601

theorem round_1601 : Round 1601 :=
  round_of_run rfl round1601_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1602 items, with the next item in the line. -/
def start_1602 : Level := feedIn (canon 1602)

checkpoints round1602 := roundSchedule from start_1602

theorem round_1602 : Round 1602 :=
  round_of_run rfl round1602_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1603 items, with the next item in the line. -/
def start_1603 : Level := feedIn (canon 1603)

checkpoints round1603 := roundSchedule from start_1603

theorem round_1603 : Round 1603 :=
  round_of_run rfl round1603_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1604 items, with the next item in the line. -/
def start_1604 : Level := feedIn (canon 1604)

checkpoints round1604 := roundSchedule from start_1604

theorem round_1604 : Round 1604 :=
  round_of_run rfl round1604_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1605 items, with the next item in the line. -/
def start_1605 : Level := feedIn (canon 1605)

checkpoints round1605 := roundSchedule from start_1605

theorem round_1605 : Round 1605 :=
  round_of_run rfl round1605_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1606 items, with the next item in the line. -/
def start_1606 : Level := feedIn (canon 1606)

checkpoints round1606 := roundSchedule from start_1606

theorem round_1606 : Round 1606 :=
  round_of_run rfl round1606_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1607 items, with the next item in the line. -/
def start_1607 : Level := feedIn (canon 1607)

checkpoints round1607 := roundSchedule from start_1607

theorem round_1607 : Round 1607 :=
  round_of_run rfl round1607_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1608 items, with the next item in the line. -/
def start_1608 : Level := feedIn (canon 1608)

checkpoints round1608 := roundSchedule from start_1608

theorem round_1608 : Round 1608 :=
  round_of_run rfl round1608_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1609 items, with the next item in the line. -/
def start_1609 : Level := feedIn (canon 1609)

checkpoints round1609 := roundSchedule from start_1609

theorem round_1609 : Round 1609 :=
  round_of_run rfl round1609_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1610 items, with the next item in the line. -/
def start_1610 : Level := feedIn (canon 1610)

checkpoints round1610 := roundSchedule from start_1610

theorem round_1610 : Round 1610 :=
  round_of_run rfl round1610_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1611 items, with the next item in the line. -/
def start_1611 : Level := feedIn (canon 1611)

checkpoints round1611 := roundSchedule from start_1611

theorem round_1611 : Round 1611 :=
  round_of_run rfl round1611_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1612 items, with the next item in the line. -/
def start_1612 : Level := feedIn (canon 1612)

checkpoints round1612 := roundSchedule from start_1612

theorem round_1612 : Round 1612 :=
  round_of_run rfl round1612_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1613 items, with the next item in the line. -/
def start_1613 : Level := feedIn (canon 1613)

checkpoints round1613 := roundSchedule from start_1613

theorem round_1613 : Round 1613 :=
  round_of_run rfl round1613_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1614 items, with the next item in the line. -/
def start_1614 : Level := feedIn (canon 1614)

checkpoints round1614 := roundSchedule from start_1614

theorem round_1614 : Round 1614 :=
  round_of_run rfl round1614_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1615 items, with the next item in the line. -/
def start_1615 : Level := feedIn (canon 1615)

checkpoints round1615 := roundSchedule from start_1615

theorem round_1615 : Round 1615 :=
  round_of_run rfl round1615_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1616 items, with the next item in the line. -/
def start_1616 : Level := feedIn (canon 1616)

checkpoints round1616 := roundSchedule from start_1616

theorem round_1616 : Round 1616 :=
  round_of_run rfl round1616_run (by circuit_decide) (by circuit_decide)

theorem rounds_1601 (n : ℕ) (h1 : 1601 ≤ n) (h2 : n < 1617) : Round n := by
  interval_cases n
  exacts [
    round_1601, round_1602, round_1603, round_1604, round_1605, round_1606, round_1607, round_1608,
    round_1609, round_1610, round_1611, round_1612, round_1613, round_1614, round_1615, round_1616]

assert_standard_axioms rounds_1601

end Redstone.Exhaustive.ItemSorter
