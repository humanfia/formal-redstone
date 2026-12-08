import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1713 ≤ n < 1729` (`rounds_1713`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1713 items, with the next item in the line. -/
def start_1713 : Level := feedIn (canon 1713)

checkpoints round1713 := roundSchedule from start_1713

theorem round_1713 : Round 1713 :=
  round_of_run rfl round1713_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1714 items, with the next item in the line. -/
def start_1714 : Level := feedIn (canon 1714)

checkpoints round1714 := roundSchedule from start_1714

theorem round_1714 : Round 1714 :=
  round_of_run rfl round1714_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1715 items, with the next item in the line. -/
def start_1715 : Level := feedIn (canon 1715)

checkpoints round1715 := roundSchedule from start_1715

theorem round_1715 : Round 1715 :=
  round_of_run rfl round1715_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1716 items, with the next item in the line. -/
def start_1716 : Level := feedIn (canon 1716)

checkpoints round1716 := roundSchedule from start_1716

theorem round_1716 : Round 1716 :=
  round_of_run rfl round1716_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1717 items, with the next item in the line. -/
def start_1717 : Level := feedIn (canon 1717)

checkpoints round1717 := roundSchedule from start_1717

theorem round_1717 : Round 1717 :=
  round_of_run rfl round1717_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1718 items, with the next item in the line. -/
def start_1718 : Level := feedIn (canon 1718)

checkpoints round1718 := roundSchedule from start_1718

theorem round_1718 : Round 1718 :=
  round_of_run rfl round1718_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1719 items, with the next item in the line. -/
def start_1719 : Level := feedIn (canon 1719)

checkpoints round1719 := roundSchedule from start_1719

theorem round_1719 : Round 1719 :=
  round_of_run rfl round1719_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1720 items, with the next item in the line. -/
def start_1720 : Level := feedIn (canon 1720)

checkpoints round1720 := roundSchedule from start_1720

theorem round_1720 : Round 1720 :=
  round_of_run rfl round1720_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1721 items, with the next item in the line. -/
def start_1721 : Level := feedIn (canon 1721)

checkpoints round1721 := roundSchedule from start_1721

theorem round_1721 : Round 1721 :=
  round_of_run rfl round1721_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1722 items, with the next item in the line. -/
def start_1722 : Level := feedIn (canon 1722)

checkpoints round1722 := roundSchedule from start_1722

theorem round_1722 : Round 1722 :=
  round_of_run rfl round1722_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1723 items, with the next item in the line. -/
def start_1723 : Level := feedIn (canon 1723)

checkpoints round1723 := roundSchedule from start_1723

theorem round_1723 : Round 1723 :=
  round_of_run rfl round1723_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1724 items, with the next item in the line. -/
def start_1724 : Level := feedIn (canon 1724)

checkpoints round1724 := roundSchedule from start_1724

theorem round_1724 : Round 1724 :=
  round_of_run rfl round1724_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1725 items, with the next item in the line. -/
def start_1725 : Level := feedIn (canon 1725)

checkpoints round1725 := roundSchedule from start_1725

theorem round_1725 : Round 1725 :=
  round_of_run rfl round1725_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1726 items, with the next item in the line. -/
def start_1726 : Level := feedIn (canon 1726)

checkpoints round1726 := roundSchedule from start_1726

theorem round_1726 : Round 1726 :=
  round_of_run rfl round1726_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1727 items, with the next item in the line. -/
def start_1727 : Level := feedIn (canon 1727)

checkpoints round1727 := roundSchedule from start_1727

theorem round_1727 : Round 1727 :=
  round_of_run rfl round1727_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1728 items, with the next item in the line. -/
def start_1728 : Level := feedIn (canon 1728)

checkpoints round1728 := roundSchedule from start_1728

theorem round_1728 : Round 1728 :=
  round_of_run rfl round1728_run (by circuit_decide) (by circuit_decide)

theorem rounds_1713 (n : ℕ) (h1 : 1713 ≤ n) (h2 : n < 1729) : Round n := by
  interval_cases n
  exacts [
    round_1713, round_1714, round_1715, round_1716, round_1717, round_1718, round_1719, round_1720,
    round_1721, round_1722, round_1723, round_1724, round_1725, round_1726, round_1727, round_1728]

assert_standard_axioms rounds_1713

end Redstone.Exhaustive.ItemSorter
