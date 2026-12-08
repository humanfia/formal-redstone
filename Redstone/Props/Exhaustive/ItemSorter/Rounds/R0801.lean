import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `801 ≤ n < 817` (`rounds_801`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 801 items, with the next item in the line. -/
def start_801 : Level := feedIn (canon 801)

checkpoints round801 := roundSchedule from start_801

theorem round_801 : Round 801 :=
  round_of_run rfl round801_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 802 items, with the next item in the line. -/
def start_802 : Level := feedIn (canon 802)

checkpoints round802 := roundSchedule from start_802

theorem round_802 : Round 802 :=
  round_of_run rfl round802_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 803 items, with the next item in the line. -/
def start_803 : Level := feedIn (canon 803)

checkpoints round803 := roundSchedule from start_803

theorem round_803 : Round 803 :=
  round_of_run rfl round803_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 804 items, with the next item in the line. -/
def start_804 : Level := feedIn (canon 804)

checkpoints round804 := roundSchedule from start_804

theorem round_804 : Round 804 :=
  round_of_run rfl round804_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 805 items, with the next item in the line. -/
def start_805 : Level := feedIn (canon 805)

checkpoints round805 := roundSchedule from start_805

theorem round_805 : Round 805 :=
  round_of_run rfl round805_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 806 items, with the next item in the line. -/
def start_806 : Level := feedIn (canon 806)

checkpoints round806 := roundSchedule from start_806

theorem round_806 : Round 806 :=
  round_of_run rfl round806_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 807 items, with the next item in the line. -/
def start_807 : Level := feedIn (canon 807)

checkpoints round807 := roundSchedule from start_807

theorem round_807 : Round 807 :=
  round_of_run rfl round807_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 808 items, with the next item in the line. -/
def start_808 : Level := feedIn (canon 808)

checkpoints round808 := roundSchedule from start_808

theorem round_808 : Round 808 :=
  round_of_run rfl round808_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 809 items, with the next item in the line. -/
def start_809 : Level := feedIn (canon 809)

checkpoints round809 := roundSchedule from start_809

theorem round_809 : Round 809 :=
  round_of_run rfl round809_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 810 items, with the next item in the line. -/
def start_810 : Level := feedIn (canon 810)

checkpoints round810 := roundSchedule from start_810

theorem round_810 : Round 810 :=
  round_of_run rfl round810_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 811 items, with the next item in the line. -/
def start_811 : Level := feedIn (canon 811)

checkpoints round811 := roundSchedule from start_811

theorem round_811 : Round 811 :=
  round_of_run rfl round811_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 812 items, with the next item in the line. -/
def start_812 : Level := feedIn (canon 812)

checkpoints round812 := roundSchedule from start_812

theorem round_812 : Round 812 :=
  round_of_run rfl round812_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 813 items, with the next item in the line. -/
def start_813 : Level := feedIn (canon 813)

checkpoints round813 := roundSchedule from start_813

theorem round_813 : Round 813 :=
  round_of_run rfl round813_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 814 items, with the next item in the line. -/
def start_814 : Level := feedIn (canon 814)

checkpoints round814 := roundSchedule from start_814

theorem round_814 : Round 814 :=
  round_of_run rfl round814_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 815 items, with the next item in the line. -/
def start_815 : Level := feedIn (canon 815)

checkpoints round815 := roundSchedule from start_815

theorem round_815 : Round 815 :=
  round_of_run rfl round815_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 816 items, with the next item in the line. -/
def start_816 : Level := feedIn (canon 816)

checkpoints round816 := roundSchedule from start_816

theorem round_816 : Round 816 :=
  round_of_run rfl round816_run (by circuit_decide) (by circuit_decide)

theorem rounds_801 (n : ℕ) (h1 : 801 ≤ n) (h2 : n < 817) : Round n := by
  interval_cases n
  exacts [
    round_801, round_802, round_803, round_804, round_805, round_806, round_807, round_808,
    round_809, round_810, round_811, round_812, round_813, round_814, round_815, round_816]

assert_standard_axioms rounds_801

end Redstone.Exhaustive.ItemSorter
