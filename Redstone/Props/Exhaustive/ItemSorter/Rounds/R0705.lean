import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `705 ≤ n < 721` (`rounds_705`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 705 items, with the next item in the line. -/
def start_705 : Level := feedIn (canon 705)

checkpoints round705 := roundSchedule from start_705

theorem round_705 : Round 705 :=
  round_of_run rfl round705_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 706 items, with the next item in the line. -/
def start_706 : Level := feedIn (canon 706)

checkpoints round706 := roundSchedule from start_706

theorem round_706 : Round 706 :=
  round_of_run rfl round706_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 707 items, with the next item in the line. -/
def start_707 : Level := feedIn (canon 707)

checkpoints round707 := roundSchedule from start_707

theorem round_707 : Round 707 :=
  round_of_run rfl round707_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 708 items, with the next item in the line. -/
def start_708 : Level := feedIn (canon 708)

checkpoints round708 := roundSchedule from start_708

theorem round_708 : Round 708 :=
  round_of_run rfl round708_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 709 items, with the next item in the line. -/
def start_709 : Level := feedIn (canon 709)

checkpoints round709 := roundSchedule from start_709

theorem round_709 : Round 709 :=
  round_of_run rfl round709_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 710 items, with the next item in the line. -/
def start_710 : Level := feedIn (canon 710)

checkpoints round710 := roundSchedule from start_710

theorem round_710 : Round 710 :=
  round_of_run rfl round710_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 711 items, with the next item in the line. -/
def start_711 : Level := feedIn (canon 711)

checkpoints round711 := roundSchedule from start_711

theorem round_711 : Round 711 :=
  round_of_run rfl round711_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 712 items, with the next item in the line. -/
def start_712 : Level := feedIn (canon 712)

checkpoints round712 := roundSchedule from start_712

theorem round_712 : Round 712 :=
  round_of_run rfl round712_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 713 items, with the next item in the line. -/
def start_713 : Level := feedIn (canon 713)

checkpoints round713 := roundSchedule from start_713

theorem round_713 : Round 713 :=
  round_of_run rfl round713_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 714 items, with the next item in the line. -/
def start_714 : Level := feedIn (canon 714)

checkpoints round714 := roundSchedule from start_714

theorem round_714 : Round 714 :=
  round_of_run rfl round714_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 715 items, with the next item in the line. -/
def start_715 : Level := feedIn (canon 715)

checkpoints round715 := roundSchedule from start_715

theorem round_715 : Round 715 :=
  round_of_run rfl round715_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 716 items, with the next item in the line. -/
def start_716 : Level := feedIn (canon 716)

checkpoints round716 := roundSchedule from start_716

theorem round_716 : Round 716 :=
  round_of_run rfl round716_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 717 items, with the next item in the line. -/
def start_717 : Level := feedIn (canon 717)

checkpoints round717 := roundSchedule from start_717

theorem round_717 : Round 717 :=
  round_of_run rfl round717_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 718 items, with the next item in the line. -/
def start_718 : Level := feedIn (canon 718)

checkpoints round718 := roundSchedule from start_718

theorem round_718 : Round 718 :=
  round_of_run rfl round718_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 719 items, with the next item in the line. -/
def start_719 : Level := feedIn (canon 719)

checkpoints round719 := roundSchedule from start_719

theorem round_719 : Round 719 :=
  round_of_run rfl round719_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 720 items, with the next item in the line. -/
def start_720 : Level := feedIn (canon 720)

checkpoints round720 := roundSchedule from start_720

theorem round_720 : Round 720 :=
  round_of_run rfl round720_run (by circuit_decide) (by circuit_decide)

theorem rounds_705 (n : ℕ) (h1 : 705 ≤ n) (h2 : n < 721) : Round n := by
  interval_cases n
  exacts [
    round_705, round_706, round_707, round_708, round_709, round_710, round_711, round_712,
    round_713, round_714, round_715, round_716, round_717, round_718, round_719, round_720]

assert_standard_axioms rounds_705

end Redstone.Exhaustive.ItemSorter
