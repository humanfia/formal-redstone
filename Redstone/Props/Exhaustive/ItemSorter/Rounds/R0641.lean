import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `641 ≤ n < 657` (`rounds_641`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 641 items, with the next item in the line. -/
def start_641 : Level := feedIn (canon 641)

checkpoints round641 := roundSchedule from start_641

theorem round_641 : Round 641 :=
  round_of_run rfl round641_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 642 items, with the next item in the line. -/
def start_642 : Level := feedIn (canon 642)

checkpoints round642 := roundSchedule from start_642

theorem round_642 : Round 642 :=
  round_of_run rfl round642_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 643 items, with the next item in the line. -/
def start_643 : Level := feedIn (canon 643)

checkpoints round643 := roundSchedule from start_643

theorem round_643 : Round 643 :=
  round_of_run rfl round643_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 644 items, with the next item in the line. -/
def start_644 : Level := feedIn (canon 644)

checkpoints round644 := roundSchedule from start_644

theorem round_644 : Round 644 :=
  round_of_run rfl round644_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 645 items, with the next item in the line. -/
def start_645 : Level := feedIn (canon 645)

checkpoints round645 := roundSchedule from start_645

theorem round_645 : Round 645 :=
  round_of_run rfl round645_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 646 items, with the next item in the line. -/
def start_646 : Level := feedIn (canon 646)

checkpoints round646 := roundSchedule from start_646

theorem round_646 : Round 646 :=
  round_of_run rfl round646_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 647 items, with the next item in the line. -/
def start_647 : Level := feedIn (canon 647)

checkpoints round647 := roundSchedule from start_647

theorem round_647 : Round 647 :=
  round_of_run rfl round647_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 648 items, with the next item in the line. -/
def start_648 : Level := feedIn (canon 648)

checkpoints round648 := roundSchedule from start_648

theorem round_648 : Round 648 :=
  round_of_run rfl round648_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 649 items, with the next item in the line. -/
def start_649 : Level := feedIn (canon 649)

checkpoints round649 := roundSchedule from start_649

theorem round_649 : Round 649 :=
  round_of_run rfl round649_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 650 items, with the next item in the line. -/
def start_650 : Level := feedIn (canon 650)

checkpoints round650 := roundSchedule from start_650

theorem round_650 : Round 650 :=
  round_of_run rfl round650_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 651 items, with the next item in the line. -/
def start_651 : Level := feedIn (canon 651)

checkpoints round651 := roundSchedule from start_651

theorem round_651 : Round 651 :=
  round_of_run rfl round651_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 652 items, with the next item in the line. -/
def start_652 : Level := feedIn (canon 652)

checkpoints round652 := roundSchedule from start_652

theorem round_652 : Round 652 :=
  round_of_run rfl round652_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 653 items, with the next item in the line. -/
def start_653 : Level := feedIn (canon 653)

checkpoints round653 := roundSchedule from start_653

theorem round_653 : Round 653 :=
  round_of_run rfl round653_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 654 items, with the next item in the line. -/
def start_654 : Level := feedIn (canon 654)

checkpoints round654 := roundSchedule from start_654

theorem round_654 : Round 654 :=
  round_of_run rfl round654_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 655 items, with the next item in the line. -/
def start_655 : Level := feedIn (canon 655)

checkpoints round655 := roundSchedule from start_655

theorem round_655 : Round 655 :=
  round_of_run rfl round655_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 656 items, with the next item in the line. -/
def start_656 : Level := feedIn (canon 656)

checkpoints round656 := roundSchedule from start_656

theorem round_656 : Round 656 :=
  round_of_run rfl round656_run (by circuit_decide) (by circuit_decide)

theorem rounds_641 (n : ℕ) (h1 : 641 ≤ n) (h2 : n < 657) : Round n := by
  interval_cases n
  exacts [
    round_641, round_642, round_643, round_644, round_645, round_646, round_647, round_648,
    round_649, round_650, round_651, round_652, round_653, round_654, round_655, round_656]

assert_standard_axioms rounds_641

end Redstone.Exhaustive.ItemSorter
