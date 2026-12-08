import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `657 ≤ n < 673` (`rounds_657`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 657 items, with the next item in the line. -/
def start_657 : Level := feedIn (canon 657)

checkpoints round657 := roundSchedule from start_657

theorem round_657 : Round 657 :=
  round_of_run rfl round657_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 658 items, with the next item in the line. -/
def start_658 : Level := feedIn (canon 658)

checkpoints round658 := roundSchedule from start_658

theorem round_658 : Round 658 :=
  round_of_run rfl round658_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 659 items, with the next item in the line. -/
def start_659 : Level := feedIn (canon 659)

checkpoints round659 := roundSchedule from start_659

theorem round_659 : Round 659 :=
  round_of_run rfl round659_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 660 items, with the next item in the line. -/
def start_660 : Level := feedIn (canon 660)

checkpoints round660 := roundSchedule from start_660

theorem round_660 : Round 660 :=
  round_of_run rfl round660_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 661 items, with the next item in the line. -/
def start_661 : Level := feedIn (canon 661)

checkpoints round661 := roundSchedule from start_661

theorem round_661 : Round 661 :=
  round_of_run rfl round661_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 662 items, with the next item in the line. -/
def start_662 : Level := feedIn (canon 662)

checkpoints round662 := roundSchedule from start_662

theorem round_662 : Round 662 :=
  round_of_run rfl round662_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 663 items, with the next item in the line. -/
def start_663 : Level := feedIn (canon 663)

checkpoints round663 := roundSchedule from start_663

theorem round_663 : Round 663 :=
  round_of_run rfl round663_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 664 items, with the next item in the line. -/
def start_664 : Level := feedIn (canon 664)

checkpoints round664 := roundSchedule from start_664

theorem round_664 : Round 664 :=
  round_of_run rfl round664_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 665 items, with the next item in the line. -/
def start_665 : Level := feedIn (canon 665)

checkpoints round665 := roundSchedule from start_665

theorem round_665 : Round 665 :=
  round_of_run rfl round665_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 666 items, with the next item in the line. -/
def start_666 : Level := feedIn (canon 666)

checkpoints round666 := roundSchedule from start_666

theorem round_666 : Round 666 :=
  round_of_run rfl round666_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 667 items, with the next item in the line. -/
def start_667 : Level := feedIn (canon 667)

checkpoints round667 := roundSchedule from start_667

theorem round_667 : Round 667 :=
  round_of_run rfl round667_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 668 items, with the next item in the line. -/
def start_668 : Level := feedIn (canon 668)

checkpoints round668 := roundSchedule from start_668

theorem round_668 : Round 668 :=
  round_of_run rfl round668_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 669 items, with the next item in the line. -/
def start_669 : Level := feedIn (canon 669)

checkpoints round669 := roundSchedule from start_669

theorem round_669 : Round 669 :=
  round_of_run rfl round669_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 670 items, with the next item in the line. -/
def start_670 : Level := feedIn (canon 670)

checkpoints round670 := roundSchedule from start_670

theorem round_670 : Round 670 :=
  round_of_run rfl round670_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 671 items, with the next item in the line. -/
def start_671 : Level := feedIn (canon 671)

checkpoints round671 := roundSchedule from start_671

theorem round_671 : Round 671 :=
  round_of_run rfl round671_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 672 items, with the next item in the line. -/
def start_672 : Level := feedIn (canon 672)

checkpoints round672 := roundSchedule from start_672

theorem round_672 : Round 672 :=
  round_of_run rfl round672_run (by circuit_decide) (by circuit_decide)

theorem rounds_657 (n : ℕ) (h1 : 657 ≤ n) (h2 : n < 673) : Round n := by
  interval_cases n
  exacts [
    round_657, round_658, round_659, round_660, round_661, round_662, round_663, round_664,
    round_665, round_666, round_667, round_668, round_669, round_670, round_671, round_672]

assert_standard_axioms rounds_657

end Redstone.Exhaustive.ItemSorter
