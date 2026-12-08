import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `673 ≤ n < 689` (`rounds_673`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 673 items, with the next item in the line. -/
def start_673 : Level := feedIn (canon 673)

checkpoints round673 := roundSchedule from start_673

theorem round_673 : Round 673 :=
  round_of_run rfl round673_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 674 items, with the next item in the line. -/
def start_674 : Level := feedIn (canon 674)

checkpoints round674 := roundSchedule from start_674

theorem round_674 : Round 674 :=
  round_of_run rfl round674_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 675 items, with the next item in the line. -/
def start_675 : Level := feedIn (canon 675)

checkpoints round675 := roundSchedule from start_675

theorem round_675 : Round 675 :=
  round_of_run rfl round675_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 676 items, with the next item in the line. -/
def start_676 : Level := feedIn (canon 676)

checkpoints round676 := roundSchedule from start_676

theorem round_676 : Round 676 :=
  round_of_run rfl round676_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 677 items, with the next item in the line. -/
def start_677 : Level := feedIn (canon 677)

checkpoints round677 := roundSchedule from start_677

theorem round_677 : Round 677 :=
  round_of_run rfl round677_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 678 items, with the next item in the line. -/
def start_678 : Level := feedIn (canon 678)

checkpoints round678 := roundSchedule from start_678

theorem round_678 : Round 678 :=
  round_of_run rfl round678_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 679 items, with the next item in the line. -/
def start_679 : Level := feedIn (canon 679)

checkpoints round679 := roundSchedule from start_679

theorem round_679 : Round 679 :=
  round_of_run rfl round679_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 680 items, with the next item in the line. -/
def start_680 : Level := feedIn (canon 680)

checkpoints round680 := roundSchedule from start_680

theorem round_680 : Round 680 :=
  round_of_run rfl round680_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 681 items, with the next item in the line. -/
def start_681 : Level := feedIn (canon 681)

checkpoints round681 := roundSchedule from start_681

theorem round_681 : Round 681 :=
  round_of_run rfl round681_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 682 items, with the next item in the line. -/
def start_682 : Level := feedIn (canon 682)

checkpoints round682 := roundSchedule from start_682

theorem round_682 : Round 682 :=
  round_of_run rfl round682_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 683 items, with the next item in the line. -/
def start_683 : Level := feedIn (canon 683)

checkpoints round683 := roundSchedule from start_683

theorem round_683 : Round 683 :=
  round_of_run rfl round683_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 684 items, with the next item in the line. -/
def start_684 : Level := feedIn (canon 684)

checkpoints round684 := roundSchedule from start_684

theorem round_684 : Round 684 :=
  round_of_run rfl round684_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 685 items, with the next item in the line. -/
def start_685 : Level := feedIn (canon 685)

checkpoints round685 := roundSchedule from start_685

theorem round_685 : Round 685 :=
  round_of_run rfl round685_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 686 items, with the next item in the line. -/
def start_686 : Level := feedIn (canon 686)

checkpoints round686 := roundSchedule from start_686

theorem round_686 : Round 686 :=
  round_of_run rfl round686_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 687 items, with the next item in the line. -/
def start_687 : Level := feedIn (canon 687)

checkpoints round687 := roundSchedule from start_687

theorem round_687 : Round 687 :=
  round_of_run rfl round687_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 688 items, with the next item in the line. -/
def start_688 : Level := feedIn (canon 688)

checkpoints round688 := roundSchedule from start_688

theorem round_688 : Round 688 :=
  round_of_run rfl round688_run (by circuit_decide) (by circuit_decide)

theorem rounds_673 (n : ℕ) (h1 : 673 ≤ n) (h2 : n < 689) : Round n := by
  interval_cases n
  exacts [
    round_673, round_674, round_675, round_676, round_677, round_678, round_679, round_680,
    round_681, round_682, round_683, round_684, round_685, round_686, round_687, round_688]

assert_standard_axioms rounds_673

end Redstone.Exhaustive.ItemSorter
