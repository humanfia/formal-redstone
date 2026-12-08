import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `721 ≤ n < 737` (`rounds_721`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 721 items, with the next item in the line. -/
def start_721 : Level := feedIn (canon 721)

checkpoints round721 := roundSchedule from start_721

theorem round_721 : Round 721 :=
  round_of_run rfl round721_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 722 items, with the next item in the line. -/
def start_722 : Level := feedIn (canon 722)

checkpoints round722 := roundSchedule from start_722

theorem round_722 : Round 722 :=
  round_of_run rfl round722_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 723 items, with the next item in the line. -/
def start_723 : Level := feedIn (canon 723)

checkpoints round723 := roundSchedule from start_723

theorem round_723 : Round 723 :=
  round_of_run rfl round723_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 724 items, with the next item in the line. -/
def start_724 : Level := feedIn (canon 724)

checkpoints round724 := roundSchedule from start_724

theorem round_724 : Round 724 :=
  round_of_run rfl round724_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 725 items, with the next item in the line. -/
def start_725 : Level := feedIn (canon 725)

checkpoints round725 := roundSchedule from start_725

theorem round_725 : Round 725 :=
  round_of_run rfl round725_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 726 items, with the next item in the line. -/
def start_726 : Level := feedIn (canon 726)

checkpoints round726 := roundSchedule from start_726

theorem round_726 : Round 726 :=
  round_of_run rfl round726_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 727 items, with the next item in the line. -/
def start_727 : Level := feedIn (canon 727)

checkpoints round727 := roundSchedule from start_727

theorem round_727 : Round 727 :=
  round_of_run rfl round727_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 728 items, with the next item in the line. -/
def start_728 : Level := feedIn (canon 728)

checkpoints round728 := roundSchedule from start_728

theorem round_728 : Round 728 :=
  round_of_run rfl round728_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 729 items, with the next item in the line. -/
def start_729 : Level := feedIn (canon 729)

checkpoints round729 := roundSchedule from start_729

theorem round_729 : Round 729 :=
  round_of_run rfl round729_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 730 items, with the next item in the line. -/
def start_730 : Level := feedIn (canon 730)

checkpoints round730 := roundSchedule from start_730

theorem round_730 : Round 730 :=
  round_of_run rfl round730_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 731 items, with the next item in the line. -/
def start_731 : Level := feedIn (canon 731)

checkpoints round731 := roundSchedule from start_731

theorem round_731 : Round 731 :=
  round_of_run rfl round731_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 732 items, with the next item in the line. -/
def start_732 : Level := feedIn (canon 732)

checkpoints round732 := roundSchedule from start_732

theorem round_732 : Round 732 :=
  round_of_run rfl round732_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 733 items, with the next item in the line. -/
def start_733 : Level := feedIn (canon 733)

checkpoints round733 := roundSchedule from start_733

theorem round_733 : Round 733 :=
  round_of_run rfl round733_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 734 items, with the next item in the line. -/
def start_734 : Level := feedIn (canon 734)

checkpoints round734 := roundSchedule from start_734

theorem round_734 : Round 734 :=
  round_of_run rfl round734_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 735 items, with the next item in the line. -/
def start_735 : Level := feedIn (canon 735)

checkpoints round735 := roundSchedule from start_735

theorem round_735 : Round 735 :=
  round_of_run rfl round735_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 736 items, with the next item in the line. -/
def start_736 : Level := feedIn (canon 736)

checkpoints round736 := roundSchedule from start_736

theorem round_736 : Round 736 :=
  round_of_run rfl round736_run (by circuit_decide) (by circuit_decide)

theorem rounds_721 (n : ℕ) (h1 : 721 ≤ n) (h2 : n < 737) : Round n := by
  interval_cases n
  exacts [
    round_721, round_722, round_723, round_724, round_725, round_726, round_727, round_728,
    round_729, round_730, round_731, round_732, round_733, round_734, round_735, round_736]

assert_standard_axioms rounds_721

end Redstone.Exhaustive.ItemSorter
