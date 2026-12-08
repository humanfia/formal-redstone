import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `625 ≤ n < 641` (`rounds_625`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 625 items, with the next item in the line. -/
def start_625 : Level := feedIn (canon 625)

checkpoints round625 := roundSchedule from start_625

theorem round_625 : Round 625 :=
  round_of_run rfl round625_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 626 items, with the next item in the line. -/
def start_626 : Level := feedIn (canon 626)

checkpoints round626 := roundSchedule from start_626

theorem round_626 : Round 626 :=
  round_of_run rfl round626_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 627 items, with the next item in the line. -/
def start_627 : Level := feedIn (canon 627)

checkpoints round627 := roundSchedule from start_627

theorem round_627 : Round 627 :=
  round_of_run rfl round627_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 628 items, with the next item in the line. -/
def start_628 : Level := feedIn (canon 628)

checkpoints round628 := roundSchedule from start_628

theorem round_628 : Round 628 :=
  round_of_run rfl round628_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 629 items, with the next item in the line. -/
def start_629 : Level := feedIn (canon 629)

checkpoints round629 := roundSchedule from start_629

theorem round_629 : Round 629 :=
  round_of_run rfl round629_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 630 items, with the next item in the line. -/
def start_630 : Level := feedIn (canon 630)

checkpoints round630 := roundSchedule from start_630

theorem round_630 : Round 630 :=
  round_of_run rfl round630_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 631 items, with the next item in the line. -/
def start_631 : Level := feedIn (canon 631)

checkpoints round631 := roundSchedule from start_631

theorem round_631 : Round 631 :=
  round_of_run rfl round631_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 632 items, with the next item in the line. -/
def start_632 : Level := feedIn (canon 632)

checkpoints round632 := roundSchedule from start_632

theorem round_632 : Round 632 :=
  round_of_run rfl round632_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 633 items, with the next item in the line. -/
def start_633 : Level := feedIn (canon 633)

checkpoints round633 := roundSchedule from start_633

theorem round_633 : Round 633 :=
  round_of_run rfl round633_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 634 items, with the next item in the line. -/
def start_634 : Level := feedIn (canon 634)

checkpoints round634 := roundSchedule from start_634

theorem round_634 : Round 634 :=
  round_of_run rfl round634_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 635 items, with the next item in the line. -/
def start_635 : Level := feedIn (canon 635)

checkpoints round635 := roundSchedule from start_635

theorem round_635 : Round 635 :=
  round_of_run rfl round635_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 636 items, with the next item in the line. -/
def start_636 : Level := feedIn (canon 636)

checkpoints round636 := roundSchedule from start_636

theorem round_636 : Round 636 :=
  round_of_run rfl round636_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 637 items, with the next item in the line. -/
def start_637 : Level := feedIn (canon 637)

checkpoints round637 := roundSchedule from start_637

theorem round_637 : Round 637 :=
  round_of_run rfl round637_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 638 items, with the next item in the line. -/
def start_638 : Level := feedIn (canon 638)

checkpoints round638 := roundSchedule from start_638

theorem round_638 : Round 638 :=
  round_of_run rfl round638_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 639 items, with the next item in the line. -/
def start_639 : Level := feedIn (canon 639)

checkpoints round639 := roundSchedule from start_639

theorem round_639 : Round 639 :=
  round_of_run rfl round639_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 640 items, with the next item in the line. -/
def start_640 : Level := feedIn (canon 640)

checkpoints round640 := roundSchedule from start_640

theorem round_640 : Round 640 :=
  round_of_run rfl round640_run (by circuit_decide) (by circuit_decide)

theorem rounds_625 (n : ℕ) (h1 : 625 ≤ n) (h2 : n < 641) : Round n := by
  interval_cases n
  exacts [
    round_625, round_626, round_627, round_628, round_629, round_630, round_631, round_632,
    round_633, round_634, round_635, round_636, round_637, round_638, round_639, round_640]

assert_standard_axioms rounds_625

end Redstone.Exhaustive.ItemSorter
