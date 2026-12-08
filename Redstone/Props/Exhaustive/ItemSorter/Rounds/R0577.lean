import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `577 ≤ n < 593` (`rounds_577`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 577 items, with the next item in the line. -/
def start_577 : Level := feedIn (canon 577)

checkpoints round577 := roundSchedule from start_577

theorem round_577 : Round 577 :=
  round_of_run rfl round577_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 578 items, with the next item in the line. -/
def start_578 : Level := feedIn (canon 578)

checkpoints round578 := roundSchedule from start_578

theorem round_578 : Round 578 :=
  round_of_run rfl round578_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 579 items, with the next item in the line. -/
def start_579 : Level := feedIn (canon 579)

checkpoints round579 := roundSchedule from start_579

theorem round_579 : Round 579 :=
  round_of_run rfl round579_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 580 items, with the next item in the line. -/
def start_580 : Level := feedIn (canon 580)

checkpoints round580 := roundSchedule from start_580

theorem round_580 : Round 580 :=
  round_of_run rfl round580_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 581 items, with the next item in the line. -/
def start_581 : Level := feedIn (canon 581)

checkpoints round581 := roundSchedule from start_581

theorem round_581 : Round 581 :=
  round_of_run rfl round581_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 582 items, with the next item in the line. -/
def start_582 : Level := feedIn (canon 582)

checkpoints round582 := roundSchedule from start_582

theorem round_582 : Round 582 :=
  round_of_run rfl round582_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 583 items, with the next item in the line. -/
def start_583 : Level := feedIn (canon 583)

checkpoints round583 := roundSchedule from start_583

theorem round_583 : Round 583 :=
  round_of_run rfl round583_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 584 items, with the next item in the line. -/
def start_584 : Level := feedIn (canon 584)

checkpoints round584 := roundSchedule from start_584

theorem round_584 : Round 584 :=
  round_of_run rfl round584_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 585 items, with the next item in the line. -/
def start_585 : Level := feedIn (canon 585)

checkpoints round585 := roundSchedule from start_585

theorem round_585 : Round 585 :=
  round_of_run rfl round585_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 586 items, with the next item in the line. -/
def start_586 : Level := feedIn (canon 586)

checkpoints round586 := roundSchedule from start_586

theorem round_586 : Round 586 :=
  round_of_run rfl round586_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 587 items, with the next item in the line. -/
def start_587 : Level := feedIn (canon 587)

checkpoints round587 := roundSchedule from start_587

theorem round_587 : Round 587 :=
  round_of_run rfl round587_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 588 items, with the next item in the line. -/
def start_588 : Level := feedIn (canon 588)

checkpoints round588 := roundSchedule from start_588

theorem round_588 : Round 588 :=
  round_of_run rfl round588_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 589 items, with the next item in the line. -/
def start_589 : Level := feedIn (canon 589)

checkpoints round589 := roundSchedule from start_589

theorem round_589 : Round 589 :=
  round_of_run rfl round589_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 590 items, with the next item in the line. -/
def start_590 : Level := feedIn (canon 590)

checkpoints round590 := roundSchedule from start_590

theorem round_590 : Round 590 :=
  round_of_run rfl round590_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 591 items, with the next item in the line. -/
def start_591 : Level := feedIn (canon 591)

checkpoints round591 := roundSchedule from start_591

theorem round_591 : Round 591 :=
  round_of_run rfl round591_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 592 items, with the next item in the line. -/
def start_592 : Level := feedIn (canon 592)

checkpoints round592 := roundSchedule from start_592

theorem round_592 : Round 592 :=
  round_of_run rfl round592_run (by circuit_decide) (by circuit_decide)

theorem rounds_577 (n : ℕ) (h1 : 577 ≤ n) (h2 : n < 593) : Round n := by
  interval_cases n
  exacts [
    round_577, round_578, round_579, round_580, round_581, round_582, round_583, round_584,
    round_585, round_586, round_587, round_588, round_589, round_590, round_591, round_592]

assert_standard_axioms rounds_577

end Redstone.Exhaustive.ItemSorter
