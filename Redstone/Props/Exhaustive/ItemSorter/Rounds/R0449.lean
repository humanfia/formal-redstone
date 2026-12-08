import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `449 ≤ n < 465` (`rounds_449`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 449 items, with the next item in the line. -/
def start_449 : Level := feedIn (canon 449)

checkpoints round449 := roundSchedule from start_449

theorem round_449 : Round 449 :=
  round_of_run rfl round449_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 450 items, with the next item in the line. -/
def start_450 : Level := feedIn (canon 450)

checkpoints round450 := roundSchedule from start_450

theorem round_450 : Round 450 :=
  round_of_run rfl round450_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 451 items, with the next item in the line. -/
def start_451 : Level := feedIn (canon 451)

checkpoints round451 := roundSchedule from start_451

theorem round_451 : Round 451 :=
  round_of_run rfl round451_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 452 items, with the next item in the line. -/
def start_452 : Level := feedIn (canon 452)

checkpoints round452 := roundSchedule from start_452

theorem round_452 : Round 452 :=
  round_of_run rfl round452_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 453 items, with the next item in the line. -/
def start_453 : Level := feedIn (canon 453)

checkpoints round453 := roundSchedule from start_453

theorem round_453 : Round 453 :=
  round_of_run rfl round453_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 454 items, with the next item in the line. -/
def start_454 : Level := feedIn (canon 454)

checkpoints round454 := roundSchedule from start_454

theorem round_454 : Round 454 :=
  round_of_run rfl round454_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 455 items, with the next item in the line. -/
def start_455 : Level := feedIn (canon 455)

checkpoints round455 := roundSchedule from start_455

theorem round_455 : Round 455 :=
  round_of_run rfl round455_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 456 items, with the next item in the line. -/
def start_456 : Level := feedIn (canon 456)

checkpoints round456 := roundSchedule from start_456

theorem round_456 : Round 456 :=
  round_of_run rfl round456_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 457 items, with the next item in the line. -/
def start_457 : Level := feedIn (canon 457)

checkpoints round457 := roundSchedule from start_457

theorem round_457 : Round 457 :=
  round_of_run rfl round457_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 458 items, with the next item in the line. -/
def start_458 : Level := feedIn (canon 458)

checkpoints round458 := roundSchedule from start_458

theorem round_458 : Round 458 :=
  round_of_run rfl round458_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 459 items, with the next item in the line. -/
def start_459 : Level := feedIn (canon 459)

checkpoints round459 := roundSchedule from start_459

theorem round_459 : Round 459 :=
  round_of_run rfl round459_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 460 items, with the next item in the line. -/
def start_460 : Level := feedIn (canon 460)

checkpoints round460 := roundSchedule from start_460

theorem round_460 : Round 460 :=
  round_of_run rfl round460_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 461 items, with the next item in the line. -/
def start_461 : Level := feedIn (canon 461)

checkpoints round461 := roundSchedule from start_461

theorem round_461 : Round 461 :=
  round_of_run rfl round461_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 462 items, with the next item in the line. -/
def start_462 : Level := feedIn (canon 462)

checkpoints round462 := roundSchedule from start_462

theorem round_462 : Round 462 :=
  round_of_run rfl round462_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 463 items, with the next item in the line. -/
def start_463 : Level := feedIn (canon 463)

checkpoints round463 := roundSchedule from start_463

theorem round_463 : Round 463 :=
  round_of_run rfl round463_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 464 items, with the next item in the line. -/
def start_464 : Level := feedIn (canon 464)

checkpoints round464 := roundSchedule from start_464

theorem round_464 : Round 464 :=
  round_of_run rfl round464_run (by circuit_decide) (by circuit_decide)

theorem rounds_449 (n : ℕ) (h1 : 449 ≤ n) (h2 : n < 465) : Round n := by
  interval_cases n
  exacts [
    round_449, round_450, round_451, round_452, round_453, round_454, round_455, round_456,
    round_457, round_458, round_459, round_460, round_461, round_462, round_463, round_464]

assert_standard_axioms rounds_449

end Redstone.Exhaustive.ItemSorter
