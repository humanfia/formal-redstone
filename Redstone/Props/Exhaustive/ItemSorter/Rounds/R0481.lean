import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `481 ≤ n < 497` (`rounds_481`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 481 items, with the next item in the line. -/
def start_481 : Level := feedIn (canon 481)

checkpoints round481 := roundSchedule from start_481

theorem round_481 : Round 481 :=
  round_of_run rfl round481_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 482 items, with the next item in the line. -/
def start_482 : Level := feedIn (canon 482)

checkpoints round482 := roundSchedule from start_482

theorem round_482 : Round 482 :=
  round_of_run rfl round482_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 483 items, with the next item in the line. -/
def start_483 : Level := feedIn (canon 483)

checkpoints round483 := roundSchedule from start_483

theorem round_483 : Round 483 :=
  round_of_run rfl round483_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 484 items, with the next item in the line. -/
def start_484 : Level := feedIn (canon 484)

checkpoints round484 := roundSchedule from start_484

theorem round_484 : Round 484 :=
  round_of_run rfl round484_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 485 items, with the next item in the line. -/
def start_485 : Level := feedIn (canon 485)

checkpoints round485 := roundSchedule from start_485

theorem round_485 : Round 485 :=
  round_of_run rfl round485_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 486 items, with the next item in the line. -/
def start_486 : Level := feedIn (canon 486)

checkpoints round486 := roundSchedule from start_486

theorem round_486 : Round 486 :=
  round_of_run rfl round486_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 487 items, with the next item in the line. -/
def start_487 : Level := feedIn (canon 487)

checkpoints round487 := roundSchedule from start_487

theorem round_487 : Round 487 :=
  round_of_run rfl round487_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 488 items, with the next item in the line. -/
def start_488 : Level := feedIn (canon 488)

checkpoints round488 := roundSchedule from start_488

theorem round_488 : Round 488 :=
  round_of_run rfl round488_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 489 items, with the next item in the line. -/
def start_489 : Level := feedIn (canon 489)

checkpoints round489 := roundSchedule from start_489

theorem round_489 : Round 489 :=
  round_of_run rfl round489_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 490 items, with the next item in the line. -/
def start_490 : Level := feedIn (canon 490)

checkpoints round490 := roundSchedule from start_490

theorem round_490 : Round 490 :=
  round_of_run rfl round490_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 491 items, with the next item in the line. -/
def start_491 : Level := feedIn (canon 491)

checkpoints round491 := roundSchedule from start_491

theorem round_491 : Round 491 :=
  round_of_run rfl round491_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 492 items, with the next item in the line. -/
def start_492 : Level := feedIn (canon 492)

checkpoints round492 := roundSchedule from start_492

theorem round_492 : Round 492 :=
  round_of_run rfl round492_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 493 items, with the next item in the line. -/
def start_493 : Level := feedIn (canon 493)

checkpoints round493 := roundSchedule from start_493

theorem round_493 : Round 493 :=
  round_of_run rfl round493_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 494 items, with the next item in the line. -/
def start_494 : Level := feedIn (canon 494)

checkpoints round494 := roundSchedule from start_494

theorem round_494 : Round 494 :=
  round_of_run rfl round494_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 495 items, with the next item in the line. -/
def start_495 : Level := feedIn (canon 495)

checkpoints round495 := roundSchedule from start_495

theorem round_495 : Round 495 :=
  round_of_run rfl round495_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 496 items, with the next item in the line. -/
def start_496 : Level := feedIn (canon 496)

checkpoints round496 := roundSchedule from start_496

theorem round_496 : Round 496 :=
  round_of_run rfl round496_run (by circuit_decide) (by circuit_decide)

theorem rounds_481 (n : ℕ) (h1 : 481 ≤ n) (h2 : n < 497) : Round n := by
  interval_cases n
  exacts [
    round_481, round_482, round_483, round_484, round_485, round_486, round_487, round_488,
    round_489, round_490, round_491, round_492, round_493, round_494, round_495, round_496]

assert_standard_axioms rounds_481

end Redstone.Exhaustive.ItemSorter
