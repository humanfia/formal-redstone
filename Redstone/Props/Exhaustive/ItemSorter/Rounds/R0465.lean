import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `465 ≤ n < 481` (`rounds_465`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 465 items, with the next item in the line. -/
def start_465 : Level := feedIn (canon 465)

checkpoints round465 := roundSchedule from start_465

theorem round_465 : Round 465 :=
  round_of_run rfl round465_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 466 items, with the next item in the line. -/
def start_466 : Level := feedIn (canon 466)

checkpoints round466 := roundSchedule from start_466

theorem round_466 : Round 466 :=
  round_of_run rfl round466_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 467 items, with the next item in the line. -/
def start_467 : Level := feedIn (canon 467)

checkpoints round467 := roundSchedule from start_467

theorem round_467 : Round 467 :=
  round_of_run rfl round467_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 468 items, with the next item in the line. -/
def start_468 : Level := feedIn (canon 468)

checkpoints round468 := roundSchedule from start_468

theorem round_468 : Round 468 :=
  round_of_run rfl round468_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 469 items, with the next item in the line. -/
def start_469 : Level := feedIn (canon 469)

checkpoints round469 := roundSchedule from start_469

theorem round_469 : Round 469 :=
  round_of_run rfl round469_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 470 items, with the next item in the line. -/
def start_470 : Level := feedIn (canon 470)

checkpoints round470 := roundSchedule from start_470

theorem round_470 : Round 470 :=
  round_of_run rfl round470_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 471 items, with the next item in the line. -/
def start_471 : Level := feedIn (canon 471)

checkpoints round471 := roundSchedule from start_471

theorem round_471 : Round 471 :=
  round_of_run rfl round471_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 472 items, with the next item in the line. -/
def start_472 : Level := feedIn (canon 472)

checkpoints round472 := roundSchedule from start_472

theorem round_472 : Round 472 :=
  round_of_run rfl round472_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 473 items, with the next item in the line. -/
def start_473 : Level := feedIn (canon 473)

checkpoints round473 := roundSchedule from start_473

theorem round_473 : Round 473 :=
  round_of_run rfl round473_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 474 items, with the next item in the line. -/
def start_474 : Level := feedIn (canon 474)

checkpoints round474 := roundSchedule from start_474

theorem round_474 : Round 474 :=
  round_of_run rfl round474_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 475 items, with the next item in the line. -/
def start_475 : Level := feedIn (canon 475)

checkpoints round475 := roundSchedule from start_475

theorem round_475 : Round 475 :=
  round_of_run rfl round475_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 476 items, with the next item in the line. -/
def start_476 : Level := feedIn (canon 476)

checkpoints round476 := roundSchedule from start_476

theorem round_476 : Round 476 :=
  round_of_run rfl round476_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 477 items, with the next item in the line. -/
def start_477 : Level := feedIn (canon 477)

checkpoints round477 := roundSchedule from start_477

theorem round_477 : Round 477 :=
  round_of_run rfl round477_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 478 items, with the next item in the line. -/
def start_478 : Level := feedIn (canon 478)

checkpoints round478 := roundSchedule from start_478

theorem round_478 : Round 478 :=
  round_of_run rfl round478_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 479 items, with the next item in the line. -/
def start_479 : Level := feedIn (canon 479)

checkpoints round479 := roundSchedule from start_479

theorem round_479 : Round 479 :=
  round_of_run rfl round479_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 480 items, with the next item in the line. -/
def start_480 : Level := feedIn (canon 480)

checkpoints round480 := roundSchedule from start_480

theorem round_480 : Round 480 :=
  round_of_run rfl round480_run (by circuit_decide) (by circuit_decide)

theorem rounds_465 (n : ℕ) (h1 : 465 ≤ n) (h2 : n < 481) : Round n := by
  interval_cases n
  exacts [
    round_465, round_466, round_467, round_468, round_469, round_470, round_471, round_472,
    round_473, round_474, round_475, round_476, round_477, round_478, round_479, round_480]

assert_standard_axioms rounds_465

end Redstone.Exhaustive.ItemSorter
