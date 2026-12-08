import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `433 ≤ n < 449` (`rounds_433`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 433 items, with the next item in the line. -/
def start_433 : Level := feedIn (canon 433)

checkpoints round433 := roundSchedule from start_433

theorem round_433 : Round 433 :=
  round_of_run rfl round433_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 434 items, with the next item in the line. -/
def start_434 : Level := feedIn (canon 434)

checkpoints round434 := roundSchedule from start_434

theorem round_434 : Round 434 :=
  round_of_run rfl round434_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 435 items, with the next item in the line. -/
def start_435 : Level := feedIn (canon 435)

checkpoints round435 := roundSchedule from start_435

theorem round_435 : Round 435 :=
  round_of_run rfl round435_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 436 items, with the next item in the line. -/
def start_436 : Level := feedIn (canon 436)

checkpoints round436 := roundSchedule from start_436

theorem round_436 : Round 436 :=
  round_of_run rfl round436_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 437 items, with the next item in the line. -/
def start_437 : Level := feedIn (canon 437)

checkpoints round437 := roundSchedule from start_437

theorem round_437 : Round 437 :=
  round_of_run rfl round437_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 438 items, with the next item in the line. -/
def start_438 : Level := feedIn (canon 438)

checkpoints round438 := roundSchedule from start_438

theorem round_438 : Round 438 :=
  round_of_run rfl round438_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 439 items, with the next item in the line. -/
def start_439 : Level := feedIn (canon 439)

checkpoints round439 := roundSchedule from start_439

theorem round_439 : Round 439 :=
  round_of_run rfl round439_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 440 items, with the next item in the line. -/
def start_440 : Level := feedIn (canon 440)

checkpoints round440 := roundSchedule from start_440

theorem round_440 : Round 440 :=
  round_of_run rfl round440_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 441 items, with the next item in the line. -/
def start_441 : Level := feedIn (canon 441)

checkpoints round441 := roundSchedule from start_441

theorem round_441 : Round 441 :=
  round_of_run rfl round441_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 442 items, with the next item in the line. -/
def start_442 : Level := feedIn (canon 442)

checkpoints round442 := roundSchedule from start_442

theorem round_442 : Round 442 :=
  round_of_run rfl round442_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 443 items, with the next item in the line. -/
def start_443 : Level := feedIn (canon 443)

checkpoints round443 := roundSchedule from start_443

theorem round_443 : Round 443 :=
  round_of_run rfl round443_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 444 items, with the next item in the line. -/
def start_444 : Level := feedIn (canon 444)

checkpoints round444 := roundSchedule from start_444

theorem round_444 : Round 444 :=
  round_of_run rfl round444_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 445 items, with the next item in the line. -/
def start_445 : Level := feedIn (canon 445)

checkpoints round445 := roundSchedule from start_445

theorem round_445 : Round 445 :=
  round_of_run rfl round445_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 446 items, with the next item in the line. -/
def start_446 : Level := feedIn (canon 446)

checkpoints round446 := roundSchedule from start_446

theorem round_446 : Round 446 :=
  round_of_run rfl round446_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 447 items, with the next item in the line. -/
def start_447 : Level := feedIn (canon 447)

checkpoints round447 := roundSchedule from start_447

theorem round_447 : Round 447 :=
  round_of_run rfl round447_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 448 items, with the next item in the line. -/
def start_448 : Level := feedIn (canon 448)

checkpoints round448 := roundSchedule from start_448

theorem round_448 : Round 448 :=
  round_of_run rfl round448_run (by circuit_decide) (by circuit_decide)

theorem rounds_433 (n : ℕ) (h1 : 433 ≤ n) (h2 : n < 449) : Round n := by
  interval_cases n
  exacts [
    round_433, round_434, round_435, round_436, round_437, round_438, round_439, round_440,
    round_441, round_442, round_443, round_444, round_445, round_446, round_447, round_448]

assert_standard_axioms rounds_433

end Redstone.Exhaustive.ItemSorter
