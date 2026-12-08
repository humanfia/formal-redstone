import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `417 ≤ n < 433` (`rounds_417`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 417 items, with the next item in the line. -/
def start_417 : Level := feedIn (canon 417)

checkpoints round417 := roundSchedule from start_417

theorem round_417 : Round 417 :=
  round_of_run rfl round417_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 418 items, with the next item in the line. -/
def start_418 : Level := feedIn (canon 418)

checkpoints round418 := roundSchedule from start_418

theorem round_418 : Round 418 :=
  round_of_run rfl round418_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 419 items, with the next item in the line. -/
def start_419 : Level := feedIn (canon 419)

checkpoints round419 := roundSchedule from start_419

theorem round_419 : Round 419 :=
  round_of_run rfl round419_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 420 items, with the next item in the line. -/
def start_420 : Level := feedIn (canon 420)

checkpoints round420 := roundSchedule from start_420

theorem round_420 : Round 420 :=
  round_of_run rfl round420_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 421 items, with the next item in the line. -/
def start_421 : Level := feedIn (canon 421)

checkpoints round421 := roundSchedule from start_421

theorem round_421 : Round 421 :=
  round_of_run rfl round421_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 422 items, with the next item in the line. -/
def start_422 : Level := feedIn (canon 422)

checkpoints round422 := roundSchedule from start_422

theorem round_422 : Round 422 :=
  round_of_run rfl round422_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 423 items, with the next item in the line. -/
def start_423 : Level := feedIn (canon 423)

checkpoints round423 := roundSchedule from start_423

theorem round_423 : Round 423 :=
  round_of_run rfl round423_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 424 items, with the next item in the line. -/
def start_424 : Level := feedIn (canon 424)

checkpoints round424 := roundSchedule from start_424

theorem round_424 : Round 424 :=
  round_of_run rfl round424_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 425 items, with the next item in the line. -/
def start_425 : Level := feedIn (canon 425)

checkpoints round425 := roundSchedule from start_425

theorem round_425 : Round 425 :=
  round_of_run rfl round425_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 426 items, with the next item in the line. -/
def start_426 : Level := feedIn (canon 426)

checkpoints round426 := roundSchedule from start_426

theorem round_426 : Round 426 :=
  round_of_run rfl round426_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 427 items, with the next item in the line. -/
def start_427 : Level := feedIn (canon 427)

checkpoints round427 := roundSchedule from start_427

theorem round_427 : Round 427 :=
  round_of_run rfl round427_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 428 items, with the next item in the line. -/
def start_428 : Level := feedIn (canon 428)

checkpoints round428 := roundSchedule from start_428

theorem round_428 : Round 428 :=
  round_of_run rfl round428_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 429 items, with the next item in the line. -/
def start_429 : Level := feedIn (canon 429)

checkpoints round429 := roundSchedule from start_429

theorem round_429 : Round 429 :=
  round_of_run rfl round429_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 430 items, with the next item in the line. -/
def start_430 : Level := feedIn (canon 430)

checkpoints round430 := roundSchedule from start_430

theorem round_430 : Round 430 :=
  round_of_run rfl round430_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 431 items, with the next item in the line. -/
def start_431 : Level := feedIn (canon 431)

checkpoints round431 := roundSchedule from start_431

theorem round_431 : Round 431 :=
  round_of_run rfl round431_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 432 items, with the next item in the line. -/
def start_432 : Level := feedIn (canon 432)

checkpoints round432 := roundSchedule from start_432

theorem round_432 : Round 432 :=
  round_of_run rfl round432_run (by circuit_decide) (by circuit_decide)

theorem rounds_417 (n : ℕ) (h1 : 417 ≤ n) (h2 : n < 433) : Round n := by
  interval_cases n
  exacts [
    round_417, round_418, round_419, round_420, round_421, round_422, round_423, round_424,
    round_425, round_426, round_427, round_428, round_429, round_430, round_431, round_432]

assert_standard_axioms rounds_417

end Redstone.Exhaustive.ItemSorter
