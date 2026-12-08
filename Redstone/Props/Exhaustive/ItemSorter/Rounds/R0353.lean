import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `353 ≤ n < 369` (`rounds_353`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 353 items, with the next item in the line. -/
def start_353 : Level := feedIn (canon 353)

checkpoints round353 := roundSchedule from start_353

theorem round_353 : Round 353 :=
  round_of_run rfl round353_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 354 items, with the next item in the line. -/
def start_354 : Level := feedIn (canon 354)

checkpoints round354 := roundSchedule from start_354

theorem round_354 : Round 354 :=
  round_of_run rfl round354_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 355 items, with the next item in the line. -/
def start_355 : Level := feedIn (canon 355)

checkpoints round355 := roundSchedule from start_355

theorem round_355 : Round 355 :=
  round_of_run rfl round355_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 356 items, with the next item in the line. -/
def start_356 : Level := feedIn (canon 356)

checkpoints round356 := roundSchedule from start_356

theorem round_356 : Round 356 :=
  round_of_run rfl round356_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 357 items, with the next item in the line. -/
def start_357 : Level := feedIn (canon 357)

checkpoints round357 := roundSchedule from start_357

theorem round_357 : Round 357 :=
  round_of_run rfl round357_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 358 items, with the next item in the line. -/
def start_358 : Level := feedIn (canon 358)

checkpoints round358 := roundSchedule from start_358

theorem round_358 : Round 358 :=
  round_of_run rfl round358_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 359 items, with the next item in the line. -/
def start_359 : Level := feedIn (canon 359)

checkpoints round359 := roundSchedule from start_359

theorem round_359 : Round 359 :=
  round_of_run rfl round359_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 360 items, with the next item in the line. -/
def start_360 : Level := feedIn (canon 360)

checkpoints round360 := roundSchedule from start_360

theorem round_360 : Round 360 :=
  round_of_run rfl round360_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 361 items, with the next item in the line. -/
def start_361 : Level := feedIn (canon 361)

checkpoints round361 := roundSchedule from start_361

theorem round_361 : Round 361 :=
  round_of_run rfl round361_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 362 items, with the next item in the line. -/
def start_362 : Level := feedIn (canon 362)

checkpoints round362 := roundSchedule from start_362

theorem round_362 : Round 362 :=
  round_of_run rfl round362_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 363 items, with the next item in the line. -/
def start_363 : Level := feedIn (canon 363)

checkpoints round363 := roundSchedule from start_363

theorem round_363 : Round 363 :=
  round_of_run rfl round363_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 364 items, with the next item in the line. -/
def start_364 : Level := feedIn (canon 364)

checkpoints round364 := roundSchedule from start_364

theorem round_364 : Round 364 :=
  round_of_run rfl round364_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 365 items, with the next item in the line. -/
def start_365 : Level := feedIn (canon 365)

checkpoints round365 := roundSchedule from start_365

theorem round_365 : Round 365 :=
  round_of_run rfl round365_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 366 items, with the next item in the line. -/
def start_366 : Level := feedIn (canon 366)

checkpoints round366 := roundSchedule from start_366

theorem round_366 : Round 366 :=
  round_of_run rfl round366_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 367 items, with the next item in the line. -/
def start_367 : Level := feedIn (canon 367)

checkpoints round367 := roundSchedule from start_367

theorem round_367 : Round 367 :=
  round_of_run rfl round367_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 368 items, with the next item in the line. -/
def start_368 : Level := feedIn (canon 368)

checkpoints round368 := roundSchedule from start_368

theorem round_368 : Round 368 :=
  round_of_run rfl round368_run (by circuit_decide) (by circuit_decide)

theorem rounds_353 (n : ℕ) (h1 : 353 ≤ n) (h2 : n < 369) : Round n := by
  interval_cases n
  exacts [
    round_353, round_354, round_355, round_356, round_357, round_358, round_359, round_360,
    round_361, round_362, round_363, round_364, round_365, round_366, round_367, round_368]

assert_standard_axioms rounds_353

end Redstone.Exhaustive.ItemSorter
