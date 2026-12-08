import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `401 ≤ n < 417` (`rounds_401`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 401 items, with the next item in the line. -/
def start_401 : Level := feedIn (canon 401)

checkpoints round401 := roundSchedule from start_401

theorem round_401 : Round 401 :=
  round_of_run rfl round401_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 402 items, with the next item in the line. -/
def start_402 : Level := feedIn (canon 402)

checkpoints round402 := roundSchedule from start_402

theorem round_402 : Round 402 :=
  round_of_run rfl round402_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 403 items, with the next item in the line. -/
def start_403 : Level := feedIn (canon 403)

checkpoints round403 := roundSchedule from start_403

theorem round_403 : Round 403 :=
  round_of_run rfl round403_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 404 items, with the next item in the line. -/
def start_404 : Level := feedIn (canon 404)

checkpoints round404 := roundSchedule from start_404

theorem round_404 : Round 404 :=
  round_of_run rfl round404_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 405 items, with the next item in the line. -/
def start_405 : Level := feedIn (canon 405)

checkpoints round405 := roundSchedule from start_405

theorem round_405 : Round 405 :=
  round_of_run rfl round405_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 406 items, with the next item in the line. -/
def start_406 : Level := feedIn (canon 406)

checkpoints round406 := roundSchedule from start_406

theorem round_406 : Round 406 :=
  round_of_run rfl round406_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 407 items, with the next item in the line. -/
def start_407 : Level := feedIn (canon 407)

checkpoints round407 := roundSchedule from start_407

theorem round_407 : Round 407 :=
  round_of_run rfl round407_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 408 items, with the next item in the line. -/
def start_408 : Level := feedIn (canon 408)

checkpoints round408 := roundSchedule from start_408

theorem round_408 : Round 408 :=
  round_of_run rfl round408_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 409 items, with the next item in the line. -/
def start_409 : Level := feedIn (canon 409)

checkpoints round409 := roundSchedule from start_409

theorem round_409 : Round 409 :=
  round_of_run rfl round409_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 410 items, with the next item in the line. -/
def start_410 : Level := feedIn (canon 410)

checkpoints round410 := roundSchedule from start_410

theorem round_410 : Round 410 :=
  round_of_run rfl round410_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 411 items, with the next item in the line. -/
def start_411 : Level := feedIn (canon 411)

checkpoints round411 := roundSchedule from start_411

theorem round_411 : Round 411 :=
  round_of_run rfl round411_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 412 items, with the next item in the line. -/
def start_412 : Level := feedIn (canon 412)

checkpoints round412 := roundSchedule from start_412

theorem round_412 : Round 412 :=
  round_of_run rfl round412_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 413 items, with the next item in the line. -/
def start_413 : Level := feedIn (canon 413)

checkpoints round413 := roundSchedule from start_413

theorem round_413 : Round 413 :=
  round_of_run rfl round413_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 414 items, with the next item in the line. -/
def start_414 : Level := feedIn (canon 414)

checkpoints round414 := roundSchedule from start_414

theorem round_414 : Round 414 :=
  round_of_run rfl round414_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 415 items, with the next item in the line. -/
def start_415 : Level := feedIn (canon 415)

checkpoints round415 := roundSchedule from start_415

theorem round_415 : Round 415 :=
  round_of_run rfl round415_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 416 items, with the next item in the line. -/
def start_416 : Level := feedIn (canon 416)

checkpoints round416 := roundSchedule from start_416

theorem round_416 : Round 416 :=
  round_of_run rfl round416_run (by circuit_decide) (by circuit_decide)

theorem rounds_401 (n : ℕ) (h1 : 401 ≤ n) (h2 : n < 417) : Round n := by
  interval_cases n
  exacts [
    round_401, round_402, round_403, round_404, round_405, round_406, round_407, round_408,
    round_409, round_410, round_411, round_412, round_413, round_414, round_415, round_416]

assert_standard_axioms rounds_401

end Redstone.Exhaustive.ItemSorter
