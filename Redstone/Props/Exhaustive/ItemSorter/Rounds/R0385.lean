import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `385 ≤ n < 401` (`rounds_385`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 385 items, with the next item in the line. -/
def start_385 : Level := feedIn (canon 385)

checkpoints round385 := roundSchedule from start_385

theorem round_385 : Round 385 :=
  round_of_run rfl round385_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 386 items, with the next item in the line. -/
def start_386 : Level := feedIn (canon 386)

checkpoints round386 := roundSchedule from start_386

theorem round_386 : Round 386 :=
  round_of_run rfl round386_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 387 items, with the next item in the line. -/
def start_387 : Level := feedIn (canon 387)

checkpoints round387 := roundSchedule from start_387

theorem round_387 : Round 387 :=
  round_of_run rfl round387_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 388 items, with the next item in the line. -/
def start_388 : Level := feedIn (canon 388)

checkpoints round388 := roundSchedule from start_388

theorem round_388 : Round 388 :=
  round_of_run rfl round388_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 389 items, with the next item in the line. -/
def start_389 : Level := feedIn (canon 389)

checkpoints round389 := roundSchedule from start_389

theorem round_389 : Round 389 :=
  round_of_run rfl round389_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 390 items, with the next item in the line. -/
def start_390 : Level := feedIn (canon 390)

checkpoints round390 := roundSchedule from start_390

theorem round_390 : Round 390 :=
  round_of_run rfl round390_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 391 items, with the next item in the line. -/
def start_391 : Level := feedIn (canon 391)

checkpoints round391 := roundSchedule from start_391

theorem round_391 : Round 391 :=
  round_of_run rfl round391_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 392 items, with the next item in the line. -/
def start_392 : Level := feedIn (canon 392)

checkpoints round392 := roundSchedule from start_392

theorem round_392 : Round 392 :=
  round_of_run rfl round392_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 393 items, with the next item in the line. -/
def start_393 : Level := feedIn (canon 393)

checkpoints round393 := roundSchedule from start_393

theorem round_393 : Round 393 :=
  round_of_run rfl round393_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 394 items, with the next item in the line. -/
def start_394 : Level := feedIn (canon 394)

checkpoints round394 := roundSchedule from start_394

theorem round_394 : Round 394 :=
  round_of_run rfl round394_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 395 items, with the next item in the line. -/
def start_395 : Level := feedIn (canon 395)

checkpoints round395 := roundSchedule from start_395

theorem round_395 : Round 395 :=
  round_of_run rfl round395_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 396 items, with the next item in the line. -/
def start_396 : Level := feedIn (canon 396)

checkpoints round396 := roundSchedule from start_396

theorem round_396 : Round 396 :=
  round_of_run rfl round396_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 397 items, with the next item in the line. -/
def start_397 : Level := feedIn (canon 397)

checkpoints round397 := roundSchedule from start_397

theorem round_397 : Round 397 :=
  round_of_run rfl round397_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 398 items, with the next item in the line. -/
def start_398 : Level := feedIn (canon 398)

checkpoints round398 := roundSchedule from start_398

theorem round_398 : Round 398 :=
  round_of_run rfl round398_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 399 items, with the next item in the line. -/
def start_399 : Level := feedIn (canon 399)

checkpoints round399 := roundSchedule from start_399

theorem round_399 : Round 399 :=
  round_of_run rfl round399_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 400 items, with the next item in the line. -/
def start_400 : Level := feedIn (canon 400)

checkpoints round400 := roundSchedule from start_400

theorem round_400 : Round 400 :=
  round_of_run rfl round400_run (by circuit_decide) (by circuit_decide)

theorem rounds_385 (n : ℕ) (h1 : 385 ≤ n) (h2 : n < 401) : Round n := by
  interval_cases n
  exacts [
    round_385, round_386, round_387, round_388, round_389, round_390, round_391, round_392,
    round_393, round_394, round_395, round_396, round_397, round_398, round_399, round_400]

assert_standard_axioms rounds_385

end Redstone.Exhaustive.ItemSorter
