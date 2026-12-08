import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `369 ≤ n < 385` (`rounds_369`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 369 items, with the next item in the line. -/
def start_369 : Level := feedIn (canon 369)

checkpoints round369 := roundSchedule from start_369

theorem round_369 : Round 369 :=
  round_of_run rfl round369_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 370 items, with the next item in the line. -/
def start_370 : Level := feedIn (canon 370)

checkpoints round370 := roundSchedule from start_370

theorem round_370 : Round 370 :=
  round_of_run rfl round370_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 371 items, with the next item in the line. -/
def start_371 : Level := feedIn (canon 371)

checkpoints round371 := roundSchedule from start_371

theorem round_371 : Round 371 :=
  round_of_run rfl round371_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 372 items, with the next item in the line. -/
def start_372 : Level := feedIn (canon 372)

checkpoints round372 := roundSchedule from start_372

theorem round_372 : Round 372 :=
  round_of_run rfl round372_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 373 items, with the next item in the line. -/
def start_373 : Level := feedIn (canon 373)

checkpoints round373 := roundSchedule from start_373

theorem round_373 : Round 373 :=
  round_of_run rfl round373_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 374 items, with the next item in the line. -/
def start_374 : Level := feedIn (canon 374)

checkpoints round374 := roundSchedule from start_374

theorem round_374 : Round 374 :=
  round_of_run rfl round374_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 375 items, with the next item in the line. -/
def start_375 : Level := feedIn (canon 375)

checkpoints round375 := roundSchedule from start_375

theorem round_375 : Round 375 :=
  round_of_run rfl round375_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 376 items, with the next item in the line. -/
def start_376 : Level := feedIn (canon 376)

checkpoints round376 := roundSchedule from start_376

theorem round_376 : Round 376 :=
  round_of_run rfl round376_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 377 items, with the next item in the line. -/
def start_377 : Level := feedIn (canon 377)

checkpoints round377 := roundSchedule from start_377

theorem round_377 : Round 377 :=
  round_of_run rfl round377_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 378 items, with the next item in the line. -/
def start_378 : Level := feedIn (canon 378)

checkpoints round378 := roundSchedule from start_378

theorem round_378 : Round 378 :=
  round_of_run rfl round378_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 379 items, with the next item in the line. -/
def start_379 : Level := feedIn (canon 379)

checkpoints round379 := roundSchedule from start_379

theorem round_379 : Round 379 :=
  round_of_run rfl round379_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 380 items, with the next item in the line. -/
def start_380 : Level := feedIn (canon 380)

checkpoints round380 := roundSchedule from start_380

theorem round_380 : Round 380 :=
  round_of_run rfl round380_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 381 items, with the next item in the line. -/
def start_381 : Level := feedIn (canon 381)

checkpoints round381 := roundSchedule from start_381

theorem round_381 : Round 381 :=
  round_of_run rfl round381_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 382 items, with the next item in the line. -/
def start_382 : Level := feedIn (canon 382)

checkpoints round382 := roundSchedule from start_382

theorem round_382 : Round 382 :=
  round_of_run rfl round382_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 383 items, with the next item in the line. -/
def start_383 : Level := feedIn (canon 383)

checkpoints round383 := roundSchedule from start_383

theorem round_383 : Round 383 :=
  round_of_run rfl round383_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 384 items, with the next item in the line. -/
def start_384 : Level := feedIn (canon 384)

checkpoints round384 := roundSchedule from start_384

theorem round_384 : Round 384 :=
  round_of_run rfl round384_run (by circuit_decide) (by circuit_decide)

theorem rounds_369 (n : ℕ) (h1 : 369 ≤ n) (h2 : n < 385) : Round n := by
  interval_cases n
  exacts [
    round_369, round_370, round_371, round_372, round_373, round_374, round_375, round_376,
    round_377, round_378, round_379, round_380, round_381, round_382, round_383, round_384]

assert_standard_axioms rounds_369

end Redstone.Exhaustive.ItemSorter
