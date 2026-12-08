import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `337 ≤ n < 353` (`rounds_337`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 337 items, with the next item in the line. -/
def start_337 : Level := feedIn (canon 337)

checkpoints round337 := roundSchedule from start_337

theorem round_337 : Round 337 :=
  round_of_run rfl round337_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 338 items, with the next item in the line. -/
def start_338 : Level := feedIn (canon 338)

checkpoints round338 := roundSchedule from start_338

theorem round_338 : Round 338 :=
  round_of_run rfl round338_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 339 items, with the next item in the line. -/
def start_339 : Level := feedIn (canon 339)

checkpoints round339 := roundSchedule from start_339

theorem round_339 : Round 339 :=
  round_of_run rfl round339_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 340 items, with the next item in the line. -/
def start_340 : Level := feedIn (canon 340)

checkpoints round340 := roundSchedule from start_340

theorem round_340 : Round 340 :=
  round_of_run rfl round340_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 341 items, with the next item in the line. -/
def start_341 : Level := feedIn (canon 341)

checkpoints round341 := roundSchedule from start_341

theorem round_341 : Round 341 :=
  round_of_run rfl round341_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 342 items, with the next item in the line. -/
def start_342 : Level := feedIn (canon 342)

checkpoints round342 := roundSchedule from start_342

theorem round_342 : Round 342 :=
  round_of_run rfl round342_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 343 items, with the next item in the line. -/
def start_343 : Level := feedIn (canon 343)

checkpoints round343 := roundSchedule from start_343

theorem round_343 : Round 343 :=
  round_of_run rfl round343_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 344 items, with the next item in the line. -/
def start_344 : Level := feedIn (canon 344)

checkpoints round344 := roundSchedule from start_344

theorem round_344 : Round 344 :=
  round_of_run rfl round344_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 345 items, with the next item in the line. -/
def start_345 : Level := feedIn (canon 345)

checkpoints round345 := roundSchedule from start_345

theorem round_345 : Round 345 :=
  round_of_run rfl round345_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 346 items, with the next item in the line. -/
def start_346 : Level := feedIn (canon 346)

checkpoints round346 := roundSchedule from start_346

theorem round_346 : Round 346 :=
  round_of_run rfl round346_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 347 items, with the next item in the line. -/
def start_347 : Level := feedIn (canon 347)

checkpoints round347 := roundSchedule from start_347

theorem round_347 : Round 347 :=
  round_of_run rfl round347_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 348 items, with the next item in the line. -/
def start_348 : Level := feedIn (canon 348)

checkpoints round348 := roundSchedule from start_348

theorem round_348 : Round 348 :=
  round_of_run rfl round348_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 349 items, with the next item in the line. -/
def start_349 : Level := feedIn (canon 349)

checkpoints round349 := roundSchedule from start_349

theorem round_349 : Round 349 :=
  round_of_run rfl round349_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 350 items, with the next item in the line. -/
def start_350 : Level := feedIn (canon 350)

checkpoints round350 := roundSchedule from start_350

theorem round_350 : Round 350 :=
  round_of_run rfl round350_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 351 items, with the next item in the line. -/
def start_351 : Level := feedIn (canon 351)

checkpoints round351 := roundSchedule from start_351

theorem round_351 : Round 351 :=
  round_of_run rfl round351_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 352 items, with the next item in the line. -/
def start_352 : Level := feedIn (canon 352)

checkpoints round352 := roundSchedule from start_352

theorem round_352 : Round 352 :=
  round_of_run rfl round352_run (by circuit_decide) (by circuit_decide)

theorem rounds_337 (n : ℕ) (h1 : 337 ≤ n) (h2 : n < 353) : Round n := by
  interval_cases n
  exacts [
    round_337, round_338, round_339, round_340, round_341, round_342, round_343, round_344,
    round_345, round_346, round_347, round_348, round_349, round_350, round_351, round_352]

assert_standard_axioms rounds_337

end Redstone.Exhaustive.ItemSorter
