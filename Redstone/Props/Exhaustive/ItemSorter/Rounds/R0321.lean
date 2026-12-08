import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `321 ≤ n < 337` (`rounds_321`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 321 items, with the next item in the line. -/
def start_321 : Level := feedIn (canon 321)

checkpoints round321 := roundSchedule from start_321

theorem round_321 : Round 321 :=
  round_of_run rfl round321_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 322 items, with the next item in the line. -/
def start_322 : Level := feedIn (canon 322)

checkpoints round322 := roundSchedule from start_322

theorem round_322 : Round 322 :=
  round_of_run rfl round322_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 323 items, with the next item in the line. -/
def start_323 : Level := feedIn (canon 323)

checkpoints round323 := roundSchedule from start_323

theorem round_323 : Round 323 :=
  round_of_run rfl round323_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 324 items, with the next item in the line. -/
def start_324 : Level := feedIn (canon 324)

checkpoints round324 := roundSchedule from start_324

theorem round_324 : Round 324 :=
  round_of_run rfl round324_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 325 items, with the next item in the line. -/
def start_325 : Level := feedIn (canon 325)

checkpoints round325 := roundSchedule from start_325

theorem round_325 : Round 325 :=
  round_of_run rfl round325_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 326 items, with the next item in the line. -/
def start_326 : Level := feedIn (canon 326)

checkpoints round326 := roundSchedule from start_326

theorem round_326 : Round 326 :=
  round_of_run rfl round326_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 327 items, with the next item in the line. -/
def start_327 : Level := feedIn (canon 327)

checkpoints round327 := roundSchedule from start_327

theorem round_327 : Round 327 :=
  round_of_run rfl round327_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 328 items, with the next item in the line. -/
def start_328 : Level := feedIn (canon 328)

checkpoints round328 := roundSchedule from start_328

theorem round_328 : Round 328 :=
  round_of_run rfl round328_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 329 items, with the next item in the line. -/
def start_329 : Level := feedIn (canon 329)

checkpoints round329 := roundSchedule from start_329

theorem round_329 : Round 329 :=
  round_of_run rfl round329_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 330 items, with the next item in the line. -/
def start_330 : Level := feedIn (canon 330)

checkpoints round330 := roundSchedule from start_330

theorem round_330 : Round 330 :=
  round_of_run rfl round330_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 331 items, with the next item in the line. -/
def start_331 : Level := feedIn (canon 331)

checkpoints round331 := roundSchedule from start_331

theorem round_331 : Round 331 :=
  round_of_run rfl round331_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 332 items, with the next item in the line. -/
def start_332 : Level := feedIn (canon 332)

checkpoints round332 := roundSchedule from start_332

theorem round_332 : Round 332 :=
  round_of_run rfl round332_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 333 items, with the next item in the line. -/
def start_333 : Level := feedIn (canon 333)

checkpoints round333 := roundSchedule from start_333

theorem round_333 : Round 333 :=
  round_of_run rfl round333_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 334 items, with the next item in the line. -/
def start_334 : Level := feedIn (canon 334)

checkpoints round334 := roundSchedule from start_334

theorem round_334 : Round 334 :=
  round_of_run rfl round334_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 335 items, with the next item in the line. -/
def start_335 : Level := feedIn (canon 335)

checkpoints round335 := roundSchedule from start_335

theorem round_335 : Round 335 :=
  round_of_run rfl round335_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 336 items, with the next item in the line. -/
def start_336 : Level := feedIn (canon 336)

checkpoints round336 := roundSchedule from start_336

theorem round_336 : Round 336 :=
  round_of_run rfl round336_run (by circuit_decide) (by circuit_decide)

theorem rounds_321 (n : ℕ) (h1 : 321 ≤ n) (h2 : n < 337) : Round n := by
  interval_cases n
  exacts [
    round_321, round_322, round_323, round_324, round_325, round_326, round_327, round_328,
    round_329, round_330, round_331, round_332, round_333, round_334, round_335, round_336]

assert_standard_axioms rounds_321

end Redstone.Exhaustive.ItemSorter
