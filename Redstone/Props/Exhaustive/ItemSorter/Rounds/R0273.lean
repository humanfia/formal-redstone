import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `273 ≤ n < 289` (`rounds_273`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 273 items, with the next item in the line. -/
def start_273 : Level := feedIn (canon 273)

checkpoints round273 := roundSchedule from start_273

theorem round_273 : Round 273 :=
  round_of_run rfl round273_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 274 items, with the next item in the line. -/
def start_274 : Level := feedIn (canon 274)

checkpoints round274 := roundSchedule from start_274

theorem round_274 : Round 274 :=
  round_of_run rfl round274_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 275 items, with the next item in the line. -/
def start_275 : Level := feedIn (canon 275)

checkpoints round275 := roundSchedule from start_275

theorem round_275 : Round 275 :=
  round_of_run rfl round275_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 276 items, with the next item in the line. -/
def start_276 : Level := feedIn (canon 276)

checkpoints round276 := roundSchedule from start_276

theorem round_276 : Round 276 :=
  round_of_run rfl round276_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 277 items, with the next item in the line. -/
def start_277 : Level := feedIn (canon 277)

checkpoints round277 := roundSchedule from start_277

theorem round_277 : Round 277 :=
  round_of_run rfl round277_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 278 items, with the next item in the line. -/
def start_278 : Level := feedIn (canon 278)

checkpoints round278 := roundSchedule from start_278

theorem round_278 : Round 278 :=
  round_of_run rfl round278_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 279 items, with the next item in the line. -/
def start_279 : Level := feedIn (canon 279)

checkpoints round279 := roundSchedule from start_279

theorem round_279 : Round 279 :=
  round_of_run rfl round279_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 280 items, with the next item in the line. -/
def start_280 : Level := feedIn (canon 280)

checkpoints round280 := roundSchedule from start_280

theorem round_280 : Round 280 :=
  round_of_run rfl round280_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 281 items, with the next item in the line. -/
def start_281 : Level := feedIn (canon 281)

checkpoints round281 := roundSchedule from start_281

theorem round_281 : Round 281 :=
  round_of_run rfl round281_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 282 items, with the next item in the line. -/
def start_282 : Level := feedIn (canon 282)

checkpoints round282 := roundSchedule from start_282

theorem round_282 : Round 282 :=
  round_of_run rfl round282_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 283 items, with the next item in the line. -/
def start_283 : Level := feedIn (canon 283)

checkpoints round283 := roundSchedule from start_283

theorem round_283 : Round 283 :=
  round_of_run rfl round283_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 284 items, with the next item in the line. -/
def start_284 : Level := feedIn (canon 284)

checkpoints round284 := roundSchedule from start_284

theorem round_284 : Round 284 :=
  round_of_run rfl round284_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 285 items, with the next item in the line. -/
def start_285 : Level := feedIn (canon 285)

checkpoints round285 := roundSchedule from start_285

theorem round_285 : Round 285 :=
  round_of_run rfl round285_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 286 items, with the next item in the line. -/
def start_286 : Level := feedIn (canon 286)

checkpoints round286 := roundSchedule from start_286

theorem round_286 : Round 286 :=
  round_of_run rfl round286_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 287 items, with the next item in the line. -/
def start_287 : Level := feedIn (canon 287)

checkpoints round287 := roundSchedule from start_287

theorem round_287 : Round 287 :=
  round_of_run rfl round287_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 288 items, with the next item in the line. -/
def start_288 : Level := feedIn (canon 288)

checkpoints round288 := roundSchedule from start_288

theorem round_288 : Round 288 :=
  round_of_run rfl round288_run (by circuit_decide) (by circuit_decide)

theorem rounds_273 (n : ℕ) (h1 : 273 ≤ n) (h2 : n < 289) : Round n := by
  interval_cases n
  exacts [
    round_273, round_274, round_275, round_276, round_277, round_278, round_279, round_280,
    round_281, round_282, round_283, round_284, round_285, round_286, round_287, round_288]

assert_standard_axioms rounds_273

end Redstone.Exhaustive.ItemSorter
