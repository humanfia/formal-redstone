import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `289 ≤ n < 305` (`rounds_289`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 289 items, with the next item in the line. -/
def start_289 : Level := feedIn (canon 289)

checkpoints round289 := roundSchedule from start_289

theorem round_289 : Round 289 :=
  round_of_run rfl round289_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 290 items, with the next item in the line. -/
def start_290 : Level := feedIn (canon 290)

checkpoints round290 := roundSchedule from start_290

theorem round_290 : Round 290 :=
  round_of_run rfl round290_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 291 items, with the next item in the line. -/
def start_291 : Level := feedIn (canon 291)

checkpoints round291 := roundSchedule from start_291

theorem round_291 : Round 291 :=
  round_of_run rfl round291_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 292 items, with the next item in the line. -/
def start_292 : Level := feedIn (canon 292)

checkpoints round292 := roundSchedule from start_292

theorem round_292 : Round 292 :=
  round_of_run rfl round292_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 293 items, with the next item in the line. -/
def start_293 : Level := feedIn (canon 293)

checkpoints round293 := roundSchedule from start_293

theorem round_293 : Round 293 :=
  round_of_run rfl round293_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 294 items, with the next item in the line. -/
def start_294 : Level := feedIn (canon 294)

checkpoints round294 := roundSchedule from start_294

theorem round_294 : Round 294 :=
  round_of_run rfl round294_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 295 items, with the next item in the line. -/
def start_295 : Level := feedIn (canon 295)

checkpoints round295 := roundSchedule from start_295

theorem round_295 : Round 295 :=
  round_of_run rfl round295_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 296 items, with the next item in the line. -/
def start_296 : Level := feedIn (canon 296)

checkpoints round296 := roundSchedule from start_296

theorem round_296 : Round 296 :=
  round_of_run rfl round296_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 297 items, with the next item in the line. -/
def start_297 : Level := feedIn (canon 297)

checkpoints round297 := roundSchedule from start_297

theorem round_297 : Round 297 :=
  round_of_run rfl round297_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 298 items, with the next item in the line. -/
def start_298 : Level := feedIn (canon 298)

checkpoints round298 := roundSchedule from start_298

theorem round_298 : Round 298 :=
  round_of_run rfl round298_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 299 items, with the next item in the line. -/
def start_299 : Level := feedIn (canon 299)

checkpoints round299 := roundSchedule from start_299

theorem round_299 : Round 299 :=
  round_of_run rfl round299_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 300 items, with the next item in the line. -/
def start_300 : Level := feedIn (canon 300)

checkpoints round300 := roundSchedule from start_300

theorem round_300 : Round 300 :=
  round_of_run rfl round300_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 301 items, with the next item in the line. -/
def start_301 : Level := feedIn (canon 301)

checkpoints round301 := roundSchedule from start_301

theorem round_301 : Round 301 :=
  round_of_run rfl round301_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 302 items, with the next item in the line. -/
def start_302 : Level := feedIn (canon 302)

checkpoints round302 := roundSchedule from start_302

theorem round_302 : Round 302 :=
  round_of_run rfl round302_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 303 items, with the next item in the line. -/
def start_303 : Level := feedIn (canon 303)

checkpoints round303 := roundSchedule from start_303

theorem round_303 : Round 303 :=
  round_of_run rfl round303_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 304 items, with the next item in the line. -/
def start_304 : Level := feedIn (canon 304)

checkpoints round304 := roundSchedule from start_304

theorem round_304 : Round 304 :=
  round_of_run rfl round304_run (by circuit_decide) (by circuit_decide)

theorem rounds_289 (n : ℕ) (h1 : 289 ≤ n) (h2 : n < 305) : Round n := by
  interval_cases n
  exacts [
    round_289, round_290, round_291, round_292, round_293, round_294, round_295, round_296,
    round_297, round_298, round_299, round_300, round_301, round_302, round_303, round_304]

assert_standard_axioms rounds_289

end Redstone.Exhaustive.ItemSorter
