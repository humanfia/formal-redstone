import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `305 ≤ n < 321` (`rounds_305`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 305 items, with the next item in the line. -/
def start_305 : Level := feedIn (canon 305)

checkpoints round305 := roundSchedule from start_305

theorem round_305 : Round 305 :=
  round_of_run rfl round305_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 306 items, with the next item in the line. -/
def start_306 : Level := feedIn (canon 306)

checkpoints round306 := roundSchedule from start_306

theorem round_306 : Round 306 :=
  round_of_run rfl round306_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 307 items, with the next item in the line. -/
def start_307 : Level := feedIn (canon 307)

checkpoints round307 := roundSchedule from start_307

theorem round_307 : Round 307 :=
  round_of_run rfl round307_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 308 items, with the next item in the line. -/
def start_308 : Level := feedIn (canon 308)

checkpoints round308 := roundSchedule from start_308

theorem round_308 : Round 308 :=
  round_of_run rfl round308_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 309 items, with the next item in the line. -/
def start_309 : Level := feedIn (canon 309)

checkpoints round309 := roundSchedule from start_309

theorem round_309 : Round 309 :=
  round_of_run rfl round309_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 310 items, with the next item in the line. -/
def start_310 : Level := feedIn (canon 310)

checkpoints round310 := roundSchedule from start_310

theorem round_310 : Round 310 :=
  round_of_run rfl round310_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 311 items, with the next item in the line. -/
def start_311 : Level := feedIn (canon 311)

checkpoints round311 := roundSchedule from start_311

theorem round_311 : Round 311 :=
  round_of_run rfl round311_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 312 items, with the next item in the line. -/
def start_312 : Level := feedIn (canon 312)

checkpoints round312 := roundSchedule from start_312

theorem round_312 : Round 312 :=
  round_of_run rfl round312_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 313 items, with the next item in the line. -/
def start_313 : Level := feedIn (canon 313)

checkpoints round313 := roundSchedule from start_313

theorem round_313 : Round 313 :=
  round_of_run rfl round313_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 314 items, with the next item in the line. -/
def start_314 : Level := feedIn (canon 314)

checkpoints round314 := roundSchedule from start_314

theorem round_314 : Round 314 :=
  round_of_run rfl round314_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 315 items, with the next item in the line. -/
def start_315 : Level := feedIn (canon 315)

checkpoints round315 := roundSchedule from start_315

theorem round_315 : Round 315 :=
  round_of_run rfl round315_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 316 items, with the next item in the line. -/
def start_316 : Level := feedIn (canon 316)

checkpoints round316 := roundSchedule from start_316

theorem round_316 : Round 316 :=
  round_of_run rfl round316_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 317 items, with the next item in the line. -/
def start_317 : Level := feedIn (canon 317)

checkpoints round317 := roundSchedule from start_317

theorem round_317 : Round 317 :=
  round_of_run rfl round317_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 318 items, with the next item in the line. -/
def start_318 : Level := feedIn (canon 318)

checkpoints round318 := roundSchedule from start_318

theorem round_318 : Round 318 :=
  round_of_run rfl round318_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 319 items, with the next item in the line. -/
def start_319 : Level := feedIn (canon 319)

checkpoints round319 := roundSchedule from start_319

theorem round_319 : Round 319 :=
  round_of_run rfl round319_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 320 items, with the next item in the line. -/
def start_320 : Level := feedIn (canon 320)

checkpoints round320 := roundSchedule from start_320

theorem round_320 : Round 320 :=
  round_of_run rfl round320_run (by circuit_decide) (by circuit_decide)

theorem rounds_305 (n : ℕ) (h1 : 305 ≤ n) (h2 : n < 321) : Round n := by
  interval_cases n
  exacts [
    round_305, round_306, round_307, round_308, round_309, round_310, round_311, round_312,
    round_313, round_314, round_315, round_316, round_317, round_318, round_319, round_320]

assert_standard_axioms rounds_305

end Redstone.Exhaustive.ItemSorter
