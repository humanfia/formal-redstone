import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `241 ≤ n < 257` (`rounds_241`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 241 items, with the next item in the line. -/
def start_241 : Level := feedIn (canon 241)

checkpoints round241 := roundSchedule from start_241

theorem round_241 : Round 241 :=
  round_of_run rfl round241_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 242 items, with the next item in the line. -/
def start_242 : Level := feedIn (canon 242)

checkpoints round242 := roundSchedule from start_242

theorem round_242 : Round 242 :=
  round_of_run rfl round242_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 243 items, with the next item in the line. -/
def start_243 : Level := feedIn (canon 243)

checkpoints round243 := roundSchedule from start_243

theorem round_243 : Round 243 :=
  round_of_run rfl round243_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 244 items, with the next item in the line. -/
def start_244 : Level := feedIn (canon 244)

checkpoints round244 := roundSchedule from start_244

theorem round_244 : Round 244 :=
  round_of_run rfl round244_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 245 items, with the next item in the line. -/
def start_245 : Level := feedIn (canon 245)

checkpoints round245 := roundSchedule from start_245

theorem round_245 : Round 245 :=
  round_of_run rfl round245_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 246 items, with the next item in the line. -/
def start_246 : Level := feedIn (canon 246)

checkpoints round246 := roundSchedule from start_246

theorem round_246 : Round 246 :=
  round_of_run rfl round246_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 247 items, with the next item in the line. -/
def start_247 : Level := feedIn (canon 247)

checkpoints round247 := roundSchedule from start_247

theorem round_247 : Round 247 :=
  round_of_run rfl round247_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 248 items, with the next item in the line. -/
def start_248 : Level := feedIn (canon 248)

checkpoints round248 := roundSchedule from start_248

theorem round_248 : Round 248 :=
  round_of_run rfl round248_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 249 items, with the next item in the line. -/
def start_249 : Level := feedIn (canon 249)

checkpoints round249 := roundSchedule from start_249

theorem round_249 : Round 249 :=
  round_of_run rfl round249_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 250 items, with the next item in the line. -/
def start_250 : Level := feedIn (canon 250)

checkpoints round250 := roundSchedule from start_250

theorem round_250 : Round 250 :=
  round_of_run rfl round250_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 251 items, with the next item in the line. -/
def start_251 : Level := feedIn (canon 251)

checkpoints round251 := roundSchedule from start_251

theorem round_251 : Round 251 :=
  round_of_run rfl round251_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 252 items, with the next item in the line. -/
def start_252 : Level := feedIn (canon 252)

checkpoints round252 := roundSchedule from start_252

theorem round_252 : Round 252 :=
  round_of_run rfl round252_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 253 items, with the next item in the line. -/
def start_253 : Level := feedIn (canon 253)

checkpoints round253 := roundSchedule from start_253

theorem round_253 : Round 253 :=
  round_of_run rfl round253_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 254 items, with the next item in the line. -/
def start_254 : Level := feedIn (canon 254)

checkpoints round254 := roundSchedule from start_254

theorem round_254 : Round 254 :=
  round_of_run rfl round254_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 255 items, with the next item in the line. -/
def start_255 : Level := feedIn (canon 255)

checkpoints round255 := roundSchedule from start_255

theorem round_255 : Round 255 :=
  round_of_run rfl round255_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 256 items, with the next item in the line. -/
def start_256 : Level := feedIn (canon 256)

checkpoints round256 := roundSchedule from start_256

theorem round_256 : Round 256 :=
  round_of_run rfl round256_run (by circuit_decide) (by circuit_decide)

theorem rounds_241 (n : ℕ) (h1 : 241 ≤ n) (h2 : n < 257) : Round n := by
  interval_cases n
  exacts [
    round_241, round_242, round_243, round_244, round_245, round_246, round_247, round_248,
    round_249, round_250, round_251, round_252, round_253, round_254, round_255, round_256]

assert_standard_axioms rounds_241

end Redstone.Exhaustive.ItemSorter
