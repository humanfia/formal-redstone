import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `225 ≤ n < 241` (`rounds_225`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 225 items, with the next item in the line. -/
def start_225 : Level := feedIn (canon 225)

checkpoints round225 := roundSchedule from start_225

theorem round_225 : Round 225 :=
  round_of_run rfl round225_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 226 items, with the next item in the line. -/
def start_226 : Level := feedIn (canon 226)

checkpoints round226 := roundSchedule from start_226

theorem round_226 : Round 226 :=
  round_of_run rfl round226_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 227 items, with the next item in the line. -/
def start_227 : Level := feedIn (canon 227)

checkpoints round227 := roundSchedule from start_227

theorem round_227 : Round 227 :=
  round_of_run rfl round227_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 228 items, with the next item in the line. -/
def start_228 : Level := feedIn (canon 228)

checkpoints round228 := roundSchedule from start_228

theorem round_228 : Round 228 :=
  round_of_run rfl round228_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 229 items, with the next item in the line. -/
def start_229 : Level := feedIn (canon 229)

checkpoints round229 := roundSchedule from start_229

theorem round_229 : Round 229 :=
  round_of_run rfl round229_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 230 items, with the next item in the line. -/
def start_230 : Level := feedIn (canon 230)

checkpoints round230 := roundSchedule from start_230

theorem round_230 : Round 230 :=
  round_of_run rfl round230_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 231 items, with the next item in the line. -/
def start_231 : Level := feedIn (canon 231)

checkpoints round231 := roundSchedule from start_231

theorem round_231 : Round 231 :=
  round_of_run rfl round231_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 232 items, with the next item in the line. -/
def start_232 : Level := feedIn (canon 232)

checkpoints round232 := roundSchedule from start_232

theorem round_232 : Round 232 :=
  round_of_run rfl round232_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 233 items, with the next item in the line. -/
def start_233 : Level := feedIn (canon 233)

checkpoints round233 := roundSchedule from start_233

theorem round_233 : Round 233 :=
  round_of_run rfl round233_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 234 items, with the next item in the line. -/
def start_234 : Level := feedIn (canon 234)

checkpoints round234 := roundSchedule from start_234

theorem round_234 : Round 234 :=
  round_of_run rfl round234_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 235 items, with the next item in the line. -/
def start_235 : Level := feedIn (canon 235)

checkpoints round235 := roundSchedule from start_235

theorem round_235 : Round 235 :=
  round_of_run rfl round235_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 236 items, with the next item in the line. -/
def start_236 : Level := feedIn (canon 236)

checkpoints round236 := roundSchedule from start_236

theorem round_236 : Round 236 :=
  round_of_run rfl round236_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 237 items, with the next item in the line. -/
def start_237 : Level := feedIn (canon 237)

checkpoints round237 := roundSchedule from start_237

theorem round_237 : Round 237 :=
  round_of_run rfl round237_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 238 items, with the next item in the line. -/
def start_238 : Level := feedIn (canon 238)

checkpoints round238 := roundSchedule from start_238

theorem round_238 : Round 238 :=
  round_of_run rfl round238_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 239 items, with the next item in the line. -/
def start_239 : Level := feedIn (canon 239)

checkpoints round239 := roundSchedule from start_239

theorem round_239 : Round 239 :=
  round_of_run rfl round239_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 240 items, with the next item in the line. -/
def start_240 : Level := feedIn (canon 240)

checkpoints round240 := roundSchedule from start_240

theorem round_240 : Round 240 :=
  round_of_run rfl round240_run (by circuit_decide) (by circuit_decide)

theorem rounds_225 (n : ℕ) (h1 : 225 ≤ n) (h2 : n < 241) : Round n := by
  interval_cases n
  exacts [
    round_225, round_226, round_227, round_228, round_229, round_230, round_231, round_232,
    round_233, round_234, round_235, round_236, round_237, round_238, round_239, round_240]

assert_standard_axioms rounds_225

end Redstone.Exhaustive.ItemSorter
