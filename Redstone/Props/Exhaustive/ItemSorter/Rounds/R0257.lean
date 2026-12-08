import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `257 ≤ n < 273` (`rounds_257`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 257 items, with the next item in the line. -/
def start_257 : Level := feedIn (canon 257)

checkpoints round257 := roundSchedule from start_257

theorem round_257 : Round 257 :=
  round_of_run rfl round257_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 258 items, with the next item in the line. -/
def start_258 : Level := feedIn (canon 258)

checkpoints round258 := roundSchedule from start_258

theorem round_258 : Round 258 :=
  round_of_run rfl round258_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 259 items, with the next item in the line. -/
def start_259 : Level := feedIn (canon 259)

checkpoints round259 := roundSchedule from start_259

theorem round_259 : Round 259 :=
  round_of_run rfl round259_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 260 items, with the next item in the line. -/
def start_260 : Level := feedIn (canon 260)

checkpoints round260 := roundSchedule from start_260

theorem round_260 : Round 260 :=
  round_of_run rfl round260_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 261 items, with the next item in the line. -/
def start_261 : Level := feedIn (canon 261)

checkpoints round261 := roundSchedule from start_261

theorem round_261 : Round 261 :=
  round_of_run rfl round261_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 262 items, with the next item in the line. -/
def start_262 : Level := feedIn (canon 262)

checkpoints round262 := roundSchedule from start_262

theorem round_262 : Round 262 :=
  round_of_run rfl round262_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 263 items, with the next item in the line. -/
def start_263 : Level := feedIn (canon 263)

checkpoints round263 := roundSchedule from start_263

theorem round_263 : Round 263 :=
  round_of_run rfl round263_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 264 items, with the next item in the line. -/
def start_264 : Level := feedIn (canon 264)

checkpoints round264 := roundSchedule from start_264

theorem round_264 : Round 264 :=
  round_of_run rfl round264_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 265 items, with the next item in the line. -/
def start_265 : Level := feedIn (canon 265)

checkpoints round265 := roundSchedule from start_265

theorem round_265 : Round 265 :=
  round_of_run rfl round265_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 266 items, with the next item in the line. -/
def start_266 : Level := feedIn (canon 266)

checkpoints round266 := roundSchedule from start_266

theorem round_266 : Round 266 :=
  round_of_run rfl round266_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 267 items, with the next item in the line. -/
def start_267 : Level := feedIn (canon 267)

checkpoints round267 := roundSchedule from start_267

theorem round_267 : Round 267 :=
  round_of_run rfl round267_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 268 items, with the next item in the line. -/
def start_268 : Level := feedIn (canon 268)

checkpoints round268 := roundSchedule from start_268

theorem round_268 : Round 268 :=
  round_of_run rfl round268_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 269 items, with the next item in the line. -/
def start_269 : Level := feedIn (canon 269)

checkpoints round269 := roundSchedule from start_269

theorem round_269 : Round 269 :=
  round_of_run rfl round269_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 270 items, with the next item in the line. -/
def start_270 : Level := feedIn (canon 270)

checkpoints round270 := roundSchedule from start_270

theorem round_270 : Round 270 :=
  round_of_run rfl round270_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 271 items, with the next item in the line. -/
def start_271 : Level := feedIn (canon 271)

checkpoints round271 := roundSchedule from start_271

theorem round_271 : Round 271 :=
  round_of_run rfl round271_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 272 items, with the next item in the line. -/
def start_272 : Level := feedIn (canon 272)

checkpoints round272 := roundSchedule from start_272

theorem round_272 : Round 272 :=
  round_of_run rfl round272_run (by circuit_decide) (by circuit_decide)

theorem rounds_257 (n : ℕ) (h1 : 257 ≤ n) (h2 : n < 273) : Round n := by
  interval_cases n
  exacts [
    round_257, round_258, round_259, round_260, round_261, round_262, round_263, round_264,
    round_265, round_266, round_267, round_268, round_269, round_270, round_271, round_272]

assert_standard_axioms rounds_257

end Redstone.Exhaustive.ItemSorter
