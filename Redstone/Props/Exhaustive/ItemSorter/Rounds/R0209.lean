import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `209 ≤ n < 225` (`rounds_209`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 209 items, with the next item in the line. -/
def start_209 : Level := feedIn (canon 209)

checkpoints round209 := roundSchedule from start_209

theorem round_209 : Round 209 :=
  round_of_run rfl round209_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 210 items, with the next item in the line. -/
def start_210 : Level := feedIn (canon 210)

checkpoints round210 := roundSchedule from start_210

theorem round_210 : Round 210 :=
  round_of_run rfl round210_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 211 items, with the next item in the line. -/
def start_211 : Level := feedIn (canon 211)

checkpoints round211 := roundSchedule from start_211

theorem round_211 : Round 211 :=
  round_of_run rfl round211_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 212 items, with the next item in the line. -/
def start_212 : Level := feedIn (canon 212)

checkpoints round212 := roundSchedule from start_212

theorem round_212 : Round 212 :=
  round_of_run rfl round212_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 213 items, with the next item in the line. -/
def start_213 : Level := feedIn (canon 213)

checkpoints round213 := roundSchedule from start_213

theorem round_213 : Round 213 :=
  round_of_run rfl round213_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 214 items, with the next item in the line. -/
def start_214 : Level := feedIn (canon 214)

checkpoints round214 := roundSchedule from start_214

theorem round_214 : Round 214 :=
  round_of_run rfl round214_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 215 items, with the next item in the line. -/
def start_215 : Level := feedIn (canon 215)

checkpoints round215 := roundSchedule from start_215

theorem round_215 : Round 215 :=
  round_of_run rfl round215_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 216 items, with the next item in the line. -/
def start_216 : Level := feedIn (canon 216)

checkpoints round216 := roundSchedule from start_216

theorem round_216 : Round 216 :=
  round_of_run rfl round216_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 217 items, with the next item in the line. -/
def start_217 : Level := feedIn (canon 217)

checkpoints round217 := roundSchedule from start_217

theorem round_217 : Round 217 :=
  round_of_run rfl round217_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 218 items, with the next item in the line. -/
def start_218 : Level := feedIn (canon 218)

checkpoints round218 := roundSchedule from start_218

theorem round_218 : Round 218 :=
  round_of_run rfl round218_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 219 items, with the next item in the line. -/
def start_219 : Level := feedIn (canon 219)

checkpoints round219 := roundSchedule from start_219

theorem round_219 : Round 219 :=
  round_of_run rfl round219_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 220 items, with the next item in the line. -/
def start_220 : Level := feedIn (canon 220)

checkpoints round220 := roundSchedule from start_220

theorem round_220 : Round 220 :=
  round_of_run rfl round220_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 221 items, with the next item in the line. -/
def start_221 : Level := feedIn (canon 221)

checkpoints round221 := roundSchedule from start_221

theorem round_221 : Round 221 :=
  round_of_run rfl round221_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 222 items, with the next item in the line. -/
def start_222 : Level := feedIn (canon 222)

checkpoints round222 := roundSchedule from start_222

theorem round_222 : Round 222 :=
  round_of_run rfl round222_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 223 items, with the next item in the line. -/
def start_223 : Level := feedIn (canon 223)

checkpoints round223 := roundSchedule from start_223

theorem round_223 : Round 223 :=
  round_of_run rfl round223_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 224 items, with the next item in the line. -/
def start_224 : Level := feedIn (canon 224)

checkpoints round224 := roundSchedule from start_224

theorem round_224 : Round 224 :=
  round_of_run rfl round224_run (by circuit_decide) (by circuit_decide)

theorem rounds_209 (n : ℕ) (h1 : 209 ≤ n) (h2 : n < 225) : Round n := by
  interval_cases n
  exacts [
    round_209, round_210, round_211, round_212, round_213, round_214, round_215, round_216,
    round_217, round_218, round_219, round_220, round_221, round_222, round_223, round_224]

assert_standard_axioms rounds_209

end Redstone.Exhaustive.ItemSorter
