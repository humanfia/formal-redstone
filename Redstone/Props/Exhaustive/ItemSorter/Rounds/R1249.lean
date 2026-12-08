import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1249 ≤ n < 1265` (`rounds_1249`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1249 items, with the next item in the line. -/
def start_1249 : Level := feedIn (canon 1249)

checkpoints round1249 := roundSchedule from start_1249

theorem round_1249 : Round 1249 :=
  round_of_run rfl round1249_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1250 items, with the next item in the line. -/
def start_1250 : Level := feedIn (canon 1250)

checkpoints round1250 := roundSchedule from start_1250

theorem round_1250 : Round 1250 :=
  round_of_run rfl round1250_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1251 items, with the next item in the line. -/
def start_1251 : Level := feedIn (canon 1251)

checkpoints round1251 := roundSchedule from start_1251

theorem round_1251 : Round 1251 :=
  round_of_run rfl round1251_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1252 items, with the next item in the line. -/
def start_1252 : Level := feedIn (canon 1252)

checkpoints round1252 := roundSchedule from start_1252

theorem round_1252 : Round 1252 :=
  round_of_run rfl round1252_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1253 items, with the next item in the line. -/
def start_1253 : Level := feedIn (canon 1253)

checkpoints round1253 := roundSchedule from start_1253

theorem round_1253 : Round 1253 :=
  round_of_run rfl round1253_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1254 items, with the next item in the line. -/
def start_1254 : Level := feedIn (canon 1254)

checkpoints round1254 := roundSchedule from start_1254

theorem round_1254 : Round 1254 :=
  round_of_run rfl round1254_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1255 items, with the next item in the line. -/
def start_1255 : Level := feedIn (canon 1255)

checkpoints round1255 := roundSchedule from start_1255

theorem round_1255 : Round 1255 :=
  round_of_run rfl round1255_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1256 items, with the next item in the line. -/
def start_1256 : Level := feedIn (canon 1256)

checkpoints round1256 := roundSchedule from start_1256

theorem round_1256 : Round 1256 :=
  round_of_run rfl round1256_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1257 items, with the next item in the line. -/
def start_1257 : Level := feedIn (canon 1257)

checkpoints round1257 := roundSchedule from start_1257

theorem round_1257 : Round 1257 :=
  round_of_run rfl round1257_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1258 items, with the next item in the line. -/
def start_1258 : Level := feedIn (canon 1258)

checkpoints round1258 := roundSchedule from start_1258

theorem round_1258 : Round 1258 :=
  round_of_run rfl round1258_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1259 items, with the next item in the line. -/
def start_1259 : Level := feedIn (canon 1259)

checkpoints round1259 := roundSchedule from start_1259

theorem round_1259 : Round 1259 :=
  round_of_run rfl round1259_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1260 items, with the next item in the line. -/
def start_1260 : Level := feedIn (canon 1260)

checkpoints round1260 := roundSchedule from start_1260

theorem round_1260 : Round 1260 :=
  round_of_run rfl round1260_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1261 items, with the next item in the line. -/
def start_1261 : Level := feedIn (canon 1261)

checkpoints round1261 := roundSchedule from start_1261

theorem round_1261 : Round 1261 :=
  round_of_run rfl round1261_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1262 items, with the next item in the line. -/
def start_1262 : Level := feedIn (canon 1262)

checkpoints round1262 := roundSchedule from start_1262

theorem round_1262 : Round 1262 :=
  round_of_run rfl round1262_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1263 items, with the next item in the line. -/
def start_1263 : Level := feedIn (canon 1263)

checkpoints round1263 := roundSchedule from start_1263

theorem round_1263 : Round 1263 :=
  round_of_run rfl round1263_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1264 items, with the next item in the line. -/
def start_1264 : Level := feedIn (canon 1264)

checkpoints round1264 := roundSchedule from start_1264

theorem round_1264 : Round 1264 :=
  round_of_run rfl round1264_run (by circuit_decide) (by circuit_decide)

theorem rounds_1249 (n : ℕ) (h1 : 1249 ≤ n) (h2 : n < 1265) : Round n := by
  interval_cases n
  exacts [
    round_1249, round_1250, round_1251, round_1252, round_1253, round_1254, round_1255, round_1256,
    round_1257, round_1258, round_1259, round_1260, round_1261, round_1262, round_1263, round_1264]

assert_standard_axioms rounds_1249

end Redstone.Exhaustive.ItemSorter
