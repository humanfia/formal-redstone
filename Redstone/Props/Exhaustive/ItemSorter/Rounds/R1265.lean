import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1265 ≤ n < 1281` (`rounds_1265`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1265 items, with the next item in the line. -/
def start_1265 : Level := feedIn (canon 1265)

checkpoints round1265 := roundSchedule from start_1265

theorem round_1265 : Round 1265 :=
  round_of_run rfl round1265_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1266 items, with the next item in the line. -/
def start_1266 : Level := feedIn (canon 1266)

checkpoints round1266 := roundSchedule from start_1266

theorem round_1266 : Round 1266 :=
  round_of_run rfl round1266_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1267 items, with the next item in the line. -/
def start_1267 : Level := feedIn (canon 1267)

checkpoints round1267 := roundSchedule from start_1267

theorem round_1267 : Round 1267 :=
  round_of_run rfl round1267_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1268 items, with the next item in the line. -/
def start_1268 : Level := feedIn (canon 1268)

checkpoints round1268 := roundSchedule from start_1268

theorem round_1268 : Round 1268 :=
  round_of_run rfl round1268_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1269 items, with the next item in the line. -/
def start_1269 : Level := feedIn (canon 1269)

checkpoints round1269 := roundSchedule from start_1269

theorem round_1269 : Round 1269 :=
  round_of_run rfl round1269_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1270 items, with the next item in the line. -/
def start_1270 : Level := feedIn (canon 1270)

checkpoints round1270 := roundSchedule from start_1270

theorem round_1270 : Round 1270 :=
  round_of_run rfl round1270_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1271 items, with the next item in the line. -/
def start_1271 : Level := feedIn (canon 1271)

checkpoints round1271 := roundSchedule from start_1271

theorem round_1271 : Round 1271 :=
  round_of_run rfl round1271_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1272 items, with the next item in the line. -/
def start_1272 : Level := feedIn (canon 1272)

checkpoints round1272 := roundSchedule from start_1272

theorem round_1272 : Round 1272 :=
  round_of_run rfl round1272_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1273 items, with the next item in the line. -/
def start_1273 : Level := feedIn (canon 1273)

checkpoints round1273 := roundSchedule from start_1273

theorem round_1273 : Round 1273 :=
  round_of_run rfl round1273_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1274 items, with the next item in the line. -/
def start_1274 : Level := feedIn (canon 1274)

checkpoints round1274 := roundSchedule from start_1274

theorem round_1274 : Round 1274 :=
  round_of_run rfl round1274_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1275 items, with the next item in the line. -/
def start_1275 : Level := feedIn (canon 1275)

checkpoints round1275 := roundSchedule from start_1275

theorem round_1275 : Round 1275 :=
  round_of_run rfl round1275_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1276 items, with the next item in the line. -/
def start_1276 : Level := feedIn (canon 1276)

checkpoints round1276 := roundSchedule from start_1276

theorem round_1276 : Round 1276 :=
  round_of_run rfl round1276_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1277 items, with the next item in the line. -/
def start_1277 : Level := feedIn (canon 1277)

checkpoints round1277 := roundSchedule from start_1277

theorem round_1277 : Round 1277 :=
  round_of_run rfl round1277_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1278 items, with the next item in the line. -/
def start_1278 : Level := feedIn (canon 1278)

checkpoints round1278 := roundSchedule from start_1278

theorem round_1278 : Round 1278 :=
  round_of_run rfl round1278_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1279 items, with the next item in the line. -/
def start_1279 : Level := feedIn (canon 1279)

checkpoints round1279 := roundSchedule from start_1279

theorem round_1279 : Round 1279 :=
  round_of_run rfl round1279_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1280 items, with the next item in the line. -/
def start_1280 : Level := feedIn (canon 1280)

checkpoints round1280 := roundSchedule from start_1280

theorem round_1280 : Round 1280 :=
  round_of_run rfl round1280_run (by circuit_decide) (by circuit_decide)

theorem rounds_1265 (n : ℕ) (h1 : 1265 ≤ n) (h2 : n < 1281) : Round n := by
  interval_cases n
  exacts [
    round_1265, round_1266, round_1267, round_1268, round_1269, round_1270, round_1271, round_1272,
    round_1273, round_1274, round_1275, round_1276, round_1277, round_1278, round_1279, round_1280]

assert_standard_axioms rounds_1265

end Redstone.Exhaustive.ItemSorter
