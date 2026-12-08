import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1201 ≤ n < 1217` (`rounds_1201`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1201 items, with the next item in the line. -/
def start_1201 : Level := feedIn (canon 1201)

checkpoints round1201 := roundSchedule from start_1201

theorem round_1201 : Round 1201 :=
  round_of_run rfl round1201_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1202 items, with the next item in the line. -/
def start_1202 : Level := feedIn (canon 1202)

checkpoints round1202 := roundSchedule from start_1202

theorem round_1202 : Round 1202 :=
  round_of_run rfl round1202_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1203 items, with the next item in the line. -/
def start_1203 : Level := feedIn (canon 1203)

checkpoints round1203 := roundSchedule from start_1203

theorem round_1203 : Round 1203 :=
  round_of_run rfl round1203_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1204 items, with the next item in the line. -/
def start_1204 : Level := feedIn (canon 1204)

checkpoints round1204 := roundSchedule from start_1204

theorem round_1204 : Round 1204 :=
  round_of_run rfl round1204_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1205 items, with the next item in the line. -/
def start_1205 : Level := feedIn (canon 1205)

checkpoints round1205 := roundSchedule from start_1205

theorem round_1205 : Round 1205 :=
  round_of_run rfl round1205_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1206 items, with the next item in the line. -/
def start_1206 : Level := feedIn (canon 1206)

checkpoints round1206 := roundSchedule from start_1206

theorem round_1206 : Round 1206 :=
  round_of_run rfl round1206_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1207 items, with the next item in the line. -/
def start_1207 : Level := feedIn (canon 1207)

checkpoints round1207 := roundSchedule from start_1207

theorem round_1207 : Round 1207 :=
  round_of_run rfl round1207_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1208 items, with the next item in the line. -/
def start_1208 : Level := feedIn (canon 1208)

checkpoints round1208 := roundSchedule from start_1208

theorem round_1208 : Round 1208 :=
  round_of_run rfl round1208_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1209 items, with the next item in the line. -/
def start_1209 : Level := feedIn (canon 1209)

checkpoints round1209 := roundSchedule from start_1209

theorem round_1209 : Round 1209 :=
  round_of_run rfl round1209_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1210 items, with the next item in the line. -/
def start_1210 : Level := feedIn (canon 1210)

checkpoints round1210 := roundSchedule from start_1210

theorem round_1210 : Round 1210 :=
  round_of_run rfl round1210_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1211 items, with the next item in the line. -/
def start_1211 : Level := feedIn (canon 1211)

checkpoints round1211 := roundSchedule from start_1211

theorem round_1211 : Round 1211 :=
  round_of_run rfl round1211_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1212 items, with the next item in the line. -/
def start_1212 : Level := feedIn (canon 1212)

checkpoints round1212 := roundSchedule from start_1212

theorem round_1212 : Round 1212 :=
  round_of_run rfl round1212_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1213 items, with the next item in the line. -/
def start_1213 : Level := feedIn (canon 1213)

checkpoints round1213 := roundSchedule from start_1213

theorem round_1213 : Round 1213 :=
  round_of_run rfl round1213_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1214 items, with the next item in the line. -/
def start_1214 : Level := feedIn (canon 1214)

checkpoints round1214 := roundSchedule from start_1214

theorem round_1214 : Round 1214 :=
  round_of_run rfl round1214_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1215 items, with the next item in the line. -/
def start_1215 : Level := feedIn (canon 1215)

checkpoints round1215 := roundSchedule from start_1215

theorem round_1215 : Round 1215 :=
  round_of_run rfl round1215_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1216 items, with the next item in the line. -/
def start_1216 : Level := feedIn (canon 1216)

checkpoints round1216 := roundSchedule from start_1216

theorem round_1216 : Round 1216 :=
  round_of_run rfl round1216_run (by circuit_decide) (by circuit_decide)

theorem rounds_1201 (n : ℕ) (h1 : 1201 ≤ n) (h2 : n < 1217) : Round n := by
  interval_cases n
  exacts [
    round_1201, round_1202, round_1203, round_1204, round_1205, round_1206, round_1207, round_1208,
    round_1209, round_1210, round_1211, round_1212, round_1213, round_1214, round_1215, round_1216]

assert_standard_axioms rounds_1201

end Redstone.Exhaustive.ItemSorter
