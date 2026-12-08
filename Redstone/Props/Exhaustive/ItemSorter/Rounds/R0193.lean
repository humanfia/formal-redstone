import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `193 ≤ n < 209` (`rounds_193`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 193 items, with the next item in the line. -/
def start_193 : Level := feedIn (canon 193)

checkpoints round193 := roundSchedule from start_193

theorem round_193 : Round 193 :=
  round_of_run rfl round193_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 194 items, with the next item in the line. -/
def start_194 : Level := feedIn (canon 194)

checkpoints round194 := roundSchedule from start_194

theorem round_194 : Round 194 :=
  round_of_run rfl round194_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 195 items, with the next item in the line. -/
def start_195 : Level := feedIn (canon 195)

checkpoints round195 := roundSchedule from start_195

theorem round_195 : Round 195 :=
  round_of_run rfl round195_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 196 items, with the next item in the line. -/
def start_196 : Level := feedIn (canon 196)

checkpoints round196 := roundSchedule from start_196

theorem round_196 : Round 196 :=
  round_of_run rfl round196_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 197 items, with the next item in the line. -/
def start_197 : Level := feedIn (canon 197)

checkpoints round197 := roundSchedule from start_197

theorem round_197 : Round 197 :=
  round_of_run rfl round197_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 198 items, with the next item in the line. -/
def start_198 : Level := feedIn (canon 198)

checkpoints round198 := roundSchedule from start_198

theorem round_198 : Round 198 :=
  round_of_run rfl round198_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 199 items, with the next item in the line. -/
def start_199 : Level := feedIn (canon 199)

checkpoints round199 := roundSchedule from start_199

theorem round_199 : Round 199 :=
  round_of_run rfl round199_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 200 items, with the next item in the line. -/
def start_200 : Level := feedIn (canon 200)

checkpoints round200 := roundSchedule from start_200

theorem round_200 : Round 200 :=
  round_of_run rfl round200_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 201 items, with the next item in the line. -/
def start_201 : Level := feedIn (canon 201)

checkpoints round201 := roundSchedule from start_201

theorem round_201 : Round 201 :=
  round_of_run rfl round201_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 202 items, with the next item in the line. -/
def start_202 : Level := feedIn (canon 202)

checkpoints round202 := roundSchedule from start_202

theorem round_202 : Round 202 :=
  round_of_run rfl round202_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 203 items, with the next item in the line. -/
def start_203 : Level := feedIn (canon 203)

checkpoints round203 := roundSchedule from start_203

theorem round_203 : Round 203 :=
  round_of_run rfl round203_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 204 items, with the next item in the line. -/
def start_204 : Level := feedIn (canon 204)

checkpoints round204 := roundSchedule from start_204

theorem round_204 : Round 204 :=
  round_of_run rfl round204_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 205 items, with the next item in the line. -/
def start_205 : Level := feedIn (canon 205)

checkpoints round205 := roundSchedule from start_205

theorem round_205 : Round 205 :=
  round_of_run rfl round205_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 206 items, with the next item in the line. -/
def start_206 : Level := feedIn (canon 206)

checkpoints round206 := roundSchedule from start_206

theorem round_206 : Round 206 :=
  round_of_run rfl round206_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 207 items, with the next item in the line. -/
def start_207 : Level := feedIn (canon 207)

checkpoints round207 := roundSchedule from start_207

theorem round_207 : Round 207 :=
  round_of_run rfl round207_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 208 items, with the next item in the line. -/
def start_208 : Level := feedIn (canon 208)

checkpoints round208 := roundSchedule from start_208

theorem round_208 : Round 208 :=
  round_of_run rfl round208_run (by circuit_decide) (by circuit_decide)

theorem rounds_193 (n : ℕ) (h1 : 193 ≤ n) (h2 : n < 209) : Round n := by
  interval_cases n
  exacts [
    round_193, round_194, round_195, round_196, round_197, round_198, round_199, round_200,
    round_201, round_202, round_203, round_204, round_205, round_206, round_207, round_208]

assert_standard_axioms rounds_193

end Redstone.Exhaustive.ItemSorter
