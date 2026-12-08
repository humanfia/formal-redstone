import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `161 ≤ n < 177` (`rounds_161`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 161 items, with the next item in the line. -/
def start_161 : Level := feedIn (canon 161)

checkpoints round161 := roundSchedule from start_161

theorem round_161 : Round 161 :=
  round_of_run rfl round161_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 162 items, with the next item in the line. -/
def start_162 : Level := feedIn (canon 162)

checkpoints round162 := roundSchedule from start_162

theorem round_162 : Round 162 :=
  round_of_run rfl round162_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 163 items, with the next item in the line. -/
def start_163 : Level := feedIn (canon 163)

checkpoints round163 := roundSchedule from start_163

theorem round_163 : Round 163 :=
  round_of_run rfl round163_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 164 items, with the next item in the line. -/
def start_164 : Level := feedIn (canon 164)

checkpoints round164 := roundSchedule from start_164

theorem round_164 : Round 164 :=
  round_of_run rfl round164_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 165 items, with the next item in the line. -/
def start_165 : Level := feedIn (canon 165)

checkpoints round165 := roundSchedule from start_165

theorem round_165 : Round 165 :=
  round_of_run rfl round165_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 166 items, with the next item in the line. -/
def start_166 : Level := feedIn (canon 166)

checkpoints round166 := roundSchedule from start_166

theorem round_166 : Round 166 :=
  round_of_run rfl round166_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 167 items, with the next item in the line. -/
def start_167 : Level := feedIn (canon 167)

checkpoints round167 := roundSchedule from start_167

theorem round_167 : Round 167 :=
  round_of_run rfl round167_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 168 items, with the next item in the line. -/
def start_168 : Level := feedIn (canon 168)

checkpoints round168 := roundSchedule from start_168

theorem round_168 : Round 168 :=
  round_of_run rfl round168_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 169 items, with the next item in the line. -/
def start_169 : Level := feedIn (canon 169)

checkpoints round169 := roundSchedule from start_169

theorem round_169 : Round 169 :=
  round_of_run rfl round169_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 170 items, with the next item in the line. -/
def start_170 : Level := feedIn (canon 170)

checkpoints round170 := roundSchedule from start_170

theorem round_170 : Round 170 :=
  round_of_run rfl round170_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 171 items, with the next item in the line. -/
def start_171 : Level := feedIn (canon 171)

checkpoints round171 := roundSchedule from start_171

theorem round_171 : Round 171 :=
  round_of_run rfl round171_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 172 items, with the next item in the line. -/
def start_172 : Level := feedIn (canon 172)

checkpoints round172 := roundSchedule from start_172

theorem round_172 : Round 172 :=
  round_of_run rfl round172_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 173 items, with the next item in the line. -/
def start_173 : Level := feedIn (canon 173)

checkpoints round173 := roundSchedule from start_173

theorem round_173 : Round 173 :=
  round_of_run rfl round173_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 174 items, with the next item in the line. -/
def start_174 : Level := feedIn (canon 174)

checkpoints round174 := roundSchedule from start_174

theorem round_174 : Round 174 :=
  round_of_run rfl round174_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 175 items, with the next item in the line. -/
def start_175 : Level := feedIn (canon 175)

checkpoints round175 := roundSchedule from start_175

theorem round_175 : Round 175 :=
  round_of_run rfl round175_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 176 items, with the next item in the line. -/
def start_176 : Level := feedIn (canon 176)

checkpoints round176 := roundSchedule from start_176

theorem round_176 : Round 176 :=
  round_of_run rfl round176_run (by circuit_decide) (by circuit_decide)

theorem rounds_161 (n : ℕ) (h1 : 161 ≤ n) (h2 : n < 177) : Round n := by
  interval_cases n
  exacts [
    round_161, round_162, round_163, round_164, round_165, round_166, round_167, round_168,
    round_169, round_170, round_171, round_172, round_173, round_174, round_175, round_176]

assert_standard_axioms rounds_161

end Redstone.Exhaustive.ItemSorter
