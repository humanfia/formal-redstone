import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `177 ≤ n < 193` (`rounds_177`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 177 items, with the next item in the line. -/
def start_177 : Level := feedIn (canon 177)

checkpoints round177 := roundSchedule from start_177

theorem round_177 : Round 177 :=
  round_of_run rfl round177_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 178 items, with the next item in the line. -/
def start_178 : Level := feedIn (canon 178)

checkpoints round178 := roundSchedule from start_178

theorem round_178 : Round 178 :=
  round_of_run rfl round178_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 179 items, with the next item in the line. -/
def start_179 : Level := feedIn (canon 179)

checkpoints round179 := roundSchedule from start_179

theorem round_179 : Round 179 :=
  round_of_run rfl round179_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 180 items, with the next item in the line. -/
def start_180 : Level := feedIn (canon 180)

checkpoints round180 := roundSchedule from start_180

theorem round_180 : Round 180 :=
  round_of_run rfl round180_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 181 items, with the next item in the line. -/
def start_181 : Level := feedIn (canon 181)

checkpoints round181 := roundSchedule from start_181

theorem round_181 : Round 181 :=
  round_of_run rfl round181_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 182 items, with the next item in the line. -/
def start_182 : Level := feedIn (canon 182)

checkpoints round182 := roundSchedule from start_182

theorem round_182 : Round 182 :=
  round_of_run rfl round182_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 183 items, with the next item in the line. -/
def start_183 : Level := feedIn (canon 183)

checkpoints round183 := roundSchedule from start_183

theorem round_183 : Round 183 :=
  round_of_run rfl round183_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 184 items, with the next item in the line. -/
def start_184 : Level := feedIn (canon 184)

checkpoints round184 := roundSchedule from start_184

theorem round_184 : Round 184 :=
  round_of_run rfl round184_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 185 items, with the next item in the line. -/
def start_185 : Level := feedIn (canon 185)

checkpoints round185 := roundSchedule from start_185

theorem round_185 : Round 185 :=
  round_of_run rfl round185_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 186 items, with the next item in the line. -/
def start_186 : Level := feedIn (canon 186)

checkpoints round186 := roundSchedule from start_186

theorem round_186 : Round 186 :=
  round_of_run rfl round186_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 187 items, with the next item in the line. -/
def start_187 : Level := feedIn (canon 187)

checkpoints round187 := roundSchedule from start_187

theorem round_187 : Round 187 :=
  round_of_run rfl round187_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 188 items, with the next item in the line. -/
def start_188 : Level := feedIn (canon 188)

checkpoints round188 := roundSchedule from start_188

theorem round_188 : Round 188 :=
  round_of_run rfl round188_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 189 items, with the next item in the line. -/
def start_189 : Level := feedIn (canon 189)

checkpoints round189 := roundSchedule from start_189

theorem round_189 : Round 189 :=
  round_of_run rfl round189_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 190 items, with the next item in the line. -/
def start_190 : Level := feedIn (canon 190)

checkpoints round190 := roundSchedule from start_190

theorem round_190 : Round 190 :=
  round_of_run rfl round190_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 191 items, with the next item in the line. -/
def start_191 : Level := feedIn (canon 191)

checkpoints round191 := roundSchedule from start_191

theorem round_191 : Round 191 :=
  round_of_run rfl round191_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 192 items, with the next item in the line. -/
def start_192 : Level := feedIn (canon 192)

checkpoints round192 := roundSchedule from start_192

theorem round_192 : Round 192 :=
  round_of_run rfl round192_run (by circuit_decide) (by circuit_decide)

theorem rounds_177 (n : ℕ) (h1 : 177 ≤ n) (h2 : n < 193) : Round n := by
  interval_cases n
  exacts [
    round_177, round_178, round_179, round_180, round_181, round_182, round_183, round_184,
    round_185, round_186, round_187, round_188, round_189, round_190, round_191, round_192]

assert_standard_axioms rounds_177

end Redstone.Exhaustive.ItemSorter
