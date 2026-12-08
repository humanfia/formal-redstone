import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `145 ≤ n < 161` (`rounds_145`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 145 items, with the next item in the line. -/
def start_145 : Level := feedIn (canon 145)

checkpoints round145 := roundSchedule from start_145

theorem round_145 : Round 145 :=
  round_of_run rfl round145_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 146 items, with the next item in the line. -/
def start_146 : Level := feedIn (canon 146)

checkpoints round146 := roundSchedule from start_146

theorem round_146 : Round 146 :=
  round_of_run rfl round146_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 147 items, with the next item in the line. -/
def start_147 : Level := feedIn (canon 147)

checkpoints round147 := roundSchedule from start_147

theorem round_147 : Round 147 :=
  round_of_run rfl round147_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 148 items, with the next item in the line. -/
def start_148 : Level := feedIn (canon 148)

checkpoints round148 := roundSchedule from start_148

theorem round_148 : Round 148 :=
  round_of_run rfl round148_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 149 items, with the next item in the line. -/
def start_149 : Level := feedIn (canon 149)

checkpoints round149 := roundSchedule from start_149

theorem round_149 : Round 149 :=
  round_of_run rfl round149_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 150 items, with the next item in the line. -/
def start_150 : Level := feedIn (canon 150)

checkpoints round150 := roundSchedule from start_150

theorem round_150 : Round 150 :=
  round_of_run rfl round150_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 151 items, with the next item in the line. -/
def start_151 : Level := feedIn (canon 151)

checkpoints round151 := roundSchedule from start_151

theorem round_151 : Round 151 :=
  round_of_run rfl round151_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 152 items, with the next item in the line. -/
def start_152 : Level := feedIn (canon 152)

checkpoints round152 := roundSchedule from start_152

theorem round_152 : Round 152 :=
  round_of_run rfl round152_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 153 items, with the next item in the line. -/
def start_153 : Level := feedIn (canon 153)

checkpoints round153 := roundSchedule from start_153

theorem round_153 : Round 153 :=
  round_of_run rfl round153_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 154 items, with the next item in the line. -/
def start_154 : Level := feedIn (canon 154)

checkpoints round154 := roundSchedule from start_154

theorem round_154 : Round 154 :=
  round_of_run rfl round154_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 155 items, with the next item in the line. -/
def start_155 : Level := feedIn (canon 155)

checkpoints round155 := roundSchedule from start_155

theorem round_155 : Round 155 :=
  round_of_run rfl round155_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 156 items, with the next item in the line. -/
def start_156 : Level := feedIn (canon 156)

checkpoints round156 := roundSchedule from start_156

theorem round_156 : Round 156 :=
  round_of_run rfl round156_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 157 items, with the next item in the line. -/
def start_157 : Level := feedIn (canon 157)

checkpoints round157 := roundSchedule from start_157

theorem round_157 : Round 157 :=
  round_of_run rfl round157_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 158 items, with the next item in the line. -/
def start_158 : Level := feedIn (canon 158)

checkpoints round158 := roundSchedule from start_158

theorem round_158 : Round 158 :=
  round_of_run rfl round158_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 159 items, with the next item in the line. -/
def start_159 : Level := feedIn (canon 159)

checkpoints round159 := roundSchedule from start_159

theorem round_159 : Round 159 :=
  round_of_run rfl round159_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 160 items, with the next item in the line. -/
def start_160 : Level := feedIn (canon 160)

checkpoints round160 := roundSchedule from start_160

theorem round_160 : Round 160 :=
  round_of_run rfl round160_run (by circuit_decide) (by circuit_decide)

theorem rounds_145 (n : ℕ) (h1 : 145 ≤ n) (h2 : n < 161) : Round n := by
  interval_cases n
  exacts [
    round_145, round_146, round_147, round_148, round_149, round_150, round_151, round_152,
    round_153, round_154, round_155, round_156, round_157, round_158, round_159, round_160]

assert_standard_axioms rounds_145

end Redstone.Exhaustive.ItemSorter
