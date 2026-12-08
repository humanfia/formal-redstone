import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `129 ≤ n < 145` (`rounds_129`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 129 items, with the next item in the line. -/
def start_129 : Level := feedIn (canon 129)

checkpoints round129 := roundSchedule from start_129

theorem round_129 : Round 129 :=
  round_of_run rfl round129_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 130 items, with the next item in the line. -/
def start_130 : Level := feedIn (canon 130)

checkpoints round130 := roundSchedule from start_130

theorem round_130 : Round 130 :=
  round_of_run rfl round130_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 131 items, with the next item in the line. -/
def start_131 : Level := feedIn (canon 131)

checkpoints round131 := roundSchedule from start_131

theorem round_131 : Round 131 :=
  round_of_run rfl round131_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 132 items, with the next item in the line. -/
def start_132 : Level := feedIn (canon 132)

checkpoints round132 := roundSchedule from start_132

theorem round_132 : Round 132 :=
  round_of_run rfl round132_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 133 items, with the next item in the line. -/
def start_133 : Level := feedIn (canon 133)

checkpoints round133 := roundSchedule from start_133

theorem round_133 : Round 133 :=
  round_of_run rfl round133_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 134 items, with the next item in the line. -/
def start_134 : Level := feedIn (canon 134)

checkpoints round134 := roundSchedule from start_134

theorem round_134 : Round 134 :=
  round_of_run rfl round134_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 135 items, with the next item in the line. -/
def start_135 : Level := feedIn (canon 135)

checkpoints round135 := roundSchedule from start_135

theorem round_135 : Round 135 :=
  round_of_run rfl round135_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 136 items, with the next item in the line. -/
def start_136 : Level := feedIn (canon 136)

checkpoints round136 := roundSchedule from start_136

theorem round_136 : Round 136 :=
  round_of_run rfl round136_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 137 items, with the next item in the line. -/
def start_137 : Level := feedIn (canon 137)

checkpoints round137 := roundSchedule from start_137

theorem round_137 : Round 137 :=
  round_of_run rfl round137_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 138 items, with the next item in the line. -/
def start_138 : Level := feedIn (canon 138)

checkpoints round138 := roundSchedule from start_138

theorem round_138 : Round 138 :=
  round_of_run rfl round138_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 139 items, with the next item in the line. -/
def start_139 : Level := feedIn (canon 139)

checkpoints round139 := roundSchedule from start_139

theorem round_139 : Round 139 :=
  round_of_run rfl round139_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 140 items, with the next item in the line. -/
def start_140 : Level := feedIn (canon 140)

checkpoints round140 := roundSchedule from start_140

theorem round_140 : Round 140 :=
  round_of_run rfl round140_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 141 items, with the next item in the line. -/
def start_141 : Level := feedIn (canon 141)

checkpoints round141 := roundSchedule from start_141

theorem round_141 : Round 141 :=
  round_of_run rfl round141_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 142 items, with the next item in the line. -/
def start_142 : Level := feedIn (canon 142)

checkpoints round142 := roundSchedule from start_142

theorem round_142 : Round 142 :=
  round_of_run rfl round142_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 143 items, with the next item in the line. -/
def start_143 : Level := feedIn (canon 143)

checkpoints round143 := roundSchedule from start_143

theorem round_143 : Round 143 :=
  round_of_run rfl round143_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 144 items, with the next item in the line. -/
def start_144 : Level := feedIn (canon 144)

checkpoints round144 := roundSchedule from start_144

theorem round_144 : Round 144 :=
  round_of_run rfl round144_run (by circuit_decide) (by circuit_decide)

theorem rounds_129 (n : ℕ) (h1 : 129 ≤ n) (h2 : n < 145) : Round n := by
  interval_cases n
  exacts [
    round_129, round_130, round_131, round_132, round_133, round_134, round_135, round_136,
    round_137, round_138, round_139, round_140, round_141, round_142, round_143, round_144]

assert_standard_axioms rounds_129

end Redstone.Exhaustive.ItemSorter
