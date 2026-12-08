import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `113 ≤ n < 129` (`rounds_113`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 113 items, with the next item in the line. -/
def start_113 : Level := feedIn (canon 113)

checkpoints round113 := roundSchedule from start_113

theorem round_113 : Round 113 :=
  round_of_run rfl round113_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 114 items, with the next item in the line. -/
def start_114 : Level := feedIn (canon 114)

checkpoints round114 := roundSchedule from start_114

theorem round_114 : Round 114 :=
  round_of_run rfl round114_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 115 items, with the next item in the line. -/
def start_115 : Level := feedIn (canon 115)

checkpoints round115 := roundSchedule from start_115

theorem round_115 : Round 115 :=
  round_of_run rfl round115_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 116 items, with the next item in the line. -/
def start_116 : Level := feedIn (canon 116)

checkpoints round116 := roundSchedule from start_116

theorem round_116 : Round 116 :=
  round_of_run rfl round116_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 117 items, with the next item in the line. -/
def start_117 : Level := feedIn (canon 117)

checkpoints round117 := roundSchedule from start_117

theorem round_117 : Round 117 :=
  round_of_run rfl round117_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 118 items, with the next item in the line. -/
def start_118 : Level := feedIn (canon 118)

checkpoints round118 := roundSchedule from start_118

theorem round_118 : Round 118 :=
  round_of_run rfl round118_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 119 items, with the next item in the line. -/
def start_119 : Level := feedIn (canon 119)

checkpoints round119 := roundSchedule from start_119

theorem round_119 : Round 119 :=
  round_of_run rfl round119_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 120 items, with the next item in the line. -/
def start_120 : Level := feedIn (canon 120)

checkpoints round120 := roundSchedule from start_120

theorem round_120 : Round 120 :=
  round_of_run rfl round120_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 121 items, with the next item in the line. -/
def start_121 : Level := feedIn (canon 121)

checkpoints round121 := roundSchedule from start_121

theorem round_121 : Round 121 :=
  round_of_run rfl round121_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 122 items, with the next item in the line. -/
def start_122 : Level := feedIn (canon 122)

checkpoints round122 := roundSchedule from start_122

theorem round_122 : Round 122 :=
  round_of_run rfl round122_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 123 items, with the next item in the line. -/
def start_123 : Level := feedIn (canon 123)

checkpoints round123 := roundSchedule from start_123

theorem round_123 : Round 123 :=
  round_of_run rfl round123_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 124 items, with the next item in the line. -/
def start_124 : Level := feedIn (canon 124)

checkpoints round124 := roundSchedule from start_124

theorem round_124 : Round 124 :=
  round_of_run rfl round124_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 125 items, with the next item in the line. -/
def start_125 : Level := feedIn (canon 125)

checkpoints round125 := roundSchedule from start_125

theorem round_125 : Round 125 :=
  round_of_run rfl round125_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 126 items, with the next item in the line. -/
def start_126 : Level := feedIn (canon 126)

checkpoints round126 := roundSchedule from start_126

theorem round_126 : Round 126 :=
  round_of_run rfl round126_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 127 items, with the next item in the line. -/
def start_127 : Level := feedIn (canon 127)

checkpoints round127 := roundSchedule from start_127

theorem round_127 : Round 127 :=
  round_of_run rfl round127_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 128 items, with the next item in the line. -/
def start_128 : Level := feedIn (canon 128)

checkpoints round128 := roundSchedule from start_128

theorem round_128 : Round 128 :=
  round_of_run rfl round128_run (by circuit_decide) (by circuit_decide)

theorem rounds_113 (n : ℕ) (h1 : 113 ≤ n) (h2 : n < 129) : Round n := by
  interval_cases n
  exacts [
    round_113, round_114, round_115, round_116, round_117, round_118, round_119, round_120,
    round_121, round_122, round_123, round_124, round_125, round_126, round_127, round_128]

assert_standard_axioms rounds_113

end Redstone.Exhaustive.ItemSorter
