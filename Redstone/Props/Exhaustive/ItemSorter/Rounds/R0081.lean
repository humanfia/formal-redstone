import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `81 ≤ n < 97` (`rounds_81`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 81 items, with the next item in the line. -/
def start_81 : Level := feedIn (canon 81)

checkpoints round81 := roundSchedule from start_81

theorem round_81 : Round 81 :=
  round_of_run rfl round81_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 82 items, with the next item in the line. -/
def start_82 : Level := feedIn (canon 82)

checkpoints round82 := roundSchedule from start_82

theorem round_82 : Round 82 :=
  round_of_run rfl round82_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 83 items, with the next item in the line. -/
def start_83 : Level := feedIn (canon 83)

checkpoints round83 := roundSchedule from start_83

theorem round_83 : Round 83 :=
  round_of_run rfl round83_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 84 items, with the next item in the line. -/
def start_84 : Level := feedIn (canon 84)

checkpoints round84 := roundSchedule from start_84

theorem round_84 : Round 84 :=
  round_of_run rfl round84_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 85 items, with the next item in the line. -/
def start_85 : Level := feedIn (canon 85)

checkpoints round85 := roundSchedule from start_85

theorem round_85 : Round 85 :=
  round_of_run rfl round85_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 86 items, with the next item in the line. -/
def start_86 : Level := feedIn (canon 86)

checkpoints round86 := roundSchedule from start_86

theorem round_86 : Round 86 :=
  round_of_run rfl round86_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 87 items, with the next item in the line. -/
def start_87 : Level := feedIn (canon 87)

checkpoints round87 := roundSchedule from start_87

theorem round_87 : Round 87 :=
  round_of_run rfl round87_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 88 items, with the next item in the line. -/
def start_88 : Level := feedIn (canon 88)

checkpoints round88 := roundSchedule from start_88

theorem round_88 : Round 88 :=
  round_of_run rfl round88_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 89 items, with the next item in the line. -/
def start_89 : Level := feedIn (canon 89)

checkpoints round89 := roundSchedule from start_89

theorem round_89 : Round 89 :=
  round_of_run rfl round89_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 90 items, with the next item in the line. -/
def start_90 : Level := feedIn (canon 90)

checkpoints round90 := roundSchedule from start_90

theorem round_90 : Round 90 :=
  round_of_run rfl round90_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 91 items, with the next item in the line. -/
def start_91 : Level := feedIn (canon 91)

checkpoints round91 := roundSchedule from start_91

theorem round_91 : Round 91 :=
  round_of_run rfl round91_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 92 items, with the next item in the line. -/
def start_92 : Level := feedIn (canon 92)

checkpoints round92 := roundSchedule from start_92

theorem round_92 : Round 92 :=
  round_of_run rfl round92_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 93 items, with the next item in the line. -/
def start_93 : Level := feedIn (canon 93)

checkpoints round93 := roundSchedule from start_93

theorem round_93 : Round 93 :=
  round_of_run rfl round93_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 94 items, with the next item in the line. -/
def start_94 : Level := feedIn (canon 94)

checkpoints round94 := roundSchedule from start_94

theorem round_94 : Round 94 :=
  round_of_run rfl round94_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 95 items, with the next item in the line. -/
def start_95 : Level := feedIn (canon 95)

checkpoints round95 := roundSchedule from start_95

theorem round_95 : Round 95 :=
  round_of_run rfl round95_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 96 items, with the next item in the line. -/
def start_96 : Level := feedIn (canon 96)

checkpoints round96 := roundSchedule from start_96

theorem round_96 : Round 96 :=
  round_of_run rfl round96_run (by circuit_decide) (by circuit_decide)

theorem rounds_81 (n : ℕ) (h1 : 81 ≤ n) (h2 : n < 97) : Round n := by
  interval_cases n
  exacts [
    round_81, round_82, round_83, round_84, round_85, round_86, round_87, round_88, round_89,
    round_90, round_91, round_92, round_93, round_94, round_95, round_96]

assert_standard_axioms rounds_81

end Redstone.Exhaustive.ItemSorter
