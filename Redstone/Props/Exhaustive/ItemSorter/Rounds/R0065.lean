import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `65 ≤ n < 81` (`rounds_65`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 65 items, with the next item in the line. -/
def start_65 : Level := feedIn (canon 65)

checkpoints round65 := roundSchedule from start_65

theorem round_65 : Round 65 :=
  round_of_run rfl round65_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 66 items, with the next item in the line. -/
def start_66 : Level := feedIn (canon 66)

checkpoints round66 := roundSchedule from start_66

theorem round_66 : Round 66 :=
  round_of_run rfl round66_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 67 items, with the next item in the line. -/
def start_67 : Level := feedIn (canon 67)

checkpoints round67 := roundSchedule from start_67

theorem round_67 : Round 67 :=
  round_of_run rfl round67_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 68 items, with the next item in the line. -/
def start_68 : Level := feedIn (canon 68)

checkpoints round68 := roundSchedule from start_68

theorem round_68 : Round 68 :=
  round_of_run rfl round68_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 69 items, with the next item in the line. -/
def start_69 : Level := feedIn (canon 69)

checkpoints round69 := roundSchedule from start_69

theorem round_69 : Round 69 :=
  round_of_run rfl round69_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 70 items, with the next item in the line. -/
def start_70 : Level := feedIn (canon 70)

checkpoints round70 := roundSchedule from start_70

theorem round_70 : Round 70 :=
  round_of_run rfl round70_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 71 items, with the next item in the line. -/
def start_71 : Level := feedIn (canon 71)

checkpoints round71 := roundSchedule from start_71

theorem round_71 : Round 71 :=
  round_of_run rfl round71_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 72 items, with the next item in the line. -/
def start_72 : Level := feedIn (canon 72)

checkpoints round72 := roundSchedule from start_72

theorem round_72 : Round 72 :=
  round_of_run rfl round72_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 73 items, with the next item in the line. -/
def start_73 : Level := feedIn (canon 73)

checkpoints round73 := roundSchedule from start_73

theorem round_73 : Round 73 :=
  round_of_run rfl round73_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 74 items, with the next item in the line. -/
def start_74 : Level := feedIn (canon 74)

checkpoints round74 := roundSchedule from start_74

theorem round_74 : Round 74 :=
  round_of_run rfl round74_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 75 items, with the next item in the line. -/
def start_75 : Level := feedIn (canon 75)

checkpoints round75 := roundSchedule from start_75

theorem round_75 : Round 75 :=
  round_of_run rfl round75_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 76 items, with the next item in the line. -/
def start_76 : Level := feedIn (canon 76)

checkpoints round76 := roundSchedule from start_76

theorem round_76 : Round 76 :=
  round_of_run rfl round76_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 77 items, with the next item in the line. -/
def start_77 : Level := feedIn (canon 77)

checkpoints round77 := roundSchedule from start_77

theorem round_77 : Round 77 :=
  round_of_run rfl round77_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 78 items, with the next item in the line. -/
def start_78 : Level := feedIn (canon 78)

checkpoints round78 := roundSchedule from start_78

theorem round_78 : Round 78 :=
  round_of_run rfl round78_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 79 items, with the next item in the line. -/
def start_79 : Level := feedIn (canon 79)

checkpoints round79 := roundSchedule from start_79

theorem round_79 : Round 79 :=
  round_of_run rfl round79_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 80 items, with the next item in the line. -/
def start_80 : Level := feedIn (canon 80)

checkpoints round80 := roundSchedule from start_80

theorem round_80 : Round 80 :=
  round_of_run rfl round80_run (by circuit_decide) (by circuit_decide)

theorem rounds_65 (n : ℕ) (h1 : 65 ≤ n) (h2 : n < 81) : Round n := by
  interval_cases n
  exacts [
    round_65, round_66, round_67, round_68, round_69, round_70, round_71, round_72, round_73,
    round_74, round_75, round_76, round_77, round_78, round_79, round_80]

assert_standard_axioms rounds_65

end Redstone.Exhaustive.ItemSorter
