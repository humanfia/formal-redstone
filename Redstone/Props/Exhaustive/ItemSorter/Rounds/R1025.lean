import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1025 ≤ n < 1041` (`rounds_1025`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1025 items, with the next item in the line. -/
def start_1025 : Level := feedIn (canon 1025)

checkpoints round1025 := roundSchedule from start_1025

theorem round_1025 : Round 1025 :=
  round_of_run rfl round1025_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1026 items, with the next item in the line. -/
def start_1026 : Level := feedIn (canon 1026)

checkpoints round1026 := roundSchedule from start_1026

theorem round_1026 : Round 1026 :=
  round_of_run rfl round1026_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1027 items, with the next item in the line. -/
def start_1027 : Level := feedIn (canon 1027)

checkpoints round1027 := roundSchedule from start_1027

theorem round_1027 : Round 1027 :=
  round_of_run rfl round1027_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1028 items, with the next item in the line. -/
def start_1028 : Level := feedIn (canon 1028)

checkpoints round1028 := roundSchedule from start_1028

theorem round_1028 : Round 1028 :=
  round_of_run rfl round1028_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1029 items, with the next item in the line. -/
def start_1029 : Level := feedIn (canon 1029)

checkpoints round1029 := roundSchedule from start_1029

theorem round_1029 : Round 1029 :=
  round_of_run rfl round1029_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1030 items, with the next item in the line. -/
def start_1030 : Level := feedIn (canon 1030)

checkpoints round1030 := roundSchedule from start_1030

theorem round_1030 : Round 1030 :=
  round_of_run rfl round1030_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1031 items, with the next item in the line. -/
def start_1031 : Level := feedIn (canon 1031)

checkpoints round1031 := roundSchedule from start_1031

theorem round_1031 : Round 1031 :=
  round_of_run rfl round1031_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1032 items, with the next item in the line. -/
def start_1032 : Level := feedIn (canon 1032)

checkpoints round1032 := roundSchedule from start_1032

theorem round_1032 : Round 1032 :=
  round_of_run rfl round1032_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1033 items, with the next item in the line. -/
def start_1033 : Level := feedIn (canon 1033)

checkpoints round1033 := roundSchedule from start_1033

theorem round_1033 : Round 1033 :=
  round_of_run rfl round1033_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1034 items, with the next item in the line. -/
def start_1034 : Level := feedIn (canon 1034)

checkpoints round1034 := roundSchedule from start_1034

theorem round_1034 : Round 1034 :=
  round_of_run rfl round1034_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1035 items, with the next item in the line. -/
def start_1035 : Level := feedIn (canon 1035)

checkpoints round1035 := roundSchedule from start_1035

theorem round_1035 : Round 1035 :=
  round_of_run rfl round1035_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1036 items, with the next item in the line. -/
def start_1036 : Level := feedIn (canon 1036)

checkpoints round1036 := roundSchedule from start_1036

theorem round_1036 : Round 1036 :=
  round_of_run rfl round1036_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1037 items, with the next item in the line. -/
def start_1037 : Level := feedIn (canon 1037)

checkpoints round1037 := roundSchedule from start_1037

theorem round_1037 : Round 1037 :=
  round_of_run rfl round1037_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1038 items, with the next item in the line. -/
def start_1038 : Level := feedIn (canon 1038)

checkpoints round1038 := roundSchedule from start_1038

theorem round_1038 : Round 1038 :=
  round_of_run rfl round1038_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1039 items, with the next item in the line. -/
def start_1039 : Level := feedIn (canon 1039)

checkpoints round1039 := roundSchedule from start_1039

theorem round_1039 : Round 1039 :=
  round_of_run rfl round1039_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1040 items, with the next item in the line. -/
def start_1040 : Level := feedIn (canon 1040)

checkpoints round1040 := roundSchedule from start_1040

theorem round_1040 : Round 1040 :=
  round_of_run rfl round1040_run (by circuit_decide) (by circuit_decide)

theorem rounds_1025 (n : ℕ) (h1 : 1025 ≤ n) (h2 : n < 1041) : Round n := by
  interval_cases n
  exacts [
    round_1025, round_1026, round_1027, round_1028, round_1029, round_1030, round_1031, round_1032,
    round_1033, round_1034, round_1035, round_1036, round_1037, round_1038, round_1039, round_1040]

assert_standard_axioms rounds_1025

end Redstone.Exhaustive.ItemSorter
