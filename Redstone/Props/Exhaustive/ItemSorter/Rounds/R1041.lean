import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1041 ≤ n < 1057` (`rounds_1041`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1041 items, with the next item in the line. -/
def start_1041 : Level := feedIn (canon 1041)

checkpoints round1041 := roundSchedule from start_1041

theorem round_1041 : Round 1041 :=
  round_of_run rfl round1041_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1042 items, with the next item in the line. -/
def start_1042 : Level := feedIn (canon 1042)

checkpoints round1042 := roundSchedule from start_1042

theorem round_1042 : Round 1042 :=
  round_of_run rfl round1042_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1043 items, with the next item in the line. -/
def start_1043 : Level := feedIn (canon 1043)

checkpoints round1043 := roundSchedule from start_1043

theorem round_1043 : Round 1043 :=
  round_of_run rfl round1043_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1044 items, with the next item in the line. -/
def start_1044 : Level := feedIn (canon 1044)

checkpoints round1044 := roundSchedule from start_1044

theorem round_1044 : Round 1044 :=
  round_of_run rfl round1044_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1045 items, with the next item in the line. -/
def start_1045 : Level := feedIn (canon 1045)

checkpoints round1045 := roundSchedule from start_1045

theorem round_1045 : Round 1045 :=
  round_of_run rfl round1045_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1046 items, with the next item in the line. -/
def start_1046 : Level := feedIn (canon 1046)

checkpoints round1046 := roundSchedule from start_1046

theorem round_1046 : Round 1046 :=
  round_of_run rfl round1046_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1047 items, with the next item in the line. -/
def start_1047 : Level := feedIn (canon 1047)

checkpoints round1047 := roundSchedule from start_1047

theorem round_1047 : Round 1047 :=
  round_of_run rfl round1047_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1048 items, with the next item in the line. -/
def start_1048 : Level := feedIn (canon 1048)

checkpoints round1048 := roundSchedule from start_1048

theorem round_1048 : Round 1048 :=
  round_of_run rfl round1048_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1049 items, with the next item in the line. -/
def start_1049 : Level := feedIn (canon 1049)

checkpoints round1049 := roundSchedule from start_1049

theorem round_1049 : Round 1049 :=
  round_of_run rfl round1049_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1050 items, with the next item in the line. -/
def start_1050 : Level := feedIn (canon 1050)

checkpoints round1050 := roundSchedule from start_1050

theorem round_1050 : Round 1050 :=
  round_of_run rfl round1050_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1051 items, with the next item in the line. -/
def start_1051 : Level := feedIn (canon 1051)

checkpoints round1051 := roundSchedule from start_1051

theorem round_1051 : Round 1051 :=
  round_of_run rfl round1051_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1052 items, with the next item in the line. -/
def start_1052 : Level := feedIn (canon 1052)

checkpoints round1052 := roundSchedule from start_1052

theorem round_1052 : Round 1052 :=
  round_of_run rfl round1052_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1053 items, with the next item in the line. -/
def start_1053 : Level := feedIn (canon 1053)

checkpoints round1053 := roundSchedule from start_1053

theorem round_1053 : Round 1053 :=
  round_of_run rfl round1053_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1054 items, with the next item in the line. -/
def start_1054 : Level := feedIn (canon 1054)

checkpoints round1054 := roundSchedule from start_1054

theorem round_1054 : Round 1054 :=
  round_of_run rfl round1054_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1055 items, with the next item in the line. -/
def start_1055 : Level := feedIn (canon 1055)

checkpoints round1055 := roundSchedule from start_1055

theorem round_1055 : Round 1055 :=
  round_of_run rfl round1055_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1056 items, with the next item in the line. -/
def start_1056 : Level := feedIn (canon 1056)

checkpoints round1056 := roundSchedule from start_1056

theorem round_1056 : Round 1056 :=
  round_of_run rfl round1056_run (by circuit_decide) (by circuit_decide)

theorem rounds_1041 (n : ℕ) (h1 : 1041 ≤ n) (h2 : n < 1057) : Round n := by
  interval_cases n
  exacts [
    round_1041, round_1042, round_1043, round_1044, round_1045, round_1046, round_1047, round_1048,
    round_1049, round_1050, round_1051, round_1052, round_1053, round_1054, round_1055, round_1056]

assert_standard_axioms rounds_1041

end Redstone.Exhaustive.ItemSorter
