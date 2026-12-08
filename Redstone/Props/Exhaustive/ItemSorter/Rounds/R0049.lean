import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `49 ≤ n < 65` (`rounds_49`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 49 items, with the next item in the line. -/
def start_49 : Level := feedIn (canon 49)

checkpoints round49 := roundSchedule from start_49

theorem round_49 : Round 49 :=
  round_of_run rfl round49_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 50 items, with the next item in the line. -/
def start_50 : Level := feedIn (canon 50)

checkpoints round50 := roundSchedule from start_50

theorem round_50 : Round 50 :=
  round_of_run rfl round50_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 51 items, with the next item in the line. -/
def start_51 : Level := feedIn (canon 51)

checkpoints round51 := roundSchedule from start_51

theorem round_51 : Round 51 :=
  round_of_run rfl round51_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 52 items, with the next item in the line. -/
def start_52 : Level := feedIn (canon 52)

checkpoints round52 := roundSchedule from start_52

theorem round_52 : Round 52 :=
  round_of_run rfl round52_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 53 items, with the next item in the line. -/
def start_53 : Level := feedIn (canon 53)

checkpoints round53 := roundSchedule from start_53

theorem round_53 : Round 53 :=
  round_of_run rfl round53_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 54 items, with the next item in the line. -/
def start_54 : Level := feedIn (canon 54)

checkpoints round54 := roundSchedule from start_54

theorem round_54 : Round 54 :=
  round_of_run rfl round54_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 55 items, with the next item in the line. -/
def start_55 : Level := feedIn (canon 55)

checkpoints round55 := roundSchedule from start_55

theorem round_55 : Round 55 :=
  round_of_run rfl round55_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 56 items, with the next item in the line. -/
def start_56 : Level := feedIn (canon 56)

checkpoints round56 := roundSchedule from start_56

theorem round_56 : Round 56 :=
  round_of_run rfl round56_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 57 items, with the next item in the line. -/
def start_57 : Level := feedIn (canon 57)

checkpoints round57 := roundSchedule from start_57

theorem round_57 : Round 57 :=
  round_of_run rfl round57_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 58 items, with the next item in the line. -/
def start_58 : Level := feedIn (canon 58)

checkpoints round58 := roundSchedule from start_58

theorem round_58 : Round 58 :=
  round_of_run rfl round58_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 59 items, with the next item in the line. -/
def start_59 : Level := feedIn (canon 59)

checkpoints round59 := roundSchedule from start_59

theorem round_59 : Round 59 :=
  round_of_run rfl round59_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 60 items, with the next item in the line. -/
def start_60 : Level := feedIn (canon 60)

checkpoints round60 := roundSchedule from start_60

theorem round_60 : Round 60 :=
  round_of_run rfl round60_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 61 items, with the next item in the line. -/
def start_61 : Level := feedIn (canon 61)

checkpoints round61 := roundSchedule from start_61

theorem round_61 : Round 61 :=
  round_of_run rfl round61_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 62 items, with the next item in the line. -/
def start_62 : Level := feedIn (canon 62)

checkpoints round62 := roundSchedule from start_62

theorem round_62 : Round 62 :=
  round_of_run rfl round62_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 63 items, with the next item in the line. -/
def start_63 : Level := feedIn (canon 63)

checkpoints round63 := roundSchedule from start_63

theorem round_63 : Round 63 :=
  round_of_run rfl round63_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 64 items, with the next item in the line. -/
def start_64 : Level := feedIn (canon 64)

checkpoints round64 := roundSchedule from start_64

theorem round_64 : Round 64 :=
  round_of_run rfl round64_run (by circuit_decide) (by circuit_decide)

theorem rounds_49 (n : ℕ) (h1 : 49 ≤ n) (h2 : n < 65) : Round n := by
  interval_cases n
  exacts [
    round_49, round_50, round_51, round_52, round_53, round_54, round_55, round_56, round_57,
    round_58, round_59, round_60, round_61, round_62, round_63, round_64]

assert_standard_axioms rounds_49

end Redstone.Exhaustive.ItemSorter
