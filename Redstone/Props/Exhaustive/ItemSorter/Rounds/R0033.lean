import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `33 ≤ n < 49` (`rounds_33`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 33 items, with the next item in the line. -/
def start_33 : Level := feedIn (canon 33)

checkpoints round33 := roundSchedule from start_33

theorem round_33 : Round 33 :=
  round_of_run rfl round33_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 34 items, with the next item in the line. -/
def start_34 : Level := feedIn (canon 34)

checkpoints round34 := roundSchedule from start_34

theorem round_34 : Round 34 :=
  round_of_run rfl round34_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 35 items, with the next item in the line. -/
def start_35 : Level := feedIn (canon 35)

checkpoints round35 := roundSchedule from start_35

theorem round_35 : Round 35 :=
  round_of_run rfl round35_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 36 items, with the next item in the line. -/
def start_36 : Level := feedIn (canon 36)

checkpoints round36 := roundSchedule from start_36

theorem round_36 : Round 36 :=
  round_of_run rfl round36_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 37 items, with the next item in the line. -/
def start_37 : Level := feedIn (canon 37)

checkpoints round37 := roundSchedule from start_37

theorem round_37 : Round 37 :=
  round_of_run rfl round37_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 38 items, with the next item in the line. -/
def start_38 : Level := feedIn (canon 38)

checkpoints round38 := roundSchedule from start_38

theorem round_38 : Round 38 :=
  round_of_run rfl round38_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 39 items, with the next item in the line. -/
def start_39 : Level := feedIn (canon 39)

checkpoints round39 := roundSchedule from start_39

theorem round_39 : Round 39 :=
  round_of_run rfl round39_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 40 items, with the next item in the line. -/
def start_40 : Level := feedIn (canon 40)

checkpoints round40 := roundSchedule from start_40

theorem round_40 : Round 40 :=
  round_of_run rfl round40_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 41 items, with the next item in the line. -/
def start_41 : Level := feedIn (canon 41)

checkpoints round41 := roundSchedule from start_41

theorem round_41 : Round 41 :=
  round_of_run rfl round41_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 42 items, with the next item in the line. -/
def start_42 : Level := feedIn (canon 42)

checkpoints round42 := roundSchedule from start_42

theorem round_42 : Round 42 :=
  round_of_run rfl round42_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 43 items, with the next item in the line. -/
def start_43 : Level := feedIn (canon 43)

checkpoints round43 := roundSchedule from start_43

theorem round_43 : Round 43 :=
  round_of_run rfl round43_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 44 items, with the next item in the line. -/
def start_44 : Level := feedIn (canon 44)

checkpoints round44 := roundSchedule from start_44

theorem round_44 : Round 44 :=
  round_of_run rfl round44_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 45 items, with the next item in the line. -/
def start_45 : Level := feedIn (canon 45)

checkpoints round45 := roundSchedule from start_45

theorem round_45 : Round 45 :=
  round_of_run rfl round45_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 46 items, with the next item in the line. -/
def start_46 : Level := feedIn (canon 46)

checkpoints round46 := roundSchedule from start_46

theorem round_46 : Round 46 :=
  round_of_run rfl round46_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 47 items, with the next item in the line. -/
def start_47 : Level := feedIn (canon 47)

checkpoints round47 := roundSchedule from start_47

theorem round_47 : Round 47 :=
  round_of_run rfl round47_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 48 items, with the next item in the line. -/
def start_48 : Level := feedIn (canon 48)

checkpoints round48 := roundSchedule from start_48

theorem round_48 : Round 48 :=
  round_of_run rfl round48_run (by circuit_decide) (by circuit_decide)

theorem rounds_33 (n : ℕ) (h1 : 33 ≤ n) (h2 : n < 49) : Round n := by
  interval_cases n
  exacts [
    round_33, round_34, round_35, round_36, round_37, round_38, round_39, round_40, round_41,
    round_42, round_43, round_44, round_45, round_46, round_47, round_48]

assert_standard_axioms rounds_33

end Redstone.Exhaustive.ItemSorter
