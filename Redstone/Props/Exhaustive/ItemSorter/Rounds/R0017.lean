import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `17 ≤ n < 33` (`rounds_17`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 17 items, with the next item in the line. -/
def start_17 : Level := feedIn (canon 17)

checkpoints round17 := roundSchedule from start_17

theorem round_17 : Round 17 :=
  round_of_run rfl round17_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 18 items, with the next item in the line. -/
def start_18 : Level := feedIn (canon 18)

checkpoints round18 := roundSchedule from start_18

theorem round_18 : Round 18 :=
  round_of_run rfl round18_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 19 items, with the next item in the line. -/
def start_19 : Level := feedIn (canon 19)

checkpoints round19 := roundSchedule from start_19

theorem round_19 : Round 19 :=
  round_of_run rfl round19_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 20 items, with the next item in the line. -/
def start_20 : Level := feedIn (canon 20)

checkpoints round20 := roundSchedule from start_20

theorem round_20 : Round 20 :=
  round_of_run rfl round20_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 21 items, with the next item in the line. -/
def start_21 : Level := feedIn (canon 21)

checkpoints round21 := roundSchedule from start_21

theorem round_21 : Round 21 :=
  round_of_run rfl round21_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 22 items, with the next item in the line. -/
def start_22 : Level := feedIn (canon 22)

checkpoints round22 := roundSchedule from start_22

theorem round_22 : Round 22 :=
  round_of_run rfl round22_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 23 items, with the next item in the line. -/
def start_23 : Level := feedIn (canon 23)

checkpoints round23 := roundSchedule from start_23

theorem round_23 : Round 23 :=
  round_of_run rfl round23_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 24 items, with the next item in the line. -/
def start_24 : Level := feedIn (canon 24)

checkpoints round24 := roundSchedule from start_24

theorem round_24 : Round 24 :=
  round_of_run rfl round24_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 25 items, with the next item in the line. -/
def start_25 : Level := feedIn (canon 25)

checkpoints round25 := roundSchedule from start_25

theorem round_25 : Round 25 :=
  round_of_run rfl round25_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 26 items, with the next item in the line. -/
def start_26 : Level := feedIn (canon 26)

checkpoints round26 := roundSchedule from start_26

theorem round_26 : Round 26 :=
  round_of_run rfl round26_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 27 items, with the next item in the line. -/
def start_27 : Level := feedIn (canon 27)

checkpoints round27 := roundSchedule from start_27

theorem round_27 : Round 27 :=
  round_of_run rfl round27_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 28 items, with the next item in the line. -/
def start_28 : Level := feedIn (canon 28)

checkpoints round28 := roundSchedule from start_28

theorem round_28 : Round 28 :=
  round_of_run rfl round28_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 29 items, with the next item in the line. -/
def start_29 : Level := feedIn (canon 29)

checkpoints round29 := roundSchedule from start_29

theorem round_29 : Round 29 :=
  round_of_run rfl round29_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 30 items, with the next item in the line. -/
def start_30 : Level := feedIn (canon 30)

checkpoints round30 := roundSchedule from start_30

theorem round_30 : Round 30 :=
  round_of_run rfl round30_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 31 items, with the next item in the line. -/
def start_31 : Level := feedIn (canon 31)

checkpoints round31 := roundSchedule from start_31

theorem round_31 : Round 31 :=
  round_of_run rfl round31_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 32 items, with the next item in the line. -/
def start_32 : Level := feedIn (canon 32)

checkpoints round32 := roundSchedule from start_32

theorem round_32 : Round 32 :=
  round_of_run rfl round32_run (by circuit_decide) (by circuit_decide)

theorem rounds_17 (n : ℕ) (h1 : 17 ≤ n) (h2 : n < 33) : Round n := by
  interval_cases n
  exacts [
    round_17, round_18, round_19, round_20, round_21, round_22, round_23, round_24, round_25,
    round_26, round_27, round_28, round_29, round_30, round_31, round_32]

assert_standard_axioms rounds_17

end Redstone.Exhaustive.ItemSorter
