import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1 ≤ n < 17` (`rounds_1`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1 item, with the next item in the line. -/
def start_1 : Level := feedIn (canon 1)

checkpoints round1 := roundSchedule from start_1

theorem round_1 : Round 1 :=
  round_of_run rfl round1_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 2 items, with the next item in the line. -/
def start_2 : Level := feedIn (canon 2)

checkpoints round2 := roundSchedule from start_2

theorem round_2 : Round 2 :=
  round_of_run rfl round2_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 3 items, with the next item in the line. -/
def start_3 : Level := feedIn (canon 3)

checkpoints round3 := roundSchedule from start_3

theorem round_3 : Round 3 :=
  round_of_run rfl round3_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 4 items, with the next item in the line. -/
def start_4 : Level := feedIn (canon 4)

checkpoints round4 := roundSchedule from start_4

theorem round_4 : Round 4 :=
  round_of_run rfl round4_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 5 items, with the next item in the line. -/
def start_5 : Level := feedIn (canon 5)

checkpoints round5 := roundSchedule from start_5

theorem round_5 : Round 5 :=
  round_of_run rfl round5_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 6 items, with the next item in the line. -/
def start_6 : Level := feedIn (canon 6)

checkpoints round6 := roundSchedule from start_6

theorem round_6 : Round 6 :=
  round_of_run rfl round6_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 7 items, with the next item in the line. -/
def start_7 : Level := feedIn (canon 7)

checkpoints round7 := roundSchedule from start_7

theorem round_7 : Round 7 :=
  round_of_run rfl round7_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 8 items, with the next item in the line. -/
def start_8 : Level := feedIn (canon 8)

checkpoints round8 := roundSchedule from start_8

theorem round_8 : Round 8 :=
  round_of_run rfl round8_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 9 items, with the next item in the line. -/
def start_9 : Level := feedIn (canon 9)

checkpoints round9 := roundSchedule from start_9

theorem round_9 : Round 9 :=
  round_of_run rfl round9_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 10 items, with the next item in the line. -/
def start_10 : Level := feedIn (canon 10)

checkpoints round10 := roundSchedule from start_10

theorem round_10 : Round 10 :=
  round_of_run rfl round10_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 11 items, with the next item in the line. -/
def start_11 : Level := feedIn (canon 11)

checkpoints round11 := roundSchedule from start_11

theorem round_11 : Round 11 :=
  round_of_run rfl round11_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 12 items, with the next item in the line. -/
def start_12 : Level := feedIn (canon 12)

checkpoints round12 := roundSchedule from start_12

theorem round_12 : Round 12 :=
  round_of_run rfl round12_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 13 items, with the next item in the line. -/
def start_13 : Level := feedIn (canon 13)

checkpoints round13 := roundSchedule from start_13

theorem round_13 : Round 13 :=
  round_of_run rfl round13_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 14 items, with the next item in the line. -/
def start_14 : Level := feedIn (canon 14)

checkpoints round14 := roundSchedule from start_14

theorem round_14 : Round 14 :=
  round_of_run rfl round14_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 15 items, with the next item in the line. -/
def start_15 : Level := feedIn (canon 15)

checkpoints round15 := roundSchedule from start_15

theorem round_15 : Round 15 :=
  round_of_run rfl round15_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 16 items, with the next item in the line. -/
def start_16 : Level := feedIn (canon 16)

checkpoints round16 := roundSchedule from start_16

theorem round_16 : Round 16 :=
  round_of_run rfl round16_run (by circuit_decide) (by circuit_decide)

theorem rounds_1 (n : ℕ) (h1 : 1 ≤ n) (h2 : n < 17) : Round n := by
  interval_cases n
  exacts [
    round_1, round_2, round_3, round_4, round_5, round_6, round_7, round_8, round_9, round_10,
    round_11, round_12, round_13, round_14, round_15, round_16]

assert_standard_axioms rounds_1

end Redstone.Exhaustive.ItemSorter
