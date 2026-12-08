import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `97 ≤ n < 113` (`rounds_97`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 97 items, with the next item in the line. -/
def start_97 : Level := feedIn (canon 97)

checkpoints round97 := roundSchedule from start_97

theorem round_97 : Round 97 :=
  round_of_run rfl round97_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 98 items, with the next item in the line. -/
def start_98 : Level := feedIn (canon 98)

checkpoints round98 := roundSchedule from start_98

theorem round_98 : Round 98 :=
  round_of_run rfl round98_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 99 items, with the next item in the line. -/
def start_99 : Level := feedIn (canon 99)

checkpoints round99 := roundSchedule from start_99

theorem round_99 : Round 99 :=
  round_of_run rfl round99_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 100 items, with the next item in the line. -/
def start_100 : Level := feedIn (canon 100)

checkpoints round100 := roundSchedule from start_100

theorem round_100 : Round 100 :=
  round_of_run rfl round100_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 101 items, with the next item in the line. -/
def start_101 : Level := feedIn (canon 101)

checkpoints round101 := roundSchedule from start_101

theorem round_101 : Round 101 :=
  round_of_run rfl round101_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 102 items, with the next item in the line. -/
def start_102 : Level := feedIn (canon 102)

checkpoints round102 := roundSchedule from start_102

theorem round_102 : Round 102 :=
  round_of_run rfl round102_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 103 items, with the next item in the line. -/
def start_103 : Level := feedIn (canon 103)

checkpoints round103 := roundSchedule from start_103

theorem round_103 : Round 103 :=
  round_of_run rfl round103_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 104 items, with the next item in the line. -/
def start_104 : Level := feedIn (canon 104)

checkpoints round104 := roundSchedule from start_104

theorem round_104 : Round 104 :=
  round_of_run rfl round104_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 105 items, with the next item in the line. -/
def start_105 : Level := feedIn (canon 105)

checkpoints round105 := roundSchedule from start_105

theorem round_105 : Round 105 :=
  round_of_run rfl round105_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 106 items, with the next item in the line. -/
def start_106 : Level := feedIn (canon 106)

checkpoints round106 := roundSchedule from start_106

theorem round_106 : Round 106 :=
  round_of_run rfl round106_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 107 items, with the next item in the line. -/
def start_107 : Level := feedIn (canon 107)

checkpoints round107 := roundSchedule from start_107

theorem round_107 : Round 107 :=
  round_of_run rfl round107_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 108 items, with the next item in the line. -/
def start_108 : Level := feedIn (canon 108)

checkpoints round108 := roundSchedule from start_108

theorem round_108 : Round 108 :=
  round_of_run rfl round108_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 109 items, with the next item in the line. -/
def start_109 : Level := feedIn (canon 109)

checkpoints round109 := roundSchedule from start_109

theorem round_109 : Round 109 :=
  round_of_run rfl round109_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 110 items, with the next item in the line. -/
def start_110 : Level := feedIn (canon 110)

checkpoints round110 := roundSchedule from start_110

theorem round_110 : Round 110 :=
  round_of_run rfl round110_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 111 items, with the next item in the line. -/
def start_111 : Level := feedIn (canon 111)

checkpoints round111 := roundSchedule from start_111

theorem round_111 : Round 111 :=
  round_of_run rfl round111_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 112 items, with the next item in the line. -/
def start_112 : Level := feedIn (canon 112)

checkpoints round112 := roundSchedule from start_112

theorem round_112 : Round 112 :=
  round_of_run rfl round112_run (by circuit_decide) (by circuit_decide)

theorem rounds_97 (n : ℕ) (h1 : 97 ≤ n) (h2 : n < 113) : Round n := by
  interval_cases n
  exacts [
    round_97, round_98, round_99, round_100, round_101, round_102, round_103, round_104, round_105,
    round_106, round_107, round_108, round_109, round_110, round_111, round_112]

assert_standard_axioms rounds_97

end Redstone.Exhaustive.ItemSorter
