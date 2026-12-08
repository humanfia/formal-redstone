import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `993 ≤ n < 1009` (`rounds_993`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 993 items, with the next item in the line. -/
def start_993 : Level := feedIn (canon 993)

checkpoints round993 := roundSchedule from start_993

theorem round_993 : Round 993 :=
  round_of_run rfl round993_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 994 items, with the next item in the line. -/
def start_994 : Level := feedIn (canon 994)

checkpoints round994 := roundSchedule from start_994

theorem round_994 : Round 994 :=
  round_of_run rfl round994_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 995 items, with the next item in the line. -/
def start_995 : Level := feedIn (canon 995)

checkpoints round995 := roundSchedule from start_995

theorem round_995 : Round 995 :=
  round_of_run rfl round995_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 996 items, with the next item in the line. -/
def start_996 : Level := feedIn (canon 996)

checkpoints round996 := roundSchedule from start_996

theorem round_996 : Round 996 :=
  round_of_run rfl round996_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 997 items, with the next item in the line. -/
def start_997 : Level := feedIn (canon 997)

checkpoints round997 := roundSchedule from start_997

theorem round_997 : Round 997 :=
  round_of_run rfl round997_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 998 items, with the next item in the line. -/
def start_998 : Level := feedIn (canon 998)

checkpoints round998 := roundSchedule from start_998

theorem round_998 : Round 998 :=
  round_of_run rfl round998_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 999 items, with the next item in the line. -/
def start_999 : Level := feedIn (canon 999)

checkpoints round999 := roundSchedule from start_999

theorem round_999 : Round 999 :=
  round_of_run rfl round999_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1000 items, with the next item in the line. -/
def start_1000 : Level := feedIn (canon 1000)

checkpoints round1000 := roundSchedule from start_1000

theorem round_1000 : Round 1000 :=
  round_of_run rfl round1000_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1001 items, with the next item in the line. -/
def start_1001 : Level := feedIn (canon 1001)

checkpoints round1001 := roundSchedule from start_1001

theorem round_1001 : Round 1001 :=
  round_of_run rfl round1001_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1002 items, with the next item in the line. -/
def start_1002 : Level := feedIn (canon 1002)

checkpoints round1002 := roundSchedule from start_1002

theorem round_1002 : Round 1002 :=
  round_of_run rfl round1002_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1003 items, with the next item in the line. -/
def start_1003 : Level := feedIn (canon 1003)

checkpoints round1003 := roundSchedule from start_1003

theorem round_1003 : Round 1003 :=
  round_of_run rfl round1003_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1004 items, with the next item in the line. -/
def start_1004 : Level := feedIn (canon 1004)

checkpoints round1004 := roundSchedule from start_1004

theorem round_1004 : Round 1004 :=
  round_of_run rfl round1004_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1005 items, with the next item in the line. -/
def start_1005 : Level := feedIn (canon 1005)

checkpoints round1005 := roundSchedule from start_1005

theorem round_1005 : Round 1005 :=
  round_of_run rfl round1005_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1006 items, with the next item in the line. -/
def start_1006 : Level := feedIn (canon 1006)

checkpoints round1006 := roundSchedule from start_1006

theorem round_1006 : Round 1006 :=
  round_of_run rfl round1006_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1007 items, with the next item in the line. -/
def start_1007 : Level := feedIn (canon 1007)

checkpoints round1007 := roundSchedule from start_1007

theorem round_1007 : Round 1007 :=
  round_of_run rfl round1007_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1008 items, with the next item in the line. -/
def start_1008 : Level := feedIn (canon 1008)

checkpoints round1008 := roundSchedule from start_1008

theorem round_1008 : Round 1008 :=
  round_of_run rfl round1008_run (by circuit_decide) (by circuit_decide)

theorem rounds_993 (n : ℕ) (h1 : 993 ≤ n) (h2 : n < 1009) : Round n := by
  interval_cases n
  exacts [
    round_993, round_994, round_995, round_996, round_997, round_998, round_999, round_1000,
    round_1001, round_1002, round_1003, round_1004, round_1005, round_1006, round_1007, round_1008]

assert_standard_axioms rounds_993

end Redstone.Exhaustive.ItemSorter
