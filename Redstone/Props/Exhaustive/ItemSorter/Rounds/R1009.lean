import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `1009 ≤ n < 1025` (`rounds_1009`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 1009 items, with the next item in the line. -/
def start_1009 : Level := feedIn (canon 1009)

checkpoints round1009 := roundSchedule from start_1009

theorem round_1009 : Round 1009 :=
  round_of_run rfl round1009_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1010 items, with the next item in the line. -/
def start_1010 : Level := feedIn (canon 1010)

checkpoints round1010 := roundSchedule from start_1010

theorem round_1010 : Round 1010 :=
  round_of_run rfl round1010_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1011 items, with the next item in the line. -/
def start_1011 : Level := feedIn (canon 1011)

checkpoints round1011 := roundSchedule from start_1011

theorem round_1011 : Round 1011 :=
  round_of_run rfl round1011_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1012 items, with the next item in the line. -/
def start_1012 : Level := feedIn (canon 1012)

checkpoints round1012 := roundSchedule from start_1012

theorem round_1012 : Round 1012 :=
  round_of_run rfl round1012_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1013 items, with the next item in the line. -/
def start_1013 : Level := feedIn (canon 1013)

checkpoints round1013 := roundSchedule from start_1013

theorem round_1013 : Round 1013 :=
  round_of_run rfl round1013_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1014 items, with the next item in the line. -/
def start_1014 : Level := feedIn (canon 1014)

checkpoints round1014 := roundSchedule from start_1014

theorem round_1014 : Round 1014 :=
  round_of_run rfl round1014_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1015 items, with the next item in the line. -/
def start_1015 : Level := feedIn (canon 1015)

checkpoints round1015 := roundSchedule from start_1015

theorem round_1015 : Round 1015 :=
  round_of_run rfl round1015_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1016 items, with the next item in the line. -/
def start_1016 : Level := feedIn (canon 1016)

checkpoints round1016 := roundSchedule from start_1016

theorem round_1016 : Round 1016 :=
  round_of_run rfl round1016_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1017 items, with the next item in the line. -/
def start_1017 : Level := feedIn (canon 1017)

checkpoints round1017 := roundSchedule from start_1017

theorem round_1017 : Round 1017 :=
  round_of_run rfl round1017_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1018 items, with the next item in the line. -/
def start_1018 : Level := feedIn (canon 1018)

checkpoints round1018 := roundSchedule from start_1018

theorem round_1018 : Round 1018 :=
  round_of_run rfl round1018_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1019 items, with the next item in the line. -/
def start_1019 : Level := feedIn (canon 1019)

checkpoints round1019 := roundSchedule from start_1019

theorem round_1019 : Round 1019 :=
  round_of_run rfl round1019_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1020 items, with the next item in the line. -/
def start_1020 : Level := feedIn (canon 1020)

checkpoints round1020 := roundSchedule from start_1020

theorem round_1020 : Round 1020 :=
  round_of_run rfl round1020_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1021 items, with the next item in the line. -/
def start_1021 : Level := feedIn (canon 1021)

checkpoints round1021 := roundSchedule from start_1021

theorem round_1021 : Round 1021 :=
  round_of_run rfl round1021_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1022 items, with the next item in the line. -/
def start_1022 : Level := feedIn (canon 1022)

checkpoints round1022 := roundSchedule from start_1022

theorem round_1022 : Round 1022 :=
  round_of_run rfl round1022_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1023 items, with the next item in the line. -/
def start_1023 : Level := feedIn (canon 1023)

checkpoints round1023 := roundSchedule from start_1023

theorem round_1023 : Round 1023 :=
  round_of_run rfl round1023_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 1024 items, with the next item in the line. -/
def start_1024 : Level := feedIn (canon 1024)

checkpoints round1024 := roundSchedule from start_1024

theorem round_1024 : Round 1024 :=
  round_of_run rfl round1024_run (by circuit_decide) (by circuit_decide)

theorem rounds_1009 (n : ℕ) (h1 : 1009 ≤ n) (h2 : n < 1025) : Round n := by
  interval_cases n
  exacts [
    round_1009, round_1010, round_1011, round_1012, round_1013, round_1014, round_1015, round_1016,
    round_1017, round_1018, round_1019, round_1020, round_1021, round_1022, round_1023, round_1024]

assert_standard_axioms rounds_1009

end Redstone.Exhaustive.ItemSorter
