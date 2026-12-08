import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `977 ≤ n < 993` (`rounds_977`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 977 items, with the next item in the line. -/
def start_977 : Level := feedIn (canon 977)

checkpoints round977 := roundSchedule from start_977

theorem round_977 : Round 977 :=
  round_of_run rfl round977_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 978 items, with the next item in the line. -/
def start_978 : Level := feedIn (canon 978)

checkpoints round978 := roundSchedule from start_978

theorem round_978 : Round 978 :=
  round_of_run rfl round978_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 979 items, with the next item in the line. -/
def start_979 : Level := feedIn (canon 979)

checkpoints round979 := roundSchedule from start_979

theorem round_979 : Round 979 :=
  round_of_run rfl round979_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 980 items, with the next item in the line. -/
def start_980 : Level := feedIn (canon 980)

checkpoints round980 := roundSchedule from start_980

theorem round_980 : Round 980 :=
  round_of_run rfl round980_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 981 items, with the next item in the line. -/
def start_981 : Level := feedIn (canon 981)

checkpoints round981 := roundSchedule from start_981

theorem round_981 : Round 981 :=
  round_of_run rfl round981_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 982 items, with the next item in the line. -/
def start_982 : Level := feedIn (canon 982)

checkpoints round982 := roundSchedule from start_982

theorem round_982 : Round 982 :=
  round_of_run rfl round982_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 983 items, with the next item in the line. -/
def start_983 : Level := feedIn (canon 983)

checkpoints round983 := roundSchedule from start_983

theorem round_983 : Round 983 :=
  round_of_run rfl round983_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 984 items, with the next item in the line. -/
def start_984 : Level := feedIn (canon 984)

checkpoints round984 := roundSchedule from start_984

theorem round_984 : Round 984 :=
  round_of_run rfl round984_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 985 items, with the next item in the line. -/
def start_985 : Level := feedIn (canon 985)

checkpoints round985 := roundSchedule from start_985

theorem round_985 : Round 985 :=
  round_of_run rfl round985_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 986 items, with the next item in the line. -/
def start_986 : Level := feedIn (canon 986)

checkpoints round986 := roundSchedule from start_986

theorem round_986 : Round 986 :=
  round_of_run rfl round986_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 987 items, with the next item in the line. -/
def start_987 : Level := feedIn (canon 987)

checkpoints round987 := roundSchedule from start_987

theorem round_987 : Round 987 :=
  round_of_run rfl round987_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 988 items, with the next item in the line. -/
def start_988 : Level := feedIn (canon 988)

checkpoints round988 := roundSchedule from start_988

theorem round_988 : Round 988 :=
  round_of_run rfl round988_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 989 items, with the next item in the line. -/
def start_989 : Level := feedIn (canon 989)

checkpoints round989 := roundSchedule from start_989

theorem round_989 : Round 989 :=
  round_of_run rfl round989_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 990 items, with the next item in the line. -/
def start_990 : Level := feedIn (canon 990)

checkpoints round990 := roundSchedule from start_990

theorem round_990 : Round 990 :=
  round_of_run rfl round990_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 991 items, with the next item in the line. -/
def start_991 : Level := feedIn (canon 991)

checkpoints round991 := roundSchedule from start_991

theorem round_991 : Round 991 :=
  round_of_run rfl round991_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 992 items, with the next item in the line. -/
def start_992 : Level := feedIn (canon 992)

checkpoints round992 := roundSchedule from start_992

theorem round_992 : Round 992 :=
  round_of_run rfl round992_run (by circuit_decide) (by circuit_decide)

theorem rounds_977 (n : ℕ) (h1 : 977 ≤ n) (h2 : n < 993) : Round n := by
  interval_cases n
  exacts [
    round_977, round_978, round_979, round_980, round_981, round_982, round_983, round_984,
    round_985, round_986, round_987, round_988, round_989, round_990, round_991, round_992]

assert_standard_axioms rounds_977

end Redstone.Exhaustive.ItemSorter
