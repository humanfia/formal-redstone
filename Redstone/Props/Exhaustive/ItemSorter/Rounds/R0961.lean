import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `961 ≤ n < 977` (`rounds_961`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 961 items, with the next item in the line. -/
def start_961 : Level := feedIn (canon 961)

checkpoints round961 := roundSchedule from start_961

theorem round_961 : Round 961 :=
  round_of_run rfl round961_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 962 items, with the next item in the line. -/
def start_962 : Level := feedIn (canon 962)

checkpoints round962 := roundSchedule from start_962

theorem round_962 : Round 962 :=
  round_of_run rfl round962_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 963 items, with the next item in the line. -/
def start_963 : Level := feedIn (canon 963)

checkpoints round963 := roundSchedule from start_963

theorem round_963 : Round 963 :=
  round_of_run rfl round963_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 964 items, with the next item in the line. -/
def start_964 : Level := feedIn (canon 964)

checkpoints round964 := roundSchedule from start_964

theorem round_964 : Round 964 :=
  round_of_run rfl round964_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 965 items, with the next item in the line. -/
def start_965 : Level := feedIn (canon 965)

checkpoints round965 := roundSchedule from start_965

theorem round_965 : Round 965 :=
  round_of_run rfl round965_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 966 items, with the next item in the line. -/
def start_966 : Level := feedIn (canon 966)

checkpoints round966 := roundSchedule from start_966

theorem round_966 : Round 966 :=
  round_of_run rfl round966_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 967 items, with the next item in the line. -/
def start_967 : Level := feedIn (canon 967)

checkpoints round967 := roundSchedule from start_967

theorem round_967 : Round 967 :=
  round_of_run rfl round967_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 968 items, with the next item in the line. -/
def start_968 : Level := feedIn (canon 968)

checkpoints round968 := roundSchedule from start_968

theorem round_968 : Round 968 :=
  round_of_run rfl round968_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 969 items, with the next item in the line. -/
def start_969 : Level := feedIn (canon 969)

checkpoints round969 := roundSchedule from start_969

theorem round_969 : Round 969 :=
  round_of_run rfl round969_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 970 items, with the next item in the line. -/
def start_970 : Level := feedIn (canon 970)

checkpoints round970 := roundSchedule from start_970

theorem round_970 : Round 970 :=
  round_of_run rfl round970_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 971 items, with the next item in the line. -/
def start_971 : Level := feedIn (canon 971)

checkpoints round971 := roundSchedule from start_971

theorem round_971 : Round 971 :=
  round_of_run rfl round971_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 972 items, with the next item in the line. -/
def start_972 : Level := feedIn (canon 972)

checkpoints round972 := roundSchedule from start_972

theorem round_972 : Round 972 :=
  round_of_run rfl round972_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 973 items, with the next item in the line. -/
def start_973 : Level := feedIn (canon 973)

checkpoints round973 := roundSchedule from start_973

theorem round_973 : Round 973 :=
  round_of_run rfl round973_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 974 items, with the next item in the line. -/
def start_974 : Level := feedIn (canon 974)

checkpoints round974 := roundSchedule from start_974

theorem round_974 : Round 974 :=
  round_of_run rfl round974_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 975 items, with the next item in the line. -/
def start_975 : Level := feedIn (canon 975)

checkpoints round975 := roundSchedule from start_975

theorem round_975 : Round 975 :=
  round_of_run rfl round975_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 976 items, with the next item in the line. -/
def start_976 : Level := feedIn (canon 976)

checkpoints round976 := roundSchedule from start_976

theorem round_976 : Round 976 :=
  round_of_run rfl round976_run (by circuit_decide) (by circuit_decide)

theorem rounds_961 (n : ℕ) (h1 : 961 ≤ n) (h2 : n < 977) : Round n := by
  interval_cases n
  exacts [
    round_961, round_962, round_963, round_964, round_965, round_966, round_967, round_968,
    round_969, round_970, round_971, round_972, round_973, round_974, round_975, round_976]

assert_standard_axioms rounds_961

end Redstone.Exhaustive.ItemSorter
