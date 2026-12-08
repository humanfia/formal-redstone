import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `945 ≤ n < 961` (`rounds_945`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 945 items, with the next item in the line. -/
def start_945 : Level := feedIn (canon 945)

checkpoints round945 := roundSchedule from start_945

theorem round_945 : Round 945 :=
  round_of_run rfl round945_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 946 items, with the next item in the line. -/
def start_946 : Level := feedIn (canon 946)

checkpoints round946 := roundSchedule from start_946

theorem round_946 : Round 946 :=
  round_of_run rfl round946_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 947 items, with the next item in the line. -/
def start_947 : Level := feedIn (canon 947)

checkpoints round947 := roundSchedule from start_947

theorem round_947 : Round 947 :=
  round_of_run rfl round947_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 948 items, with the next item in the line. -/
def start_948 : Level := feedIn (canon 948)

checkpoints round948 := roundSchedule from start_948

theorem round_948 : Round 948 :=
  round_of_run rfl round948_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 949 items, with the next item in the line. -/
def start_949 : Level := feedIn (canon 949)

checkpoints round949 := roundSchedule from start_949

theorem round_949 : Round 949 :=
  round_of_run rfl round949_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 950 items, with the next item in the line. -/
def start_950 : Level := feedIn (canon 950)

checkpoints round950 := roundSchedule from start_950

theorem round_950 : Round 950 :=
  round_of_run rfl round950_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 951 items, with the next item in the line. -/
def start_951 : Level := feedIn (canon 951)

checkpoints round951 := roundSchedule from start_951

theorem round_951 : Round 951 :=
  round_of_run rfl round951_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 952 items, with the next item in the line. -/
def start_952 : Level := feedIn (canon 952)

checkpoints round952 := roundSchedule from start_952

theorem round_952 : Round 952 :=
  round_of_run rfl round952_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 953 items, with the next item in the line. -/
def start_953 : Level := feedIn (canon 953)

checkpoints round953 := roundSchedule from start_953

theorem round_953 : Round 953 :=
  round_of_run rfl round953_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 954 items, with the next item in the line. -/
def start_954 : Level := feedIn (canon 954)

checkpoints round954 := roundSchedule from start_954

theorem round_954 : Round 954 :=
  round_of_run rfl round954_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 955 items, with the next item in the line. -/
def start_955 : Level := feedIn (canon 955)

checkpoints round955 := roundSchedule from start_955

theorem round_955 : Round 955 :=
  round_of_run rfl round955_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 956 items, with the next item in the line. -/
def start_956 : Level := feedIn (canon 956)

checkpoints round956 := roundSchedule from start_956

theorem round_956 : Round 956 :=
  round_of_run rfl round956_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 957 items, with the next item in the line. -/
def start_957 : Level := feedIn (canon 957)

checkpoints round957 := roundSchedule from start_957

theorem round_957 : Round 957 :=
  round_of_run rfl round957_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 958 items, with the next item in the line. -/
def start_958 : Level := feedIn (canon 958)

checkpoints round958 := roundSchedule from start_958

theorem round_958 : Round 958 :=
  round_of_run rfl round958_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 959 items, with the next item in the line. -/
def start_959 : Level := feedIn (canon 959)

checkpoints round959 := roundSchedule from start_959

theorem round_959 : Round 959 :=
  round_of_run rfl round959_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 960 items, with the next item in the line. -/
def start_960 : Level := feedIn (canon 960)

checkpoints round960 := roundSchedule from start_960

theorem round_960 : Round 960 :=
  round_of_run rfl round960_run (by circuit_decide) (by circuit_decide)

theorem rounds_945 (n : ℕ) (h1 : 945 ≤ n) (h2 : n < 961) : Round n := by
  interval_cases n
  exacts [
    round_945, round_946, round_947, round_948, round_949, round_950, round_951, round_952,
    round_953, round_954, round_955, round_956, round_957, round_958, round_959, round_960]

assert_standard_axioms rounds_945

end Redstone.Exhaustive.ItemSorter
