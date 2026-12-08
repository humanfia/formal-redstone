import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `929 ≤ n < 945` (`rounds_929`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 929 items, with the next item in the line. -/
def start_929 : Level := feedIn (canon 929)

checkpoints round929 := roundSchedule from start_929

theorem round_929 : Round 929 :=
  round_of_run rfl round929_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 930 items, with the next item in the line. -/
def start_930 : Level := feedIn (canon 930)

checkpoints round930 := roundSchedule from start_930

theorem round_930 : Round 930 :=
  round_of_run rfl round930_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 931 items, with the next item in the line. -/
def start_931 : Level := feedIn (canon 931)

checkpoints round931 := roundSchedule from start_931

theorem round_931 : Round 931 :=
  round_of_run rfl round931_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 932 items, with the next item in the line. -/
def start_932 : Level := feedIn (canon 932)

checkpoints round932 := roundSchedule from start_932

theorem round_932 : Round 932 :=
  round_of_run rfl round932_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 933 items, with the next item in the line. -/
def start_933 : Level := feedIn (canon 933)

checkpoints round933 := roundSchedule from start_933

theorem round_933 : Round 933 :=
  round_of_run rfl round933_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 934 items, with the next item in the line. -/
def start_934 : Level := feedIn (canon 934)

checkpoints round934 := roundSchedule from start_934

theorem round_934 : Round 934 :=
  round_of_run rfl round934_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 935 items, with the next item in the line. -/
def start_935 : Level := feedIn (canon 935)

checkpoints round935 := roundSchedule from start_935

theorem round_935 : Round 935 :=
  round_of_run rfl round935_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 936 items, with the next item in the line. -/
def start_936 : Level := feedIn (canon 936)

checkpoints round936 := roundSchedule from start_936

theorem round_936 : Round 936 :=
  round_of_run rfl round936_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 937 items, with the next item in the line. -/
def start_937 : Level := feedIn (canon 937)

checkpoints round937 := roundSchedule from start_937

theorem round_937 : Round 937 :=
  round_of_run rfl round937_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 938 items, with the next item in the line. -/
def start_938 : Level := feedIn (canon 938)

checkpoints round938 := roundSchedule from start_938

theorem round_938 : Round 938 :=
  round_of_run rfl round938_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 939 items, with the next item in the line. -/
def start_939 : Level := feedIn (canon 939)

checkpoints round939 := roundSchedule from start_939

theorem round_939 : Round 939 :=
  round_of_run rfl round939_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 940 items, with the next item in the line. -/
def start_940 : Level := feedIn (canon 940)

checkpoints round940 := roundSchedule from start_940

theorem round_940 : Round 940 :=
  round_of_run rfl round940_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 941 items, with the next item in the line. -/
def start_941 : Level := feedIn (canon 941)

checkpoints round941 := roundSchedule from start_941

theorem round_941 : Round 941 :=
  round_of_run rfl round941_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 942 items, with the next item in the line. -/
def start_942 : Level := feedIn (canon 942)

checkpoints round942 := roundSchedule from start_942

theorem round_942 : Round 942 :=
  round_of_run rfl round942_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 943 items, with the next item in the line. -/
def start_943 : Level := feedIn (canon 943)

checkpoints round943 := roundSchedule from start_943

theorem round_943 : Round 943 :=
  round_of_run rfl round943_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 944 items, with the next item in the line. -/
def start_944 : Level := feedIn (canon 944)

checkpoints round944 := roundSchedule from start_944

theorem round_944 : Round 944 :=
  round_of_run rfl round944_run (by circuit_decide) (by circuit_decide)

theorem rounds_929 (n : ℕ) (h1 : 929 ≤ n) (h2 : n < 945) : Round n := by
  interval_cases n
  exacts [
    round_929, round_930, round_931, round_932, round_933, round_934, round_935, round_936,
    round_937, round_938, round_939, round_940, round_941, round_942, round_943, round_944]

assert_standard_axioms rounds_929

end Redstone.Exhaustive.ItemSorter
