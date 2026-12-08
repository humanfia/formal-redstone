import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `865 ≤ n < 881` (`rounds_865`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 865 items, with the next item in the line. -/
def start_865 : Level := feedIn (canon 865)

checkpoints round865 := roundSchedule from start_865

theorem round_865 : Round 865 :=
  round_of_run rfl round865_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 866 items, with the next item in the line. -/
def start_866 : Level := feedIn (canon 866)

checkpoints round866 := roundSchedule from start_866

theorem round_866 : Round 866 :=
  round_of_run rfl round866_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 867 items, with the next item in the line. -/
def start_867 : Level := feedIn (canon 867)

checkpoints round867 := roundSchedule from start_867

theorem round_867 : Round 867 :=
  round_of_run rfl round867_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 868 items, with the next item in the line. -/
def start_868 : Level := feedIn (canon 868)

checkpoints round868 := roundSchedule from start_868

theorem round_868 : Round 868 :=
  round_of_run rfl round868_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 869 items, with the next item in the line. -/
def start_869 : Level := feedIn (canon 869)

checkpoints round869 := roundSchedule from start_869

theorem round_869 : Round 869 :=
  round_of_run rfl round869_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 870 items, with the next item in the line. -/
def start_870 : Level := feedIn (canon 870)

checkpoints round870 := roundSchedule from start_870

theorem round_870 : Round 870 :=
  round_of_run rfl round870_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 871 items, with the next item in the line. -/
def start_871 : Level := feedIn (canon 871)

checkpoints round871 := roundSchedule from start_871

theorem round_871 : Round 871 :=
  round_of_run rfl round871_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 872 items, with the next item in the line. -/
def start_872 : Level := feedIn (canon 872)

checkpoints round872 := roundSchedule from start_872

theorem round_872 : Round 872 :=
  round_of_run rfl round872_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 873 items, with the next item in the line. -/
def start_873 : Level := feedIn (canon 873)

checkpoints round873 := roundSchedule from start_873

theorem round_873 : Round 873 :=
  round_of_run rfl round873_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 874 items, with the next item in the line. -/
def start_874 : Level := feedIn (canon 874)

checkpoints round874 := roundSchedule from start_874

theorem round_874 : Round 874 :=
  round_of_run rfl round874_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 875 items, with the next item in the line. -/
def start_875 : Level := feedIn (canon 875)

checkpoints round875 := roundSchedule from start_875

theorem round_875 : Round 875 :=
  round_of_run rfl round875_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 876 items, with the next item in the line. -/
def start_876 : Level := feedIn (canon 876)

checkpoints round876 := roundSchedule from start_876

theorem round_876 : Round 876 :=
  round_of_run rfl round876_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 877 items, with the next item in the line. -/
def start_877 : Level := feedIn (canon 877)

checkpoints round877 := roundSchedule from start_877

theorem round_877 : Round 877 :=
  round_of_run rfl round877_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 878 items, with the next item in the line. -/
def start_878 : Level := feedIn (canon 878)

checkpoints round878 := roundSchedule from start_878

theorem round_878 : Round 878 :=
  round_of_run rfl round878_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 879 items, with the next item in the line. -/
def start_879 : Level := feedIn (canon 879)

checkpoints round879 := roundSchedule from start_879

theorem round_879 : Round 879 :=
  round_of_run rfl round879_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 880 items, with the next item in the line. -/
def start_880 : Level := feedIn (canon 880)

checkpoints round880 := roundSchedule from start_880

theorem round_880 : Round 880 :=
  round_of_run rfl round880_run (by circuit_decide) (by circuit_decide)

theorem rounds_865 (n : ℕ) (h1 : 865 ≤ n) (h2 : n < 881) : Round n := by
  interval_cases n
  exacts [
    round_865, round_866, round_867, round_868, round_869, round_870, round_871, round_872,
    round_873, round_874, round_875, round_876, round_877, round_878, round_879, round_880]

assert_standard_axioms rounds_865

end Redstone.Exhaustive.ItemSorter
