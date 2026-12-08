import Redstone.Props.Exhaustive.ItemSorter.Basic

/-! The item sorter: the rounds from `canon n` for `881 ≤ n < 897` (`rounds_881`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- The sorter after 881 items, with the next item in the line. -/
def start_881 : Level := feedIn (canon 881)

checkpoints round881 := roundSchedule from start_881

theorem round_881 : Round 881 :=
  round_of_run rfl round881_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 882 items, with the next item in the line. -/
def start_882 : Level := feedIn (canon 882)

checkpoints round882 := roundSchedule from start_882

theorem round_882 : Round 882 :=
  round_of_run rfl round882_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 883 items, with the next item in the line. -/
def start_883 : Level := feedIn (canon 883)

checkpoints round883 := roundSchedule from start_883

theorem round_883 : Round 883 :=
  round_of_run rfl round883_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 884 items, with the next item in the line. -/
def start_884 : Level := feedIn (canon 884)

checkpoints round884 := roundSchedule from start_884

theorem round_884 : Round 884 :=
  round_of_run rfl round884_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 885 items, with the next item in the line. -/
def start_885 : Level := feedIn (canon 885)

checkpoints round885 := roundSchedule from start_885

theorem round_885 : Round 885 :=
  round_of_run rfl round885_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 886 items, with the next item in the line. -/
def start_886 : Level := feedIn (canon 886)

checkpoints round886 := roundSchedule from start_886

theorem round_886 : Round 886 :=
  round_of_run rfl round886_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 887 items, with the next item in the line. -/
def start_887 : Level := feedIn (canon 887)

checkpoints round887 := roundSchedule from start_887

theorem round_887 : Round 887 :=
  round_of_run rfl round887_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 888 items, with the next item in the line. -/
def start_888 : Level := feedIn (canon 888)

checkpoints round888 := roundSchedule from start_888

theorem round_888 : Round 888 :=
  round_of_run rfl round888_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 889 items, with the next item in the line. -/
def start_889 : Level := feedIn (canon 889)

checkpoints round889 := roundSchedule from start_889

theorem round_889 : Round 889 :=
  round_of_run rfl round889_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 890 items, with the next item in the line. -/
def start_890 : Level := feedIn (canon 890)

checkpoints round890 := roundSchedule from start_890

theorem round_890 : Round 890 :=
  round_of_run rfl round890_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 891 items, with the next item in the line. -/
def start_891 : Level := feedIn (canon 891)

checkpoints round891 := roundSchedule from start_891

theorem round_891 : Round 891 :=
  round_of_run rfl round891_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 892 items, with the next item in the line. -/
def start_892 : Level := feedIn (canon 892)

checkpoints round892 := roundSchedule from start_892

theorem round_892 : Round 892 :=
  round_of_run rfl round892_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 893 items, with the next item in the line. -/
def start_893 : Level := feedIn (canon 893)

checkpoints round893 := roundSchedule from start_893

theorem round_893 : Round 893 :=
  round_of_run rfl round893_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 894 items, with the next item in the line. -/
def start_894 : Level := feedIn (canon 894)

checkpoints round894 := roundSchedule from start_894

theorem round_894 : Round 894 :=
  round_of_run rfl round894_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 895 items, with the next item in the line. -/
def start_895 : Level := feedIn (canon 895)

checkpoints round895 := roundSchedule from start_895

theorem round_895 : Round 895 :=
  round_of_run rfl round895_run (by circuit_decide) (by circuit_decide)

/-- The sorter after 896 items, with the next item in the line. -/
def start_896 : Level := feedIn (canon 896)

checkpoints round896 := roundSchedule from start_896

theorem round_896 : Round 896 :=
  round_of_run rfl round896_run (by circuit_decide) (by circuit_decide)

theorem rounds_881 (n : ℕ) (h1 : 881 ≤ n) (h2 : n < 897) : Round n := by
  interval_cases n
  exacts [
    round_881, round_882, round_883, round_884, round_885, round_886, round_887, round_888,
    round_889, round_890, round_891, round_892, round_893, round_894, round_895, round_896]

assert_standard_axioms rounds_881

end Redstone.Exhaustive.ItemSorter
