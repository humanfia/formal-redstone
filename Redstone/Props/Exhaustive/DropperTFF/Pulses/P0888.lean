import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `888 ≤ j < 912` (`pulses_888`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 888 pulses. -/
def start_888 : Level := canon 888

checkpoints pulse888 := schedule from start_888

theorem pulse_888 : Pulse 888 :=
  pulse_of_run pulse888_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 889 pulses. -/
def start_889 : Level := canon 889

checkpoints pulse889 := schedule from start_889

theorem pulse_889 : Pulse 889 :=
  pulse_of_run pulse889_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 890 pulses. -/
def start_890 : Level := canon 890

checkpoints pulse890 := schedule from start_890

theorem pulse_890 : Pulse 890 :=
  pulse_of_run pulse890_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 891 pulses. -/
def start_891 : Level := canon 891

checkpoints pulse891 := schedule from start_891

theorem pulse_891 : Pulse 891 :=
  pulse_of_run pulse891_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 892 pulses. -/
def start_892 : Level := canon 892

checkpoints pulse892 := schedule from start_892

theorem pulse_892 : Pulse 892 :=
  pulse_of_run pulse892_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 893 pulses. -/
def start_893 : Level := canon 893

checkpoints pulse893 := schedule from start_893

theorem pulse_893 : Pulse 893 :=
  pulse_of_run pulse893_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 894 pulses. -/
def start_894 : Level := canon 894

checkpoints pulse894 := schedule from start_894

theorem pulse_894 : Pulse 894 :=
  pulse_of_run pulse894_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 895 pulses. -/
def start_895 : Level := canon 895

checkpoints pulse895 := schedule from start_895

theorem pulse_895 : Pulse 895 :=
  pulse_of_run pulse895_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 896 pulses. -/
def start_896 : Level := canon 896

checkpoints pulse896 := schedule from start_896

theorem pulse_896 : Pulse 896 :=
  pulse_of_run pulse896_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 897 pulses. -/
def start_897 : Level := canon 897

checkpoints pulse897 := schedule from start_897

theorem pulse_897 : Pulse 897 :=
  pulse_of_run pulse897_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 898 pulses. -/
def start_898 : Level := canon 898

checkpoints pulse898 := schedule from start_898

theorem pulse_898 : Pulse 898 :=
  pulse_of_run pulse898_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 899 pulses. -/
def start_899 : Level := canon 899

checkpoints pulse899 := schedule from start_899

theorem pulse_899 : Pulse 899 :=
  pulse_of_run pulse899_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 900 pulses. -/
def start_900 : Level := canon 900

checkpoints pulse900 := schedule from start_900

theorem pulse_900 : Pulse 900 :=
  pulse_of_run pulse900_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 901 pulses. -/
def start_901 : Level := canon 901

checkpoints pulse901 := schedule from start_901

theorem pulse_901 : Pulse 901 :=
  pulse_of_run pulse901_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 902 pulses. -/
def start_902 : Level := canon 902

checkpoints pulse902 := schedule from start_902

theorem pulse_902 : Pulse 902 :=
  pulse_of_run pulse902_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 903 pulses. -/
def start_903 : Level := canon 903

checkpoints pulse903 := schedule from start_903

theorem pulse_903 : Pulse 903 :=
  pulse_of_run pulse903_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 904 pulses. -/
def start_904 : Level := canon 904

checkpoints pulse904 := schedule from start_904

theorem pulse_904 : Pulse 904 :=
  pulse_of_run pulse904_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 905 pulses. -/
def start_905 : Level := canon 905

checkpoints pulse905 := schedule from start_905

theorem pulse_905 : Pulse 905 :=
  pulse_of_run pulse905_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 906 pulses. -/
def start_906 : Level := canon 906

checkpoints pulse906 := schedule from start_906

theorem pulse_906 : Pulse 906 :=
  pulse_of_run pulse906_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 907 pulses. -/
def start_907 : Level := canon 907

checkpoints pulse907 := schedule from start_907

theorem pulse_907 : Pulse 907 :=
  pulse_of_run pulse907_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 908 pulses. -/
def start_908 : Level := canon 908

checkpoints pulse908 := schedule from start_908

theorem pulse_908 : Pulse 908 :=
  pulse_of_run pulse908_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 909 pulses. -/
def start_909 : Level := canon 909

checkpoints pulse909 := schedule from start_909

theorem pulse_909 : Pulse 909 :=
  pulse_of_run pulse909_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 910 pulses. -/
def start_910 : Level := canon 910

checkpoints pulse910 := schedule from start_910

theorem pulse_910 : Pulse 910 :=
  pulse_of_run pulse910_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 911 pulses. -/
def start_911 : Level := canon 911

checkpoints pulse911 := schedule from start_911

theorem pulse_911 : Pulse 911 :=
  pulse_of_run pulse911_run (by circuit_decide) (by circuit_decide)

theorem pulses_888 (j : ℕ) (h1 : 888 ≤ j) (h2 : j < 912) : Pulse j := by
  interval_cases j
  exacts [
    pulse_888, pulse_889, pulse_890, pulse_891, pulse_892, pulse_893, pulse_894, pulse_895,
    pulse_896, pulse_897, pulse_898, pulse_899, pulse_900, pulse_901, pulse_902, pulse_903,
    pulse_904, pulse_905, pulse_906, pulse_907, pulse_908, pulse_909, pulse_910, pulse_911]

assert_standard_axioms pulses_888

end Redstone.Exhaustive.DropperTFF
