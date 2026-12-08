import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `864 ≤ j < 888` (`pulses_864`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 864 pulses. -/
def start_864 : Level := canon 864

checkpoints pulse864 := schedule from start_864

theorem pulse_864 : Pulse 864 :=
  pulse_of_run pulse864_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 865 pulses. -/
def start_865 : Level := canon 865

checkpoints pulse865 := schedule from start_865

theorem pulse_865 : Pulse 865 :=
  pulse_of_run pulse865_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 866 pulses. -/
def start_866 : Level := canon 866

checkpoints pulse866 := schedule from start_866

theorem pulse_866 : Pulse 866 :=
  pulse_of_run pulse866_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 867 pulses. -/
def start_867 : Level := canon 867

checkpoints pulse867 := schedule from start_867

theorem pulse_867 : Pulse 867 :=
  pulse_of_run pulse867_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 868 pulses. -/
def start_868 : Level := canon 868

checkpoints pulse868 := schedule from start_868

theorem pulse_868 : Pulse 868 :=
  pulse_of_run pulse868_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 869 pulses. -/
def start_869 : Level := canon 869

checkpoints pulse869 := schedule from start_869

theorem pulse_869 : Pulse 869 :=
  pulse_of_run pulse869_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 870 pulses. -/
def start_870 : Level := canon 870

checkpoints pulse870 := schedule from start_870

theorem pulse_870 : Pulse 870 :=
  pulse_of_run pulse870_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 871 pulses. -/
def start_871 : Level := canon 871

checkpoints pulse871 := schedule from start_871

theorem pulse_871 : Pulse 871 :=
  pulse_of_run pulse871_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 872 pulses. -/
def start_872 : Level := canon 872

checkpoints pulse872 := schedule from start_872

theorem pulse_872 : Pulse 872 :=
  pulse_of_run pulse872_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 873 pulses. -/
def start_873 : Level := canon 873

checkpoints pulse873 := schedule from start_873

theorem pulse_873 : Pulse 873 :=
  pulse_of_run pulse873_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 874 pulses. -/
def start_874 : Level := canon 874

checkpoints pulse874 := schedule from start_874

theorem pulse_874 : Pulse 874 :=
  pulse_of_run pulse874_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 875 pulses. -/
def start_875 : Level := canon 875

checkpoints pulse875 := schedule from start_875

theorem pulse_875 : Pulse 875 :=
  pulse_of_run pulse875_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 876 pulses. -/
def start_876 : Level := canon 876

checkpoints pulse876 := schedule from start_876

theorem pulse_876 : Pulse 876 :=
  pulse_of_run pulse876_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 877 pulses. -/
def start_877 : Level := canon 877

checkpoints pulse877 := schedule from start_877

theorem pulse_877 : Pulse 877 :=
  pulse_of_run pulse877_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 878 pulses. -/
def start_878 : Level := canon 878

checkpoints pulse878 := schedule from start_878

theorem pulse_878 : Pulse 878 :=
  pulse_of_run pulse878_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 879 pulses. -/
def start_879 : Level := canon 879

checkpoints pulse879 := schedule from start_879

theorem pulse_879 : Pulse 879 :=
  pulse_of_run pulse879_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 880 pulses. -/
def start_880 : Level := canon 880

checkpoints pulse880 := schedule from start_880

theorem pulse_880 : Pulse 880 :=
  pulse_of_run pulse880_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 881 pulses. -/
def start_881 : Level := canon 881

checkpoints pulse881 := schedule from start_881

theorem pulse_881 : Pulse 881 :=
  pulse_of_run pulse881_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 882 pulses. -/
def start_882 : Level := canon 882

checkpoints pulse882 := schedule from start_882

theorem pulse_882 : Pulse 882 :=
  pulse_of_run pulse882_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 883 pulses. -/
def start_883 : Level := canon 883

checkpoints pulse883 := schedule from start_883

theorem pulse_883 : Pulse 883 :=
  pulse_of_run pulse883_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 884 pulses. -/
def start_884 : Level := canon 884

checkpoints pulse884 := schedule from start_884

theorem pulse_884 : Pulse 884 :=
  pulse_of_run pulse884_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 885 pulses. -/
def start_885 : Level := canon 885

checkpoints pulse885 := schedule from start_885

theorem pulse_885 : Pulse 885 :=
  pulse_of_run pulse885_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 886 pulses. -/
def start_886 : Level := canon 886

checkpoints pulse886 := schedule from start_886

theorem pulse_886 : Pulse 886 :=
  pulse_of_run pulse886_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 887 pulses. -/
def start_887 : Level := canon 887

checkpoints pulse887 := schedule from start_887

theorem pulse_887 : Pulse 887 :=
  pulse_of_run pulse887_run (by circuit_decide) (by circuit_decide)

theorem pulses_864 (j : ℕ) (h1 : 864 ≤ j) (h2 : j < 888) : Pulse j := by
  interval_cases j
  exacts [
    pulse_864, pulse_865, pulse_866, pulse_867, pulse_868, pulse_869, pulse_870, pulse_871,
    pulse_872, pulse_873, pulse_874, pulse_875, pulse_876, pulse_877, pulse_878, pulse_879,
    pulse_880, pulse_881, pulse_882, pulse_883, pulse_884, pulse_885, pulse_886, pulse_887]

assert_standard_axioms pulses_864

end Redstone.Exhaustive.DropperTFF
