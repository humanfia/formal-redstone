import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `912 ≤ j < 936` (`pulses_912`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 912 pulses. -/
def start_912 : Level := canon 912

checkpoints pulse912 := schedule from start_912

theorem pulse_912 : Pulse 912 :=
  pulse_of_run pulse912_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 913 pulses. -/
def start_913 : Level := canon 913

checkpoints pulse913 := schedule from start_913

theorem pulse_913 : Pulse 913 :=
  pulse_of_run pulse913_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 914 pulses. -/
def start_914 : Level := canon 914

checkpoints pulse914 := schedule from start_914

theorem pulse_914 : Pulse 914 :=
  pulse_of_run pulse914_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 915 pulses. -/
def start_915 : Level := canon 915

checkpoints pulse915 := schedule from start_915

theorem pulse_915 : Pulse 915 :=
  pulse_of_run pulse915_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 916 pulses. -/
def start_916 : Level := canon 916

checkpoints pulse916 := schedule from start_916

theorem pulse_916 : Pulse 916 :=
  pulse_of_run pulse916_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 917 pulses. -/
def start_917 : Level := canon 917

checkpoints pulse917 := schedule from start_917

theorem pulse_917 : Pulse 917 :=
  pulse_of_run pulse917_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 918 pulses. -/
def start_918 : Level := canon 918

checkpoints pulse918 := schedule from start_918

theorem pulse_918 : Pulse 918 :=
  pulse_of_run pulse918_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 919 pulses. -/
def start_919 : Level := canon 919

checkpoints pulse919 := schedule from start_919

theorem pulse_919 : Pulse 919 :=
  pulse_of_run pulse919_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 920 pulses. -/
def start_920 : Level := canon 920

checkpoints pulse920 := schedule from start_920

theorem pulse_920 : Pulse 920 :=
  pulse_of_run pulse920_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 921 pulses. -/
def start_921 : Level := canon 921

checkpoints pulse921 := schedule from start_921

theorem pulse_921 : Pulse 921 :=
  pulse_of_run pulse921_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 922 pulses. -/
def start_922 : Level := canon 922

checkpoints pulse922 := schedule from start_922

theorem pulse_922 : Pulse 922 :=
  pulse_of_run pulse922_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 923 pulses. -/
def start_923 : Level := canon 923

checkpoints pulse923 := schedule from start_923

theorem pulse_923 : Pulse 923 :=
  pulse_of_run pulse923_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 924 pulses. -/
def start_924 : Level := canon 924

checkpoints pulse924 := schedule from start_924

theorem pulse_924 : Pulse 924 :=
  pulse_of_run pulse924_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 925 pulses. -/
def start_925 : Level := canon 925

checkpoints pulse925 := schedule from start_925

theorem pulse_925 : Pulse 925 :=
  pulse_of_run pulse925_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 926 pulses. -/
def start_926 : Level := canon 926

checkpoints pulse926 := schedule from start_926

theorem pulse_926 : Pulse 926 :=
  pulse_of_run pulse926_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 927 pulses. -/
def start_927 : Level := canon 927

checkpoints pulse927 := schedule from start_927

theorem pulse_927 : Pulse 927 :=
  pulse_of_run pulse927_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 928 pulses. -/
def start_928 : Level := canon 928

checkpoints pulse928 := schedule from start_928

theorem pulse_928 : Pulse 928 :=
  pulse_of_run pulse928_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 929 pulses. -/
def start_929 : Level := canon 929

checkpoints pulse929 := schedule from start_929

theorem pulse_929 : Pulse 929 :=
  pulse_of_run pulse929_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 930 pulses. -/
def start_930 : Level := canon 930

checkpoints pulse930 := schedule from start_930

theorem pulse_930 : Pulse 930 :=
  pulse_of_run pulse930_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 931 pulses. -/
def start_931 : Level := canon 931

checkpoints pulse931 := schedule from start_931

theorem pulse_931 : Pulse 931 :=
  pulse_of_run pulse931_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 932 pulses. -/
def start_932 : Level := canon 932

checkpoints pulse932 := schedule from start_932

theorem pulse_932 : Pulse 932 :=
  pulse_of_run pulse932_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 933 pulses. -/
def start_933 : Level := canon 933

checkpoints pulse933 := schedule from start_933

theorem pulse_933 : Pulse 933 :=
  pulse_of_run pulse933_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 934 pulses. -/
def start_934 : Level := canon 934

checkpoints pulse934 := schedule from start_934

theorem pulse_934 : Pulse 934 :=
  pulse_of_run pulse934_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 935 pulses. -/
def start_935 : Level := canon 935

checkpoints pulse935 := schedule from start_935

theorem pulse_935 : Pulse 935 :=
  pulse_of_run pulse935_run (by circuit_decide) (by circuit_decide)

theorem pulses_912 (j : ℕ) (h1 : 912 ≤ j) (h2 : j < 936) : Pulse j := by
  interval_cases j
  exacts [
    pulse_912, pulse_913, pulse_914, pulse_915, pulse_916, pulse_917, pulse_918, pulse_919,
    pulse_920, pulse_921, pulse_922, pulse_923, pulse_924, pulse_925, pulse_926, pulse_927,
    pulse_928, pulse_929, pulse_930, pulse_931, pulse_932, pulse_933, pulse_934, pulse_935]

assert_standard_axioms pulses_912

end Redstone.Exhaustive.DropperTFF
