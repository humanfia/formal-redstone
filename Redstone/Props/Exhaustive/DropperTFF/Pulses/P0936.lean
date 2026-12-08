import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `936 ≤ j < 960` (`pulses_936`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 936 pulses. -/
def start_936 : Level := canon 936

checkpoints pulse936 := schedule from start_936

theorem pulse_936 : Pulse 936 :=
  pulse_of_run pulse936_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 937 pulses. -/
def start_937 : Level := canon 937

checkpoints pulse937 := schedule from start_937

theorem pulse_937 : Pulse 937 :=
  pulse_of_run pulse937_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 938 pulses. -/
def start_938 : Level := canon 938

checkpoints pulse938 := schedule from start_938

theorem pulse_938 : Pulse 938 :=
  pulse_of_run pulse938_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 939 pulses. -/
def start_939 : Level := canon 939

checkpoints pulse939 := schedule from start_939

theorem pulse_939 : Pulse 939 :=
  pulse_of_run pulse939_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 940 pulses. -/
def start_940 : Level := canon 940

checkpoints pulse940 := schedule from start_940

theorem pulse_940 : Pulse 940 :=
  pulse_of_run pulse940_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 941 pulses. -/
def start_941 : Level := canon 941

checkpoints pulse941 := schedule from start_941

theorem pulse_941 : Pulse 941 :=
  pulse_of_run pulse941_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 942 pulses. -/
def start_942 : Level := canon 942

checkpoints pulse942 := schedule from start_942

theorem pulse_942 : Pulse 942 :=
  pulse_of_run pulse942_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 943 pulses. -/
def start_943 : Level := canon 943

checkpoints pulse943 := schedule from start_943

theorem pulse_943 : Pulse 943 :=
  pulse_of_run pulse943_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 944 pulses. -/
def start_944 : Level := canon 944

checkpoints pulse944 := schedule from start_944

theorem pulse_944 : Pulse 944 :=
  pulse_of_run pulse944_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 945 pulses. -/
def start_945 : Level := canon 945

checkpoints pulse945 := schedule from start_945

theorem pulse_945 : Pulse 945 :=
  pulse_of_run pulse945_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 946 pulses. -/
def start_946 : Level := canon 946

checkpoints pulse946 := schedule from start_946

theorem pulse_946 : Pulse 946 :=
  pulse_of_run pulse946_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 947 pulses. -/
def start_947 : Level := canon 947

checkpoints pulse947 := schedule from start_947

theorem pulse_947 : Pulse 947 :=
  pulse_of_run pulse947_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 948 pulses. -/
def start_948 : Level := canon 948

checkpoints pulse948 := schedule from start_948

theorem pulse_948 : Pulse 948 :=
  pulse_of_run pulse948_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 949 pulses. -/
def start_949 : Level := canon 949

checkpoints pulse949 := schedule from start_949

theorem pulse_949 : Pulse 949 :=
  pulse_of_run pulse949_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 950 pulses. -/
def start_950 : Level := canon 950

checkpoints pulse950 := schedule from start_950

theorem pulse_950 : Pulse 950 :=
  pulse_of_run pulse950_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 951 pulses. -/
def start_951 : Level := canon 951

checkpoints pulse951 := schedule from start_951

theorem pulse_951 : Pulse 951 :=
  pulse_of_run pulse951_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 952 pulses. -/
def start_952 : Level := canon 952

checkpoints pulse952 := schedule from start_952

theorem pulse_952 : Pulse 952 :=
  pulse_of_run pulse952_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 953 pulses. -/
def start_953 : Level := canon 953

checkpoints pulse953 := schedule from start_953

theorem pulse_953 : Pulse 953 :=
  pulse_of_run pulse953_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 954 pulses. -/
def start_954 : Level := canon 954

checkpoints pulse954 := schedule from start_954

theorem pulse_954 : Pulse 954 :=
  pulse_of_run pulse954_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 955 pulses. -/
def start_955 : Level := canon 955

checkpoints pulse955 := schedule from start_955

theorem pulse_955 : Pulse 955 :=
  pulse_of_run pulse955_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 956 pulses. -/
def start_956 : Level := canon 956

checkpoints pulse956 := schedule from start_956

theorem pulse_956 : Pulse 956 :=
  pulse_of_run pulse956_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 957 pulses. -/
def start_957 : Level := canon 957

checkpoints pulse957 := schedule from start_957

theorem pulse_957 : Pulse 957 :=
  pulse_of_run pulse957_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 958 pulses. -/
def start_958 : Level := canon 958

checkpoints pulse958 := schedule from start_958

theorem pulse_958 : Pulse 958 :=
  pulse_of_run pulse958_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 959 pulses. -/
def start_959 : Level := canon 959

checkpoints pulse959 := schedule from start_959

theorem pulse_959 : Pulse 959 :=
  pulse_of_run pulse959_run (by circuit_decide) (by circuit_decide)

theorem pulses_936 (j : ℕ) (h1 : 936 ≤ j) (h2 : j < 960) : Pulse j := by
  interval_cases j
  exacts [
    pulse_936, pulse_937, pulse_938, pulse_939, pulse_940, pulse_941, pulse_942, pulse_943,
    pulse_944, pulse_945, pulse_946, pulse_947, pulse_948, pulse_949, pulse_950, pulse_951,
    pulse_952, pulse_953, pulse_954, pulse_955, pulse_956, pulse_957, pulse_958, pulse_959]

assert_standard_axioms pulses_936

end Redstone.Exhaustive.DropperTFF
