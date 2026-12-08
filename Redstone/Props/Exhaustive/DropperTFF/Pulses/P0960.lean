import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `960 ≤ j < 984` (`pulses_960`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 960 pulses. -/
def start_960 : Level := canon 960

checkpoints pulse960 := schedule from start_960

theorem pulse_960 : Pulse 960 :=
  pulse_of_run pulse960_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 961 pulses. -/
def start_961 : Level := canon 961

checkpoints pulse961 := schedule from start_961

theorem pulse_961 : Pulse 961 :=
  pulse_of_run pulse961_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 962 pulses. -/
def start_962 : Level := canon 962

checkpoints pulse962 := schedule from start_962

theorem pulse_962 : Pulse 962 :=
  pulse_of_run pulse962_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 963 pulses. -/
def start_963 : Level := canon 963

checkpoints pulse963 := schedule from start_963

theorem pulse_963 : Pulse 963 :=
  pulse_of_run pulse963_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 964 pulses. -/
def start_964 : Level := canon 964

checkpoints pulse964 := schedule from start_964

theorem pulse_964 : Pulse 964 :=
  pulse_of_run pulse964_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 965 pulses. -/
def start_965 : Level := canon 965

checkpoints pulse965 := schedule from start_965

theorem pulse_965 : Pulse 965 :=
  pulse_of_run pulse965_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 966 pulses. -/
def start_966 : Level := canon 966

checkpoints pulse966 := schedule from start_966

theorem pulse_966 : Pulse 966 :=
  pulse_of_run pulse966_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 967 pulses. -/
def start_967 : Level := canon 967

checkpoints pulse967 := schedule from start_967

theorem pulse_967 : Pulse 967 :=
  pulse_of_run pulse967_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 968 pulses. -/
def start_968 : Level := canon 968

checkpoints pulse968 := schedule from start_968

theorem pulse_968 : Pulse 968 :=
  pulse_of_run pulse968_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 969 pulses. -/
def start_969 : Level := canon 969

checkpoints pulse969 := schedule from start_969

theorem pulse_969 : Pulse 969 :=
  pulse_of_run pulse969_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 970 pulses. -/
def start_970 : Level := canon 970

checkpoints pulse970 := schedule from start_970

theorem pulse_970 : Pulse 970 :=
  pulse_of_run pulse970_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 971 pulses. -/
def start_971 : Level := canon 971

checkpoints pulse971 := schedule from start_971

theorem pulse_971 : Pulse 971 :=
  pulse_of_run pulse971_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 972 pulses. -/
def start_972 : Level := canon 972

checkpoints pulse972 := schedule from start_972

theorem pulse_972 : Pulse 972 :=
  pulse_of_run pulse972_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 973 pulses. -/
def start_973 : Level := canon 973

checkpoints pulse973 := schedule from start_973

theorem pulse_973 : Pulse 973 :=
  pulse_of_run pulse973_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 974 pulses. -/
def start_974 : Level := canon 974

checkpoints pulse974 := schedule from start_974

theorem pulse_974 : Pulse 974 :=
  pulse_of_run pulse974_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 975 pulses. -/
def start_975 : Level := canon 975

checkpoints pulse975 := schedule from start_975

theorem pulse_975 : Pulse 975 :=
  pulse_of_run pulse975_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 976 pulses. -/
def start_976 : Level := canon 976

checkpoints pulse976 := schedule from start_976

theorem pulse_976 : Pulse 976 :=
  pulse_of_run pulse976_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 977 pulses. -/
def start_977 : Level := canon 977

checkpoints pulse977 := schedule from start_977

theorem pulse_977 : Pulse 977 :=
  pulse_of_run pulse977_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 978 pulses. -/
def start_978 : Level := canon 978

checkpoints pulse978 := schedule from start_978

theorem pulse_978 : Pulse 978 :=
  pulse_of_run pulse978_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 979 pulses. -/
def start_979 : Level := canon 979

checkpoints pulse979 := schedule from start_979

theorem pulse_979 : Pulse 979 :=
  pulse_of_run pulse979_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 980 pulses. -/
def start_980 : Level := canon 980

checkpoints pulse980 := schedule from start_980

theorem pulse_980 : Pulse 980 :=
  pulse_of_run pulse980_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 981 pulses. -/
def start_981 : Level := canon 981

checkpoints pulse981 := schedule from start_981

theorem pulse_981 : Pulse 981 :=
  pulse_of_run pulse981_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 982 pulses. -/
def start_982 : Level := canon 982

checkpoints pulse982 := schedule from start_982

theorem pulse_982 : Pulse 982 :=
  pulse_of_run pulse982_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 983 pulses. -/
def start_983 : Level := canon 983

checkpoints pulse983 := schedule from start_983

theorem pulse_983 : Pulse 983 :=
  pulse_of_run pulse983_run (by circuit_decide) (by circuit_decide)

theorem pulses_960 (j : ℕ) (h1 : 960 ≤ j) (h2 : j < 984) : Pulse j := by
  interval_cases j
  exacts [
    pulse_960, pulse_961, pulse_962, pulse_963, pulse_964, pulse_965, pulse_966, pulse_967,
    pulse_968, pulse_969, pulse_970, pulse_971, pulse_972, pulse_973, pulse_974, pulse_975,
    pulse_976, pulse_977, pulse_978, pulse_979, pulse_980, pulse_981, pulse_982, pulse_983]

assert_standard_axioms pulses_960

end Redstone.Exhaustive.DropperTFF
