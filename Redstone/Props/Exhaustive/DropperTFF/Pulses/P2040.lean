import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `2040 ≤ j < 2048` (`pulses_2040`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 2040 pulses. -/
def start_2040 : Level := canon 2040

checkpoints pulse2040 := schedule from start_2040

theorem pulse_2040 : Pulse 2040 :=
  pulse_of_run pulse2040_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2041 pulses. -/
def start_2041 : Level := canon 2041

checkpoints pulse2041 := schedule from start_2041

theorem pulse_2041 : Pulse 2041 :=
  pulse_of_run pulse2041_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2042 pulses. -/
def start_2042 : Level := canon 2042

checkpoints pulse2042 := schedule from start_2042

theorem pulse_2042 : Pulse 2042 :=
  pulse_of_run pulse2042_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2043 pulses. -/
def start_2043 : Level := canon 2043

checkpoints pulse2043 := schedule from start_2043

theorem pulse_2043 : Pulse 2043 :=
  pulse_of_run pulse2043_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2044 pulses. -/
def start_2044 : Level := canon 2044

checkpoints pulse2044 := schedule from start_2044

theorem pulse_2044 : Pulse 2044 :=
  pulse_of_run pulse2044_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2045 pulses. -/
def start_2045 : Level := canon 2045

checkpoints pulse2045 := schedule from start_2045

theorem pulse_2045 : Pulse 2045 :=
  pulse_of_run pulse2045_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2046 pulses. -/
def start_2046 : Level := canon 2046

checkpoints pulse2046 := schedule from start_2046

theorem pulse_2046 : Pulse 2046 :=
  pulse_of_run pulse2046_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2047 pulses. -/
def start_2047 : Level := canon 2047

checkpoints pulse2047 := schedule from start_2047

theorem pulse_2047 : Pulse 2047 :=
  pulse_of_run pulse2047_run (by circuit_decide) (by circuit_decide)

theorem pulses_2040 (j : ℕ) (h1 : 2040 ≤ j) (h2 : j < 2048) : Pulse j := by
  interval_cases j
  exacts [
    pulse_2040, pulse_2041, pulse_2042, pulse_2043, pulse_2044, pulse_2045, pulse_2046, pulse_2047]

assert_standard_axioms pulses_2040

end Redstone.Exhaustive.DropperTFF
