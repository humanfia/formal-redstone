import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `0 ≤ j < 24` (`pulses_0`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 0 pulses. -/
def start_0 : Level := canon 0

checkpoints pulse0 := schedule from start_0

theorem pulse_0 : Pulse 0 :=
  pulse_of_run pulse0_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 1 pulse. -/
def start_1 : Level := canon 1

checkpoints pulse1 := schedule from start_1

theorem pulse_1 : Pulse 1 :=
  pulse_of_run pulse1_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 2 pulses. -/
def start_2 : Level := canon 2

checkpoints pulse2 := schedule from start_2

theorem pulse_2 : Pulse 2 :=
  pulse_of_run pulse2_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 3 pulses. -/
def start_3 : Level := canon 3

checkpoints pulse3 := schedule from start_3

theorem pulse_3 : Pulse 3 :=
  pulse_of_run pulse3_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 4 pulses. -/
def start_4 : Level := canon 4

checkpoints pulse4 := schedule from start_4

theorem pulse_4 : Pulse 4 :=
  pulse_of_run pulse4_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 5 pulses. -/
def start_5 : Level := canon 5

checkpoints pulse5 := schedule from start_5

theorem pulse_5 : Pulse 5 :=
  pulse_of_run pulse5_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 6 pulses. -/
def start_6 : Level := canon 6

checkpoints pulse6 := schedule from start_6

theorem pulse_6 : Pulse 6 :=
  pulse_of_run pulse6_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 7 pulses. -/
def start_7 : Level := canon 7

checkpoints pulse7 := schedule from start_7

theorem pulse_7 : Pulse 7 :=
  pulse_of_run pulse7_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 8 pulses. -/
def start_8 : Level := canon 8

checkpoints pulse8 := schedule from start_8

theorem pulse_8 : Pulse 8 :=
  pulse_of_run pulse8_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 9 pulses. -/
def start_9 : Level := canon 9

checkpoints pulse9 := schedule from start_9

theorem pulse_9 : Pulse 9 :=
  pulse_of_run pulse9_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 10 pulses. -/
def start_10 : Level := canon 10

checkpoints pulse10 := schedule from start_10

theorem pulse_10 : Pulse 10 :=
  pulse_of_run pulse10_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 11 pulses. -/
def start_11 : Level := canon 11

checkpoints pulse11 := schedule from start_11

theorem pulse_11 : Pulse 11 :=
  pulse_of_run pulse11_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 12 pulses. -/
def start_12 : Level := canon 12

checkpoints pulse12 := schedule from start_12

theorem pulse_12 : Pulse 12 :=
  pulse_of_run pulse12_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 13 pulses. -/
def start_13 : Level := canon 13

checkpoints pulse13 := schedule from start_13

theorem pulse_13 : Pulse 13 :=
  pulse_of_run pulse13_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 14 pulses. -/
def start_14 : Level := canon 14

checkpoints pulse14 := schedule from start_14

theorem pulse_14 : Pulse 14 :=
  pulse_of_run pulse14_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 15 pulses. -/
def start_15 : Level := canon 15

checkpoints pulse15 := schedule from start_15

theorem pulse_15 : Pulse 15 :=
  pulse_of_run pulse15_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 16 pulses. -/
def start_16 : Level := canon 16

checkpoints pulse16 := schedule from start_16

theorem pulse_16 : Pulse 16 :=
  pulse_of_run pulse16_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 17 pulses. -/
def start_17 : Level := canon 17

checkpoints pulse17 := schedule from start_17

theorem pulse_17 : Pulse 17 :=
  pulse_of_run pulse17_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 18 pulses. -/
def start_18 : Level := canon 18

checkpoints pulse18 := schedule from start_18

theorem pulse_18 : Pulse 18 :=
  pulse_of_run pulse18_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 19 pulses. -/
def start_19 : Level := canon 19

checkpoints pulse19 := schedule from start_19

theorem pulse_19 : Pulse 19 :=
  pulse_of_run pulse19_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 20 pulses. -/
def start_20 : Level := canon 20

checkpoints pulse20 := schedule from start_20

theorem pulse_20 : Pulse 20 :=
  pulse_of_run pulse20_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 21 pulses. -/
def start_21 : Level := canon 21

checkpoints pulse21 := schedule from start_21

theorem pulse_21 : Pulse 21 :=
  pulse_of_run pulse21_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 22 pulses. -/
def start_22 : Level := canon 22

checkpoints pulse22 := schedule from start_22

theorem pulse_22 : Pulse 22 :=
  pulse_of_run pulse22_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 23 pulses. -/
def start_23 : Level := canon 23

checkpoints pulse23 := schedule from start_23

theorem pulse_23 : Pulse 23 :=
  pulse_of_run pulse23_run (by circuit_decide) (by circuit_decide)

theorem pulses_0 (j : ℕ) (h1 : 0 ≤ j) (h2 : j < 24) : Pulse j := by
  interval_cases j
  exacts [
    pulse_0, pulse_1, pulse_2, pulse_3, pulse_4, pulse_5, pulse_6, pulse_7, pulse_8, pulse_9,
    pulse_10, pulse_11, pulse_12, pulse_13, pulse_14, pulse_15, pulse_16, pulse_17, pulse_18,
    pulse_19, pulse_20, pulse_21, pulse_22, pulse_23]

assert_standard_axioms pulses_0

end Redstone.Exhaustive.DropperTFF
