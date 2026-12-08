import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `24 ≤ j < 48` (`pulses_24`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 24 pulses. -/
def start_24 : Level := canon 24

checkpoints pulse24 := schedule from start_24

theorem pulse_24 : Pulse 24 :=
  pulse_of_run pulse24_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 25 pulses. -/
def start_25 : Level := canon 25

checkpoints pulse25 := schedule from start_25

theorem pulse_25 : Pulse 25 :=
  pulse_of_run pulse25_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 26 pulses. -/
def start_26 : Level := canon 26

checkpoints pulse26 := schedule from start_26

theorem pulse_26 : Pulse 26 :=
  pulse_of_run pulse26_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 27 pulses. -/
def start_27 : Level := canon 27

checkpoints pulse27 := schedule from start_27

theorem pulse_27 : Pulse 27 :=
  pulse_of_run pulse27_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 28 pulses. -/
def start_28 : Level := canon 28

checkpoints pulse28 := schedule from start_28

theorem pulse_28 : Pulse 28 :=
  pulse_of_run pulse28_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 29 pulses. -/
def start_29 : Level := canon 29

checkpoints pulse29 := schedule from start_29

theorem pulse_29 : Pulse 29 :=
  pulse_of_run pulse29_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 30 pulses. -/
def start_30 : Level := canon 30

checkpoints pulse30 := schedule from start_30

theorem pulse_30 : Pulse 30 :=
  pulse_of_run pulse30_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 31 pulses. -/
def start_31 : Level := canon 31

checkpoints pulse31 := schedule from start_31

theorem pulse_31 : Pulse 31 :=
  pulse_of_run pulse31_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 32 pulses. -/
def start_32 : Level := canon 32

checkpoints pulse32 := schedule from start_32

theorem pulse_32 : Pulse 32 :=
  pulse_of_run pulse32_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 33 pulses. -/
def start_33 : Level := canon 33

checkpoints pulse33 := schedule from start_33

theorem pulse_33 : Pulse 33 :=
  pulse_of_run pulse33_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 34 pulses. -/
def start_34 : Level := canon 34

checkpoints pulse34 := schedule from start_34

theorem pulse_34 : Pulse 34 :=
  pulse_of_run pulse34_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 35 pulses. -/
def start_35 : Level := canon 35

checkpoints pulse35 := schedule from start_35

theorem pulse_35 : Pulse 35 :=
  pulse_of_run pulse35_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 36 pulses. -/
def start_36 : Level := canon 36

checkpoints pulse36 := schedule from start_36

theorem pulse_36 : Pulse 36 :=
  pulse_of_run pulse36_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 37 pulses. -/
def start_37 : Level := canon 37

checkpoints pulse37 := schedule from start_37

theorem pulse_37 : Pulse 37 :=
  pulse_of_run pulse37_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 38 pulses. -/
def start_38 : Level := canon 38

checkpoints pulse38 := schedule from start_38

theorem pulse_38 : Pulse 38 :=
  pulse_of_run pulse38_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 39 pulses. -/
def start_39 : Level := canon 39

checkpoints pulse39 := schedule from start_39

theorem pulse_39 : Pulse 39 :=
  pulse_of_run pulse39_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 40 pulses. -/
def start_40 : Level := canon 40

checkpoints pulse40 := schedule from start_40

theorem pulse_40 : Pulse 40 :=
  pulse_of_run pulse40_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 41 pulses. -/
def start_41 : Level := canon 41

checkpoints pulse41 := schedule from start_41

theorem pulse_41 : Pulse 41 :=
  pulse_of_run pulse41_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 42 pulses. -/
def start_42 : Level := canon 42

checkpoints pulse42 := schedule from start_42

theorem pulse_42 : Pulse 42 :=
  pulse_of_run pulse42_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 43 pulses. -/
def start_43 : Level := canon 43

checkpoints pulse43 := schedule from start_43

theorem pulse_43 : Pulse 43 :=
  pulse_of_run pulse43_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 44 pulses. -/
def start_44 : Level := canon 44

checkpoints pulse44 := schedule from start_44

theorem pulse_44 : Pulse 44 :=
  pulse_of_run pulse44_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 45 pulses. -/
def start_45 : Level := canon 45

checkpoints pulse45 := schedule from start_45

theorem pulse_45 : Pulse 45 :=
  pulse_of_run pulse45_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 46 pulses. -/
def start_46 : Level := canon 46

checkpoints pulse46 := schedule from start_46

theorem pulse_46 : Pulse 46 :=
  pulse_of_run pulse46_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 47 pulses. -/
def start_47 : Level := canon 47

checkpoints pulse47 := schedule from start_47

theorem pulse_47 : Pulse 47 :=
  pulse_of_run pulse47_run (by circuit_decide) (by circuit_decide)

theorem pulses_24 (j : ℕ) (h1 : 24 ≤ j) (h2 : j < 48) : Pulse j := by
  interval_cases j
  exacts [
    pulse_24, pulse_25, pulse_26, pulse_27, pulse_28, pulse_29, pulse_30, pulse_31, pulse_32,
    pulse_33, pulse_34, pulse_35, pulse_36, pulse_37, pulse_38, pulse_39, pulse_40, pulse_41,
    pulse_42, pulse_43, pulse_44, pulse_45, pulse_46, pulse_47]

assert_standard_axioms pulses_24

end Redstone.Exhaustive.DropperTFF
