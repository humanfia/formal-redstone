import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `72 ≤ j < 96` (`pulses_72`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 72 pulses. -/
def start_72 : Level := canon 72

checkpoints pulse72 := schedule from start_72

theorem pulse_72 : Pulse 72 :=
  pulse_of_run pulse72_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 73 pulses. -/
def start_73 : Level := canon 73

checkpoints pulse73 := schedule from start_73

theorem pulse_73 : Pulse 73 :=
  pulse_of_run pulse73_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 74 pulses. -/
def start_74 : Level := canon 74

checkpoints pulse74 := schedule from start_74

theorem pulse_74 : Pulse 74 :=
  pulse_of_run pulse74_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 75 pulses. -/
def start_75 : Level := canon 75

checkpoints pulse75 := schedule from start_75

theorem pulse_75 : Pulse 75 :=
  pulse_of_run pulse75_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 76 pulses. -/
def start_76 : Level := canon 76

checkpoints pulse76 := schedule from start_76

theorem pulse_76 : Pulse 76 :=
  pulse_of_run pulse76_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 77 pulses. -/
def start_77 : Level := canon 77

checkpoints pulse77 := schedule from start_77

theorem pulse_77 : Pulse 77 :=
  pulse_of_run pulse77_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 78 pulses. -/
def start_78 : Level := canon 78

checkpoints pulse78 := schedule from start_78

theorem pulse_78 : Pulse 78 :=
  pulse_of_run pulse78_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 79 pulses. -/
def start_79 : Level := canon 79

checkpoints pulse79 := schedule from start_79

theorem pulse_79 : Pulse 79 :=
  pulse_of_run pulse79_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 80 pulses. -/
def start_80 : Level := canon 80

checkpoints pulse80 := schedule from start_80

theorem pulse_80 : Pulse 80 :=
  pulse_of_run pulse80_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 81 pulses. -/
def start_81 : Level := canon 81

checkpoints pulse81 := schedule from start_81

theorem pulse_81 : Pulse 81 :=
  pulse_of_run pulse81_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 82 pulses. -/
def start_82 : Level := canon 82

checkpoints pulse82 := schedule from start_82

theorem pulse_82 : Pulse 82 :=
  pulse_of_run pulse82_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 83 pulses. -/
def start_83 : Level := canon 83

checkpoints pulse83 := schedule from start_83

theorem pulse_83 : Pulse 83 :=
  pulse_of_run pulse83_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 84 pulses. -/
def start_84 : Level := canon 84

checkpoints pulse84 := schedule from start_84

theorem pulse_84 : Pulse 84 :=
  pulse_of_run pulse84_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 85 pulses. -/
def start_85 : Level := canon 85

checkpoints pulse85 := schedule from start_85

theorem pulse_85 : Pulse 85 :=
  pulse_of_run pulse85_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 86 pulses. -/
def start_86 : Level := canon 86

checkpoints pulse86 := schedule from start_86

theorem pulse_86 : Pulse 86 :=
  pulse_of_run pulse86_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 87 pulses. -/
def start_87 : Level := canon 87

checkpoints pulse87 := schedule from start_87

theorem pulse_87 : Pulse 87 :=
  pulse_of_run pulse87_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 88 pulses. -/
def start_88 : Level := canon 88

checkpoints pulse88 := schedule from start_88

theorem pulse_88 : Pulse 88 :=
  pulse_of_run pulse88_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 89 pulses. -/
def start_89 : Level := canon 89

checkpoints pulse89 := schedule from start_89

theorem pulse_89 : Pulse 89 :=
  pulse_of_run pulse89_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 90 pulses. -/
def start_90 : Level := canon 90

checkpoints pulse90 := schedule from start_90

theorem pulse_90 : Pulse 90 :=
  pulse_of_run pulse90_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 91 pulses. -/
def start_91 : Level := canon 91

checkpoints pulse91 := schedule from start_91

theorem pulse_91 : Pulse 91 :=
  pulse_of_run pulse91_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 92 pulses. -/
def start_92 : Level := canon 92

checkpoints pulse92 := schedule from start_92

theorem pulse_92 : Pulse 92 :=
  pulse_of_run pulse92_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 93 pulses. -/
def start_93 : Level := canon 93

checkpoints pulse93 := schedule from start_93

theorem pulse_93 : Pulse 93 :=
  pulse_of_run pulse93_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 94 pulses. -/
def start_94 : Level := canon 94

checkpoints pulse94 := schedule from start_94

theorem pulse_94 : Pulse 94 :=
  pulse_of_run pulse94_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 95 pulses. -/
def start_95 : Level := canon 95

checkpoints pulse95 := schedule from start_95

theorem pulse_95 : Pulse 95 :=
  pulse_of_run pulse95_run (by circuit_decide) (by circuit_decide)

theorem pulses_72 (j : ℕ) (h1 : 72 ≤ j) (h2 : j < 96) : Pulse j := by
  interval_cases j
  exacts [
    pulse_72, pulse_73, pulse_74, pulse_75, pulse_76, pulse_77, pulse_78, pulse_79, pulse_80,
    pulse_81, pulse_82, pulse_83, pulse_84, pulse_85, pulse_86, pulse_87, pulse_88, pulse_89,
    pulse_90, pulse_91, pulse_92, pulse_93, pulse_94, pulse_95]

assert_standard_axioms pulses_72

end Redstone.Exhaustive.DropperTFF
