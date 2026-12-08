import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `96 ≤ j < 120` (`pulses_96`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 96 pulses. -/
def start_96 : Level := canon 96

checkpoints pulse96 := schedule from start_96

theorem pulse_96 : Pulse 96 :=
  pulse_of_run pulse96_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 97 pulses. -/
def start_97 : Level := canon 97

checkpoints pulse97 := schedule from start_97

theorem pulse_97 : Pulse 97 :=
  pulse_of_run pulse97_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 98 pulses. -/
def start_98 : Level := canon 98

checkpoints pulse98 := schedule from start_98

theorem pulse_98 : Pulse 98 :=
  pulse_of_run pulse98_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 99 pulses. -/
def start_99 : Level := canon 99

checkpoints pulse99 := schedule from start_99

theorem pulse_99 : Pulse 99 :=
  pulse_of_run pulse99_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 100 pulses. -/
def start_100 : Level := canon 100

checkpoints pulse100 := schedule from start_100

theorem pulse_100 : Pulse 100 :=
  pulse_of_run pulse100_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 101 pulses. -/
def start_101 : Level := canon 101

checkpoints pulse101 := schedule from start_101

theorem pulse_101 : Pulse 101 :=
  pulse_of_run pulse101_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 102 pulses. -/
def start_102 : Level := canon 102

checkpoints pulse102 := schedule from start_102

theorem pulse_102 : Pulse 102 :=
  pulse_of_run pulse102_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 103 pulses. -/
def start_103 : Level := canon 103

checkpoints pulse103 := schedule from start_103

theorem pulse_103 : Pulse 103 :=
  pulse_of_run pulse103_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 104 pulses. -/
def start_104 : Level := canon 104

checkpoints pulse104 := schedule from start_104

theorem pulse_104 : Pulse 104 :=
  pulse_of_run pulse104_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 105 pulses. -/
def start_105 : Level := canon 105

checkpoints pulse105 := schedule from start_105

theorem pulse_105 : Pulse 105 :=
  pulse_of_run pulse105_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 106 pulses. -/
def start_106 : Level := canon 106

checkpoints pulse106 := schedule from start_106

theorem pulse_106 : Pulse 106 :=
  pulse_of_run pulse106_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 107 pulses. -/
def start_107 : Level := canon 107

checkpoints pulse107 := schedule from start_107

theorem pulse_107 : Pulse 107 :=
  pulse_of_run pulse107_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 108 pulses. -/
def start_108 : Level := canon 108

checkpoints pulse108 := schedule from start_108

theorem pulse_108 : Pulse 108 :=
  pulse_of_run pulse108_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 109 pulses. -/
def start_109 : Level := canon 109

checkpoints pulse109 := schedule from start_109

theorem pulse_109 : Pulse 109 :=
  pulse_of_run pulse109_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 110 pulses. -/
def start_110 : Level := canon 110

checkpoints pulse110 := schedule from start_110

theorem pulse_110 : Pulse 110 :=
  pulse_of_run pulse110_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 111 pulses. -/
def start_111 : Level := canon 111

checkpoints pulse111 := schedule from start_111

theorem pulse_111 : Pulse 111 :=
  pulse_of_run pulse111_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 112 pulses. -/
def start_112 : Level := canon 112

checkpoints pulse112 := schedule from start_112

theorem pulse_112 : Pulse 112 :=
  pulse_of_run pulse112_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 113 pulses. -/
def start_113 : Level := canon 113

checkpoints pulse113 := schedule from start_113

theorem pulse_113 : Pulse 113 :=
  pulse_of_run pulse113_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 114 pulses. -/
def start_114 : Level := canon 114

checkpoints pulse114 := schedule from start_114

theorem pulse_114 : Pulse 114 :=
  pulse_of_run pulse114_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 115 pulses. -/
def start_115 : Level := canon 115

checkpoints pulse115 := schedule from start_115

theorem pulse_115 : Pulse 115 :=
  pulse_of_run pulse115_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 116 pulses. -/
def start_116 : Level := canon 116

checkpoints pulse116 := schedule from start_116

theorem pulse_116 : Pulse 116 :=
  pulse_of_run pulse116_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 117 pulses. -/
def start_117 : Level := canon 117

checkpoints pulse117 := schedule from start_117

theorem pulse_117 : Pulse 117 :=
  pulse_of_run pulse117_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 118 pulses. -/
def start_118 : Level := canon 118

checkpoints pulse118 := schedule from start_118

theorem pulse_118 : Pulse 118 :=
  pulse_of_run pulse118_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 119 pulses. -/
def start_119 : Level := canon 119

checkpoints pulse119 := schedule from start_119

theorem pulse_119 : Pulse 119 :=
  pulse_of_run pulse119_run (by circuit_decide) (by circuit_decide)

theorem pulses_96 (j : ℕ) (h1 : 96 ≤ j) (h2 : j < 120) : Pulse j := by
  interval_cases j
  exacts [
    pulse_96, pulse_97, pulse_98, pulse_99, pulse_100, pulse_101, pulse_102, pulse_103, pulse_104,
    pulse_105, pulse_106, pulse_107, pulse_108, pulse_109, pulse_110, pulse_111, pulse_112,
    pulse_113, pulse_114, pulse_115, pulse_116, pulse_117, pulse_118, pulse_119]

assert_standard_axioms pulses_96

end Redstone.Exhaustive.DropperTFF
