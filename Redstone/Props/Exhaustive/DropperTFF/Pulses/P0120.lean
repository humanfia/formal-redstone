import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `120 ≤ j < 144` (`pulses_120`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 120 pulses. -/
def start_120 : Level := canon 120

checkpoints pulse120 := schedule from start_120

theorem pulse_120 : Pulse 120 :=
  pulse_of_run pulse120_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 121 pulses. -/
def start_121 : Level := canon 121

checkpoints pulse121 := schedule from start_121

theorem pulse_121 : Pulse 121 :=
  pulse_of_run pulse121_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 122 pulses. -/
def start_122 : Level := canon 122

checkpoints pulse122 := schedule from start_122

theorem pulse_122 : Pulse 122 :=
  pulse_of_run pulse122_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 123 pulses. -/
def start_123 : Level := canon 123

checkpoints pulse123 := schedule from start_123

theorem pulse_123 : Pulse 123 :=
  pulse_of_run pulse123_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 124 pulses. -/
def start_124 : Level := canon 124

checkpoints pulse124 := schedule from start_124

theorem pulse_124 : Pulse 124 :=
  pulse_of_run pulse124_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 125 pulses. -/
def start_125 : Level := canon 125

checkpoints pulse125 := schedule from start_125

theorem pulse_125 : Pulse 125 :=
  pulse_of_run pulse125_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 126 pulses. -/
def start_126 : Level := canon 126

checkpoints pulse126 := schedule from start_126

theorem pulse_126 : Pulse 126 :=
  pulse_of_run pulse126_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 127 pulses. -/
def start_127 : Level := canon 127

checkpoints pulse127 := schedule from start_127

theorem pulse_127 : Pulse 127 :=
  pulse_of_run pulse127_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 128 pulses. -/
def start_128 : Level := canon 128

checkpoints pulse128 := schedule from start_128

theorem pulse_128 : Pulse 128 :=
  pulse_of_run pulse128_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 129 pulses. -/
def start_129 : Level := canon 129

checkpoints pulse129 := schedule from start_129

theorem pulse_129 : Pulse 129 :=
  pulse_of_run pulse129_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 130 pulses. -/
def start_130 : Level := canon 130

checkpoints pulse130 := schedule from start_130

theorem pulse_130 : Pulse 130 :=
  pulse_of_run pulse130_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 131 pulses. -/
def start_131 : Level := canon 131

checkpoints pulse131 := schedule from start_131

theorem pulse_131 : Pulse 131 :=
  pulse_of_run pulse131_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 132 pulses. -/
def start_132 : Level := canon 132

checkpoints pulse132 := schedule from start_132

theorem pulse_132 : Pulse 132 :=
  pulse_of_run pulse132_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 133 pulses. -/
def start_133 : Level := canon 133

checkpoints pulse133 := schedule from start_133

theorem pulse_133 : Pulse 133 :=
  pulse_of_run pulse133_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 134 pulses. -/
def start_134 : Level := canon 134

checkpoints pulse134 := schedule from start_134

theorem pulse_134 : Pulse 134 :=
  pulse_of_run pulse134_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 135 pulses. -/
def start_135 : Level := canon 135

checkpoints pulse135 := schedule from start_135

theorem pulse_135 : Pulse 135 :=
  pulse_of_run pulse135_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 136 pulses. -/
def start_136 : Level := canon 136

checkpoints pulse136 := schedule from start_136

theorem pulse_136 : Pulse 136 :=
  pulse_of_run pulse136_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 137 pulses. -/
def start_137 : Level := canon 137

checkpoints pulse137 := schedule from start_137

theorem pulse_137 : Pulse 137 :=
  pulse_of_run pulse137_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 138 pulses. -/
def start_138 : Level := canon 138

checkpoints pulse138 := schedule from start_138

theorem pulse_138 : Pulse 138 :=
  pulse_of_run pulse138_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 139 pulses. -/
def start_139 : Level := canon 139

checkpoints pulse139 := schedule from start_139

theorem pulse_139 : Pulse 139 :=
  pulse_of_run pulse139_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 140 pulses. -/
def start_140 : Level := canon 140

checkpoints pulse140 := schedule from start_140

theorem pulse_140 : Pulse 140 :=
  pulse_of_run pulse140_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 141 pulses. -/
def start_141 : Level := canon 141

checkpoints pulse141 := schedule from start_141

theorem pulse_141 : Pulse 141 :=
  pulse_of_run pulse141_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 142 pulses. -/
def start_142 : Level := canon 142

checkpoints pulse142 := schedule from start_142

theorem pulse_142 : Pulse 142 :=
  pulse_of_run pulse142_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 143 pulses. -/
def start_143 : Level := canon 143

checkpoints pulse143 := schedule from start_143

theorem pulse_143 : Pulse 143 :=
  pulse_of_run pulse143_run (by circuit_decide) (by circuit_decide)

theorem pulses_120 (j : ℕ) (h1 : 120 ≤ j) (h2 : j < 144) : Pulse j := by
  interval_cases j
  exacts [
    pulse_120, pulse_121, pulse_122, pulse_123, pulse_124, pulse_125, pulse_126, pulse_127,
    pulse_128, pulse_129, pulse_130, pulse_131, pulse_132, pulse_133, pulse_134, pulse_135,
    pulse_136, pulse_137, pulse_138, pulse_139, pulse_140, pulse_141, pulse_142, pulse_143]

assert_standard_axioms pulses_120

end Redstone.Exhaustive.DropperTFF
