import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `144 ≤ j < 168` (`pulses_144`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 144 pulses. -/
def start_144 : Level := canon 144

checkpoints pulse144 := schedule from start_144

theorem pulse_144 : Pulse 144 :=
  pulse_of_run pulse144_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 145 pulses. -/
def start_145 : Level := canon 145

checkpoints pulse145 := schedule from start_145

theorem pulse_145 : Pulse 145 :=
  pulse_of_run pulse145_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 146 pulses. -/
def start_146 : Level := canon 146

checkpoints pulse146 := schedule from start_146

theorem pulse_146 : Pulse 146 :=
  pulse_of_run pulse146_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 147 pulses. -/
def start_147 : Level := canon 147

checkpoints pulse147 := schedule from start_147

theorem pulse_147 : Pulse 147 :=
  pulse_of_run pulse147_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 148 pulses. -/
def start_148 : Level := canon 148

checkpoints pulse148 := schedule from start_148

theorem pulse_148 : Pulse 148 :=
  pulse_of_run pulse148_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 149 pulses. -/
def start_149 : Level := canon 149

checkpoints pulse149 := schedule from start_149

theorem pulse_149 : Pulse 149 :=
  pulse_of_run pulse149_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 150 pulses. -/
def start_150 : Level := canon 150

checkpoints pulse150 := schedule from start_150

theorem pulse_150 : Pulse 150 :=
  pulse_of_run pulse150_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 151 pulses. -/
def start_151 : Level := canon 151

checkpoints pulse151 := schedule from start_151

theorem pulse_151 : Pulse 151 :=
  pulse_of_run pulse151_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 152 pulses. -/
def start_152 : Level := canon 152

checkpoints pulse152 := schedule from start_152

theorem pulse_152 : Pulse 152 :=
  pulse_of_run pulse152_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 153 pulses. -/
def start_153 : Level := canon 153

checkpoints pulse153 := schedule from start_153

theorem pulse_153 : Pulse 153 :=
  pulse_of_run pulse153_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 154 pulses. -/
def start_154 : Level := canon 154

checkpoints pulse154 := schedule from start_154

theorem pulse_154 : Pulse 154 :=
  pulse_of_run pulse154_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 155 pulses. -/
def start_155 : Level := canon 155

checkpoints pulse155 := schedule from start_155

theorem pulse_155 : Pulse 155 :=
  pulse_of_run pulse155_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 156 pulses. -/
def start_156 : Level := canon 156

checkpoints pulse156 := schedule from start_156

theorem pulse_156 : Pulse 156 :=
  pulse_of_run pulse156_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 157 pulses. -/
def start_157 : Level := canon 157

checkpoints pulse157 := schedule from start_157

theorem pulse_157 : Pulse 157 :=
  pulse_of_run pulse157_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 158 pulses. -/
def start_158 : Level := canon 158

checkpoints pulse158 := schedule from start_158

theorem pulse_158 : Pulse 158 :=
  pulse_of_run pulse158_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 159 pulses. -/
def start_159 : Level := canon 159

checkpoints pulse159 := schedule from start_159

theorem pulse_159 : Pulse 159 :=
  pulse_of_run pulse159_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 160 pulses. -/
def start_160 : Level := canon 160

checkpoints pulse160 := schedule from start_160

theorem pulse_160 : Pulse 160 :=
  pulse_of_run pulse160_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 161 pulses. -/
def start_161 : Level := canon 161

checkpoints pulse161 := schedule from start_161

theorem pulse_161 : Pulse 161 :=
  pulse_of_run pulse161_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 162 pulses. -/
def start_162 : Level := canon 162

checkpoints pulse162 := schedule from start_162

theorem pulse_162 : Pulse 162 :=
  pulse_of_run pulse162_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 163 pulses. -/
def start_163 : Level := canon 163

checkpoints pulse163 := schedule from start_163

theorem pulse_163 : Pulse 163 :=
  pulse_of_run pulse163_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 164 pulses. -/
def start_164 : Level := canon 164

checkpoints pulse164 := schedule from start_164

theorem pulse_164 : Pulse 164 :=
  pulse_of_run pulse164_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 165 pulses. -/
def start_165 : Level := canon 165

checkpoints pulse165 := schedule from start_165

theorem pulse_165 : Pulse 165 :=
  pulse_of_run pulse165_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 166 pulses. -/
def start_166 : Level := canon 166

checkpoints pulse166 := schedule from start_166

theorem pulse_166 : Pulse 166 :=
  pulse_of_run pulse166_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 167 pulses. -/
def start_167 : Level := canon 167

checkpoints pulse167 := schedule from start_167

theorem pulse_167 : Pulse 167 :=
  pulse_of_run pulse167_run (by circuit_decide) (by circuit_decide)

theorem pulses_144 (j : ℕ) (h1 : 144 ≤ j) (h2 : j < 168) : Pulse j := by
  interval_cases j
  exacts [
    pulse_144, pulse_145, pulse_146, pulse_147, pulse_148, pulse_149, pulse_150, pulse_151,
    pulse_152, pulse_153, pulse_154, pulse_155, pulse_156, pulse_157, pulse_158, pulse_159,
    pulse_160, pulse_161, pulse_162, pulse_163, pulse_164, pulse_165, pulse_166, pulse_167]

assert_standard_axioms pulses_144

end Redstone.Exhaustive.DropperTFF
