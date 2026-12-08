import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `168 ≤ j < 192` (`pulses_168`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 168 pulses. -/
def start_168 : Level := canon 168

checkpoints pulse168 := schedule from start_168

theorem pulse_168 : Pulse 168 :=
  pulse_of_run pulse168_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 169 pulses. -/
def start_169 : Level := canon 169

checkpoints pulse169 := schedule from start_169

theorem pulse_169 : Pulse 169 :=
  pulse_of_run pulse169_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 170 pulses. -/
def start_170 : Level := canon 170

checkpoints pulse170 := schedule from start_170

theorem pulse_170 : Pulse 170 :=
  pulse_of_run pulse170_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 171 pulses. -/
def start_171 : Level := canon 171

checkpoints pulse171 := schedule from start_171

theorem pulse_171 : Pulse 171 :=
  pulse_of_run pulse171_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 172 pulses. -/
def start_172 : Level := canon 172

checkpoints pulse172 := schedule from start_172

theorem pulse_172 : Pulse 172 :=
  pulse_of_run pulse172_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 173 pulses. -/
def start_173 : Level := canon 173

checkpoints pulse173 := schedule from start_173

theorem pulse_173 : Pulse 173 :=
  pulse_of_run pulse173_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 174 pulses. -/
def start_174 : Level := canon 174

checkpoints pulse174 := schedule from start_174

theorem pulse_174 : Pulse 174 :=
  pulse_of_run pulse174_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 175 pulses. -/
def start_175 : Level := canon 175

checkpoints pulse175 := schedule from start_175

theorem pulse_175 : Pulse 175 :=
  pulse_of_run pulse175_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 176 pulses. -/
def start_176 : Level := canon 176

checkpoints pulse176 := schedule from start_176

theorem pulse_176 : Pulse 176 :=
  pulse_of_run pulse176_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 177 pulses. -/
def start_177 : Level := canon 177

checkpoints pulse177 := schedule from start_177

theorem pulse_177 : Pulse 177 :=
  pulse_of_run pulse177_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 178 pulses. -/
def start_178 : Level := canon 178

checkpoints pulse178 := schedule from start_178

theorem pulse_178 : Pulse 178 :=
  pulse_of_run pulse178_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 179 pulses. -/
def start_179 : Level := canon 179

checkpoints pulse179 := schedule from start_179

theorem pulse_179 : Pulse 179 :=
  pulse_of_run pulse179_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 180 pulses. -/
def start_180 : Level := canon 180

checkpoints pulse180 := schedule from start_180

theorem pulse_180 : Pulse 180 :=
  pulse_of_run pulse180_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 181 pulses. -/
def start_181 : Level := canon 181

checkpoints pulse181 := schedule from start_181

theorem pulse_181 : Pulse 181 :=
  pulse_of_run pulse181_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 182 pulses. -/
def start_182 : Level := canon 182

checkpoints pulse182 := schedule from start_182

theorem pulse_182 : Pulse 182 :=
  pulse_of_run pulse182_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 183 pulses. -/
def start_183 : Level := canon 183

checkpoints pulse183 := schedule from start_183

theorem pulse_183 : Pulse 183 :=
  pulse_of_run pulse183_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 184 pulses. -/
def start_184 : Level := canon 184

checkpoints pulse184 := schedule from start_184

theorem pulse_184 : Pulse 184 :=
  pulse_of_run pulse184_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 185 pulses. -/
def start_185 : Level := canon 185

checkpoints pulse185 := schedule from start_185

theorem pulse_185 : Pulse 185 :=
  pulse_of_run pulse185_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 186 pulses. -/
def start_186 : Level := canon 186

checkpoints pulse186 := schedule from start_186

theorem pulse_186 : Pulse 186 :=
  pulse_of_run pulse186_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 187 pulses. -/
def start_187 : Level := canon 187

checkpoints pulse187 := schedule from start_187

theorem pulse_187 : Pulse 187 :=
  pulse_of_run pulse187_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 188 pulses. -/
def start_188 : Level := canon 188

checkpoints pulse188 := schedule from start_188

theorem pulse_188 : Pulse 188 :=
  pulse_of_run pulse188_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 189 pulses. -/
def start_189 : Level := canon 189

checkpoints pulse189 := schedule from start_189

theorem pulse_189 : Pulse 189 :=
  pulse_of_run pulse189_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 190 pulses. -/
def start_190 : Level := canon 190

checkpoints pulse190 := schedule from start_190

theorem pulse_190 : Pulse 190 :=
  pulse_of_run pulse190_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 191 pulses. -/
def start_191 : Level := canon 191

checkpoints pulse191 := schedule from start_191

theorem pulse_191 : Pulse 191 :=
  pulse_of_run pulse191_run (by circuit_decide) (by circuit_decide)

theorem pulses_168 (j : ℕ) (h1 : 168 ≤ j) (h2 : j < 192) : Pulse j := by
  interval_cases j
  exacts [
    pulse_168, pulse_169, pulse_170, pulse_171, pulse_172, pulse_173, pulse_174, pulse_175,
    pulse_176, pulse_177, pulse_178, pulse_179, pulse_180, pulse_181, pulse_182, pulse_183,
    pulse_184, pulse_185, pulse_186, pulse_187, pulse_188, pulse_189, pulse_190, pulse_191]

assert_standard_axioms pulses_168

end Redstone.Exhaustive.DropperTFF
