import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `192 ≤ j < 216` (`pulses_192`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 192 pulses. -/
def start_192 : Level := canon 192

checkpoints pulse192 := schedule from start_192

theorem pulse_192 : Pulse 192 :=
  pulse_of_run pulse192_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 193 pulses. -/
def start_193 : Level := canon 193

checkpoints pulse193 := schedule from start_193

theorem pulse_193 : Pulse 193 :=
  pulse_of_run pulse193_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 194 pulses. -/
def start_194 : Level := canon 194

checkpoints pulse194 := schedule from start_194

theorem pulse_194 : Pulse 194 :=
  pulse_of_run pulse194_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 195 pulses. -/
def start_195 : Level := canon 195

checkpoints pulse195 := schedule from start_195

theorem pulse_195 : Pulse 195 :=
  pulse_of_run pulse195_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 196 pulses. -/
def start_196 : Level := canon 196

checkpoints pulse196 := schedule from start_196

theorem pulse_196 : Pulse 196 :=
  pulse_of_run pulse196_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 197 pulses. -/
def start_197 : Level := canon 197

checkpoints pulse197 := schedule from start_197

theorem pulse_197 : Pulse 197 :=
  pulse_of_run pulse197_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 198 pulses. -/
def start_198 : Level := canon 198

checkpoints pulse198 := schedule from start_198

theorem pulse_198 : Pulse 198 :=
  pulse_of_run pulse198_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 199 pulses. -/
def start_199 : Level := canon 199

checkpoints pulse199 := schedule from start_199

theorem pulse_199 : Pulse 199 :=
  pulse_of_run pulse199_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 200 pulses. -/
def start_200 : Level := canon 200

checkpoints pulse200 := schedule from start_200

theorem pulse_200 : Pulse 200 :=
  pulse_of_run pulse200_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 201 pulses. -/
def start_201 : Level := canon 201

checkpoints pulse201 := schedule from start_201

theorem pulse_201 : Pulse 201 :=
  pulse_of_run pulse201_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 202 pulses. -/
def start_202 : Level := canon 202

checkpoints pulse202 := schedule from start_202

theorem pulse_202 : Pulse 202 :=
  pulse_of_run pulse202_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 203 pulses. -/
def start_203 : Level := canon 203

checkpoints pulse203 := schedule from start_203

theorem pulse_203 : Pulse 203 :=
  pulse_of_run pulse203_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 204 pulses. -/
def start_204 : Level := canon 204

checkpoints pulse204 := schedule from start_204

theorem pulse_204 : Pulse 204 :=
  pulse_of_run pulse204_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 205 pulses. -/
def start_205 : Level := canon 205

checkpoints pulse205 := schedule from start_205

theorem pulse_205 : Pulse 205 :=
  pulse_of_run pulse205_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 206 pulses. -/
def start_206 : Level := canon 206

checkpoints pulse206 := schedule from start_206

theorem pulse_206 : Pulse 206 :=
  pulse_of_run pulse206_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 207 pulses. -/
def start_207 : Level := canon 207

checkpoints pulse207 := schedule from start_207

theorem pulse_207 : Pulse 207 :=
  pulse_of_run pulse207_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 208 pulses. -/
def start_208 : Level := canon 208

checkpoints pulse208 := schedule from start_208

theorem pulse_208 : Pulse 208 :=
  pulse_of_run pulse208_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 209 pulses. -/
def start_209 : Level := canon 209

checkpoints pulse209 := schedule from start_209

theorem pulse_209 : Pulse 209 :=
  pulse_of_run pulse209_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 210 pulses. -/
def start_210 : Level := canon 210

checkpoints pulse210 := schedule from start_210

theorem pulse_210 : Pulse 210 :=
  pulse_of_run pulse210_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 211 pulses. -/
def start_211 : Level := canon 211

checkpoints pulse211 := schedule from start_211

theorem pulse_211 : Pulse 211 :=
  pulse_of_run pulse211_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 212 pulses. -/
def start_212 : Level := canon 212

checkpoints pulse212 := schedule from start_212

theorem pulse_212 : Pulse 212 :=
  pulse_of_run pulse212_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 213 pulses. -/
def start_213 : Level := canon 213

checkpoints pulse213 := schedule from start_213

theorem pulse_213 : Pulse 213 :=
  pulse_of_run pulse213_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 214 pulses. -/
def start_214 : Level := canon 214

checkpoints pulse214 := schedule from start_214

theorem pulse_214 : Pulse 214 :=
  pulse_of_run pulse214_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 215 pulses. -/
def start_215 : Level := canon 215

checkpoints pulse215 := schedule from start_215

theorem pulse_215 : Pulse 215 :=
  pulse_of_run pulse215_run (by circuit_decide) (by circuit_decide)

theorem pulses_192 (j : ℕ) (h1 : 192 ≤ j) (h2 : j < 216) : Pulse j := by
  interval_cases j
  exacts [
    pulse_192, pulse_193, pulse_194, pulse_195, pulse_196, pulse_197, pulse_198, pulse_199,
    pulse_200, pulse_201, pulse_202, pulse_203, pulse_204, pulse_205, pulse_206, pulse_207,
    pulse_208, pulse_209, pulse_210, pulse_211, pulse_212, pulse_213, pulse_214, pulse_215]

assert_standard_axioms pulses_192

end Redstone.Exhaustive.DropperTFF
