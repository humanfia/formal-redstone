import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `216 ≤ j < 240` (`pulses_216`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 216 pulses. -/
def start_216 : Level := canon 216

checkpoints pulse216 := schedule from start_216

theorem pulse_216 : Pulse 216 :=
  pulse_of_run pulse216_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 217 pulses. -/
def start_217 : Level := canon 217

checkpoints pulse217 := schedule from start_217

theorem pulse_217 : Pulse 217 :=
  pulse_of_run pulse217_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 218 pulses. -/
def start_218 : Level := canon 218

checkpoints pulse218 := schedule from start_218

theorem pulse_218 : Pulse 218 :=
  pulse_of_run pulse218_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 219 pulses. -/
def start_219 : Level := canon 219

checkpoints pulse219 := schedule from start_219

theorem pulse_219 : Pulse 219 :=
  pulse_of_run pulse219_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 220 pulses. -/
def start_220 : Level := canon 220

checkpoints pulse220 := schedule from start_220

theorem pulse_220 : Pulse 220 :=
  pulse_of_run pulse220_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 221 pulses. -/
def start_221 : Level := canon 221

checkpoints pulse221 := schedule from start_221

theorem pulse_221 : Pulse 221 :=
  pulse_of_run pulse221_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 222 pulses. -/
def start_222 : Level := canon 222

checkpoints pulse222 := schedule from start_222

theorem pulse_222 : Pulse 222 :=
  pulse_of_run pulse222_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 223 pulses. -/
def start_223 : Level := canon 223

checkpoints pulse223 := schedule from start_223

theorem pulse_223 : Pulse 223 :=
  pulse_of_run pulse223_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 224 pulses. -/
def start_224 : Level := canon 224

checkpoints pulse224 := schedule from start_224

theorem pulse_224 : Pulse 224 :=
  pulse_of_run pulse224_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 225 pulses. -/
def start_225 : Level := canon 225

checkpoints pulse225 := schedule from start_225

theorem pulse_225 : Pulse 225 :=
  pulse_of_run pulse225_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 226 pulses. -/
def start_226 : Level := canon 226

checkpoints pulse226 := schedule from start_226

theorem pulse_226 : Pulse 226 :=
  pulse_of_run pulse226_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 227 pulses. -/
def start_227 : Level := canon 227

checkpoints pulse227 := schedule from start_227

theorem pulse_227 : Pulse 227 :=
  pulse_of_run pulse227_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 228 pulses. -/
def start_228 : Level := canon 228

checkpoints pulse228 := schedule from start_228

theorem pulse_228 : Pulse 228 :=
  pulse_of_run pulse228_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 229 pulses. -/
def start_229 : Level := canon 229

checkpoints pulse229 := schedule from start_229

theorem pulse_229 : Pulse 229 :=
  pulse_of_run pulse229_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 230 pulses. -/
def start_230 : Level := canon 230

checkpoints pulse230 := schedule from start_230

theorem pulse_230 : Pulse 230 :=
  pulse_of_run pulse230_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 231 pulses. -/
def start_231 : Level := canon 231

checkpoints pulse231 := schedule from start_231

theorem pulse_231 : Pulse 231 :=
  pulse_of_run pulse231_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 232 pulses. -/
def start_232 : Level := canon 232

checkpoints pulse232 := schedule from start_232

theorem pulse_232 : Pulse 232 :=
  pulse_of_run pulse232_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 233 pulses. -/
def start_233 : Level := canon 233

checkpoints pulse233 := schedule from start_233

theorem pulse_233 : Pulse 233 :=
  pulse_of_run pulse233_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 234 pulses. -/
def start_234 : Level := canon 234

checkpoints pulse234 := schedule from start_234

theorem pulse_234 : Pulse 234 :=
  pulse_of_run pulse234_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 235 pulses. -/
def start_235 : Level := canon 235

checkpoints pulse235 := schedule from start_235

theorem pulse_235 : Pulse 235 :=
  pulse_of_run pulse235_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 236 pulses. -/
def start_236 : Level := canon 236

checkpoints pulse236 := schedule from start_236

theorem pulse_236 : Pulse 236 :=
  pulse_of_run pulse236_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 237 pulses. -/
def start_237 : Level := canon 237

checkpoints pulse237 := schedule from start_237

theorem pulse_237 : Pulse 237 :=
  pulse_of_run pulse237_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 238 pulses. -/
def start_238 : Level := canon 238

checkpoints pulse238 := schedule from start_238

theorem pulse_238 : Pulse 238 :=
  pulse_of_run pulse238_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 239 pulses. -/
def start_239 : Level := canon 239

checkpoints pulse239 := schedule from start_239

theorem pulse_239 : Pulse 239 :=
  pulse_of_run pulse239_run (by circuit_decide) (by circuit_decide)

theorem pulses_216 (j : ℕ) (h1 : 216 ≤ j) (h2 : j < 240) : Pulse j := by
  interval_cases j
  exacts [
    pulse_216, pulse_217, pulse_218, pulse_219, pulse_220, pulse_221, pulse_222, pulse_223,
    pulse_224, pulse_225, pulse_226, pulse_227, pulse_228, pulse_229, pulse_230, pulse_231,
    pulse_232, pulse_233, pulse_234, pulse_235, pulse_236, pulse_237, pulse_238, pulse_239]

assert_standard_axioms pulses_216

end Redstone.Exhaustive.DropperTFF
