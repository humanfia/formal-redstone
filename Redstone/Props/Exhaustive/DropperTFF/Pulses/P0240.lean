import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `240 ≤ j < 264` (`pulses_240`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 240 pulses. -/
def start_240 : Level := canon 240

checkpoints pulse240 := schedule from start_240

theorem pulse_240 : Pulse 240 :=
  pulse_of_run pulse240_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 241 pulses. -/
def start_241 : Level := canon 241

checkpoints pulse241 := schedule from start_241

theorem pulse_241 : Pulse 241 :=
  pulse_of_run pulse241_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 242 pulses. -/
def start_242 : Level := canon 242

checkpoints pulse242 := schedule from start_242

theorem pulse_242 : Pulse 242 :=
  pulse_of_run pulse242_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 243 pulses. -/
def start_243 : Level := canon 243

checkpoints pulse243 := schedule from start_243

theorem pulse_243 : Pulse 243 :=
  pulse_of_run pulse243_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 244 pulses. -/
def start_244 : Level := canon 244

checkpoints pulse244 := schedule from start_244

theorem pulse_244 : Pulse 244 :=
  pulse_of_run pulse244_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 245 pulses. -/
def start_245 : Level := canon 245

checkpoints pulse245 := schedule from start_245

theorem pulse_245 : Pulse 245 :=
  pulse_of_run pulse245_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 246 pulses. -/
def start_246 : Level := canon 246

checkpoints pulse246 := schedule from start_246

theorem pulse_246 : Pulse 246 :=
  pulse_of_run pulse246_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 247 pulses. -/
def start_247 : Level := canon 247

checkpoints pulse247 := schedule from start_247

theorem pulse_247 : Pulse 247 :=
  pulse_of_run pulse247_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 248 pulses. -/
def start_248 : Level := canon 248

checkpoints pulse248 := schedule from start_248

theorem pulse_248 : Pulse 248 :=
  pulse_of_run pulse248_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 249 pulses. -/
def start_249 : Level := canon 249

checkpoints pulse249 := schedule from start_249

theorem pulse_249 : Pulse 249 :=
  pulse_of_run pulse249_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 250 pulses. -/
def start_250 : Level := canon 250

checkpoints pulse250 := schedule from start_250

theorem pulse_250 : Pulse 250 :=
  pulse_of_run pulse250_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 251 pulses. -/
def start_251 : Level := canon 251

checkpoints pulse251 := schedule from start_251

theorem pulse_251 : Pulse 251 :=
  pulse_of_run pulse251_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 252 pulses. -/
def start_252 : Level := canon 252

checkpoints pulse252 := schedule from start_252

theorem pulse_252 : Pulse 252 :=
  pulse_of_run pulse252_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 253 pulses. -/
def start_253 : Level := canon 253

checkpoints pulse253 := schedule from start_253

theorem pulse_253 : Pulse 253 :=
  pulse_of_run pulse253_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 254 pulses. -/
def start_254 : Level := canon 254

checkpoints pulse254 := schedule from start_254

theorem pulse_254 : Pulse 254 :=
  pulse_of_run pulse254_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 255 pulses. -/
def start_255 : Level := canon 255

checkpoints pulse255 := schedule from start_255

theorem pulse_255 : Pulse 255 :=
  pulse_of_run pulse255_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 256 pulses. -/
def start_256 : Level := canon 256

checkpoints pulse256 := schedule from start_256

theorem pulse_256 : Pulse 256 :=
  pulse_of_run pulse256_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 257 pulses. -/
def start_257 : Level := canon 257

checkpoints pulse257 := schedule from start_257

theorem pulse_257 : Pulse 257 :=
  pulse_of_run pulse257_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 258 pulses. -/
def start_258 : Level := canon 258

checkpoints pulse258 := schedule from start_258

theorem pulse_258 : Pulse 258 :=
  pulse_of_run pulse258_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 259 pulses. -/
def start_259 : Level := canon 259

checkpoints pulse259 := schedule from start_259

theorem pulse_259 : Pulse 259 :=
  pulse_of_run pulse259_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 260 pulses. -/
def start_260 : Level := canon 260

checkpoints pulse260 := schedule from start_260

theorem pulse_260 : Pulse 260 :=
  pulse_of_run pulse260_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 261 pulses. -/
def start_261 : Level := canon 261

checkpoints pulse261 := schedule from start_261

theorem pulse_261 : Pulse 261 :=
  pulse_of_run pulse261_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 262 pulses. -/
def start_262 : Level := canon 262

checkpoints pulse262 := schedule from start_262

theorem pulse_262 : Pulse 262 :=
  pulse_of_run pulse262_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 263 pulses. -/
def start_263 : Level := canon 263

checkpoints pulse263 := schedule from start_263

theorem pulse_263 : Pulse 263 :=
  pulse_of_run pulse263_run (by circuit_decide) (by circuit_decide)

theorem pulses_240 (j : ℕ) (h1 : 240 ≤ j) (h2 : j < 264) : Pulse j := by
  interval_cases j
  exacts [
    pulse_240, pulse_241, pulse_242, pulse_243, pulse_244, pulse_245, pulse_246, pulse_247,
    pulse_248, pulse_249, pulse_250, pulse_251, pulse_252, pulse_253, pulse_254, pulse_255,
    pulse_256, pulse_257, pulse_258, pulse_259, pulse_260, pulse_261, pulse_262, pulse_263]

assert_standard_axioms pulses_240

end Redstone.Exhaustive.DropperTFF
