import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `264 ≤ j < 288` (`pulses_264`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 264 pulses. -/
def start_264 : Level := canon 264

checkpoints pulse264 := schedule from start_264

theorem pulse_264 : Pulse 264 :=
  pulse_of_run pulse264_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 265 pulses. -/
def start_265 : Level := canon 265

checkpoints pulse265 := schedule from start_265

theorem pulse_265 : Pulse 265 :=
  pulse_of_run pulse265_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 266 pulses. -/
def start_266 : Level := canon 266

checkpoints pulse266 := schedule from start_266

theorem pulse_266 : Pulse 266 :=
  pulse_of_run pulse266_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 267 pulses. -/
def start_267 : Level := canon 267

checkpoints pulse267 := schedule from start_267

theorem pulse_267 : Pulse 267 :=
  pulse_of_run pulse267_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 268 pulses. -/
def start_268 : Level := canon 268

checkpoints pulse268 := schedule from start_268

theorem pulse_268 : Pulse 268 :=
  pulse_of_run pulse268_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 269 pulses. -/
def start_269 : Level := canon 269

checkpoints pulse269 := schedule from start_269

theorem pulse_269 : Pulse 269 :=
  pulse_of_run pulse269_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 270 pulses. -/
def start_270 : Level := canon 270

checkpoints pulse270 := schedule from start_270

theorem pulse_270 : Pulse 270 :=
  pulse_of_run pulse270_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 271 pulses. -/
def start_271 : Level := canon 271

checkpoints pulse271 := schedule from start_271

theorem pulse_271 : Pulse 271 :=
  pulse_of_run pulse271_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 272 pulses. -/
def start_272 : Level := canon 272

checkpoints pulse272 := schedule from start_272

theorem pulse_272 : Pulse 272 :=
  pulse_of_run pulse272_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 273 pulses. -/
def start_273 : Level := canon 273

checkpoints pulse273 := schedule from start_273

theorem pulse_273 : Pulse 273 :=
  pulse_of_run pulse273_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 274 pulses. -/
def start_274 : Level := canon 274

checkpoints pulse274 := schedule from start_274

theorem pulse_274 : Pulse 274 :=
  pulse_of_run pulse274_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 275 pulses. -/
def start_275 : Level := canon 275

checkpoints pulse275 := schedule from start_275

theorem pulse_275 : Pulse 275 :=
  pulse_of_run pulse275_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 276 pulses. -/
def start_276 : Level := canon 276

checkpoints pulse276 := schedule from start_276

theorem pulse_276 : Pulse 276 :=
  pulse_of_run pulse276_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 277 pulses. -/
def start_277 : Level := canon 277

checkpoints pulse277 := schedule from start_277

theorem pulse_277 : Pulse 277 :=
  pulse_of_run pulse277_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 278 pulses. -/
def start_278 : Level := canon 278

checkpoints pulse278 := schedule from start_278

theorem pulse_278 : Pulse 278 :=
  pulse_of_run pulse278_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 279 pulses. -/
def start_279 : Level := canon 279

checkpoints pulse279 := schedule from start_279

theorem pulse_279 : Pulse 279 :=
  pulse_of_run pulse279_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 280 pulses. -/
def start_280 : Level := canon 280

checkpoints pulse280 := schedule from start_280

theorem pulse_280 : Pulse 280 :=
  pulse_of_run pulse280_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 281 pulses. -/
def start_281 : Level := canon 281

checkpoints pulse281 := schedule from start_281

theorem pulse_281 : Pulse 281 :=
  pulse_of_run pulse281_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 282 pulses. -/
def start_282 : Level := canon 282

checkpoints pulse282 := schedule from start_282

theorem pulse_282 : Pulse 282 :=
  pulse_of_run pulse282_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 283 pulses. -/
def start_283 : Level := canon 283

checkpoints pulse283 := schedule from start_283

theorem pulse_283 : Pulse 283 :=
  pulse_of_run pulse283_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 284 pulses. -/
def start_284 : Level := canon 284

checkpoints pulse284 := schedule from start_284

theorem pulse_284 : Pulse 284 :=
  pulse_of_run pulse284_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 285 pulses. -/
def start_285 : Level := canon 285

checkpoints pulse285 := schedule from start_285

theorem pulse_285 : Pulse 285 :=
  pulse_of_run pulse285_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 286 pulses. -/
def start_286 : Level := canon 286

checkpoints pulse286 := schedule from start_286

theorem pulse_286 : Pulse 286 :=
  pulse_of_run pulse286_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 287 pulses. -/
def start_287 : Level := canon 287

checkpoints pulse287 := schedule from start_287

theorem pulse_287 : Pulse 287 :=
  pulse_of_run pulse287_run (by circuit_decide) (by circuit_decide)

theorem pulses_264 (j : ℕ) (h1 : 264 ≤ j) (h2 : j < 288) : Pulse j := by
  interval_cases j
  exacts [
    pulse_264, pulse_265, pulse_266, pulse_267, pulse_268, pulse_269, pulse_270, pulse_271,
    pulse_272, pulse_273, pulse_274, pulse_275, pulse_276, pulse_277, pulse_278, pulse_279,
    pulse_280, pulse_281, pulse_282, pulse_283, pulse_284, pulse_285, pulse_286, pulse_287]

assert_standard_axioms pulses_264

end Redstone.Exhaustive.DropperTFF
