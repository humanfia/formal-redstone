import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `288 ≤ j < 312` (`pulses_288`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 288 pulses. -/
def start_288 : Level := canon 288

checkpoints pulse288 := schedule from start_288

theorem pulse_288 : Pulse 288 :=
  pulse_of_run pulse288_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 289 pulses. -/
def start_289 : Level := canon 289

checkpoints pulse289 := schedule from start_289

theorem pulse_289 : Pulse 289 :=
  pulse_of_run pulse289_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 290 pulses. -/
def start_290 : Level := canon 290

checkpoints pulse290 := schedule from start_290

theorem pulse_290 : Pulse 290 :=
  pulse_of_run pulse290_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 291 pulses. -/
def start_291 : Level := canon 291

checkpoints pulse291 := schedule from start_291

theorem pulse_291 : Pulse 291 :=
  pulse_of_run pulse291_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 292 pulses. -/
def start_292 : Level := canon 292

checkpoints pulse292 := schedule from start_292

theorem pulse_292 : Pulse 292 :=
  pulse_of_run pulse292_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 293 pulses. -/
def start_293 : Level := canon 293

checkpoints pulse293 := schedule from start_293

theorem pulse_293 : Pulse 293 :=
  pulse_of_run pulse293_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 294 pulses. -/
def start_294 : Level := canon 294

checkpoints pulse294 := schedule from start_294

theorem pulse_294 : Pulse 294 :=
  pulse_of_run pulse294_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 295 pulses. -/
def start_295 : Level := canon 295

checkpoints pulse295 := schedule from start_295

theorem pulse_295 : Pulse 295 :=
  pulse_of_run pulse295_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 296 pulses. -/
def start_296 : Level := canon 296

checkpoints pulse296 := schedule from start_296

theorem pulse_296 : Pulse 296 :=
  pulse_of_run pulse296_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 297 pulses. -/
def start_297 : Level := canon 297

checkpoints pulse297 := schedule from start_297

theorem pulse_297 : Pulse 297 :=
  pulse_of_run pulse297_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 298 pulses. -/
def start_298 : Level := canon 298

checkpoints pulse298 := schedule from start_298

theorem pulse_298 : Pulse 298 :=
  pulse_of_run pulse298_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 299 pulses. -/
def start_299 : Level := canon 299

checkpoints pulse299 := schedule from start_299

theorem pulse_299 : Pulse 299 :=
  pulse_of_run pulse299_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 300 pulses. -/
def start_300 : Level := canon 300

checkpoints pulse300 := schedule from start_300

theorem pulse_300 : Pulse 300 :=
  pulse_of_run pulse300_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 301 pulses. -/
def start_301 : Level := canon 301

checkpoints pulse301 := schedule from start_301

theorem pulse_301 : Pulse 301 :=
  pulse_of_run pulse301_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 302 pulses. -/
def start_302 : Level := canon 302

checkpoints pulse302 := schedule from start_302

theorem pulse_302 : Pulse 302 :=
  pulse_of_run pulse302_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 303 pulses. -/
def start_303 : Level := canon 303

checkpoints pulse303 := schedule from start_303

theorem pulse_303 : Pulse 303 :=
  pulse_of_run pulse303_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 304 pulses. -/
def start_304 : Level := canon 304

checkpoints pulse304 := schedule from start_304

theorem pulse_304 : Pulse 304 :=
  pulse_of_run pulse304_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 305 pulses. -/
def start_305 : Level := canon 305

checkpoints pulse305 := schedule from start_305

theorem pulse_305 : Pulse 305 :=
  pulse_of_run pulse305_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 306 pulses. -/
def start_306 : Level := canon 306

checkpoints pulse306 := schedule from start_306

theorem pulse_306 : Pulse 306 :=
  pulse_of_run pulse306_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 307 pulses. -/
def start_307 : Level := canon 307

checkpoints pulse307 := schedule from start_307

theorem pulse_307 : Pulse 307 :=
  pulse_of_run pulse307_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 308 pulses. -/
def start_308 : Level := canon 308

checkpoints pulse308 := schedule from start_308

theorem pulse_308 : Pulse 308 :=
  pulse_of_run pulse308_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 309 pulses. -/
def start_309 : Level := canon 309

checkpoints pulse309 := schedule from start_309

theorem pulse_309 : Pulse 309 :=
  pulse_of_run pulse309_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 310 pulses. -/
def start_310 : Level := canon 310

checkpoints pulse310 := schedule from start_310

theorem pulse_310 : Pulse 310 :=
  pulse_of_run pulse310_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 311 pulses. -/
def start_311 : Level := canon 311

checkpoints pulse311 := schedule from start_311

theorem pulse_311 : Pulse 311 :=
  pulse_of_run pulse311_run (by circuit_decide) (by circuit_decide)

theorem pulses_288 (j : ℕ) (h1 : 288 ≤ j) (h2 : j < 312) : Pulse j := by
  interval_cases j
  exacts [
    pulse_288, pulse_289, pulse_290, pulse_291, pulse_292, pulse_293, pulse_294, pulse_295,
    pulse_296, pulse_297, pulse_298, pulse_299, pulse_300, pulse_301, pulse_302, pulse_303,
    pulse_304, pulse_305, pulse_306, pulse_307, pulse_308, pulse_309, pulse_310, pulse_311]

assert_standard_axioms pulses_288

end Redstone.Exhaustive.DropperTFF
