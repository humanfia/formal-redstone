import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `312 ≤ j < 336` (`pulses_312`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 312 pulses. -/
def start_312 : Level := canon 312

checkpoints pulse312 := schedule from start_312

theorem pulse_312 : Pulse 312 :=
  pulse_of_run pulse312_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 313 pulses. -/
def start_313 : Level := canon 313

checkpoints pulse313 := schedule from start_313

theorem pulse_313 : Pulse 313 :=
  pulse_of_run pulse313_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 314 pulses. -/
def start_314 : Level := canon 314

checkpoints pulse314 := schedule from start_314

theorem pulse_314 : Pulse 314 :=
  pulse_of_run pulse314_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 315 pulses. -/
def start_315 : Level := canon 315

checkpoints pulse315 := schedule from start_315

theorem pulse_315 : Pulse 315 :=
  pulse_of_run pulse315_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 316 pulses. -/
def start_316 : Level := canon 316

checkpoints pulse316 := schedule from start_316

theorem pulse_316 : Pulse 316 :=
  pulse_of_run pulse316_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 317 pulses. -/
def start_317 : Level := canon 317

checkpoints pulse317 := schedule from start_317

theorem pulse_317 : Pulse 317 :=
  pulse_of_run pulse317_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 318 pulses. -/
def start_318 : Level := canon 318

checkpoints pulse318 := schedule from start_318

theorem pulse_318 : Pulse 318 :=
  pulse_of_run pulse318_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 319 pulses. -/
def start_319 : Level := canon 319

checkpoints pulse319 := schedule from start_319

theorem pulse_319 : Pulse 319 :=
  pulse_of_run pulse319_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 320 pulses. -/
def start_320 : Level := canon 320

checkpoints pulse320 := schedule from start_320

theorem pulse_320 : Pulse 320 :=
  pulse_of_run pulse320_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 321 pulses. -/
def start_321 : Level := canon 321

checkpoints pulse321 := schedule from start_321

theorem pulse_321 : Pulse 321 :=
  pulse_of_run pulse321_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 322 pulses. -/
def start_322 : Level := canon 322

checkpoints pulse322 := schedule from start_322

theorem pulse_322 : Pulse 322 :=
  pulse_of_run pulse322_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 323 pulses. -/
def start_323 : Level := canon 323

checkpoints pulse323 := schedule from start_323

theorem pulse_323 : Pulse 323 :=
  pulse_of_run pulse323_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 324 pulses. -/
def start_324 : Level := canon 324

checkpoints pulse324 := schedule from start_324

theorem pulse_324 : Pulse 324 :=
  pulse_of_run pulse324_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 325 pulses. -/
def start_325 : Level := canon 325

checkpoints pulse325 := schedule from start_325

theorem pulse_325 : Pulse 325 :=
  pulse_of_run pulse325_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 326 pulses. -/
def start_326 : Level := canon 326

checkpoints pulse326 := schedule from start_326

theorem pulse_326 : Pulse 326 :=
  pulse_of_run pulse326_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 327 pulses. -/
def start_327 : Level := canon 327

checkpoints pulse327 := schedule from start_327

theorem pulse_327 : Pulse 327 :=
  pulse_of_run pulse327_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 328 pulses. -/
def start_328 : Level := canon 328

checkpoints pulse328 := schedule from start_328

theorem pulse_328 : Pulse 328 :=
  pulse_of_run pulse328_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 329 pulses. -/
def start_329 : Level := canon 329

checkpoints pulse329 := schedule from start_329

theorem pulse_329 : Pulse 329 :=
  pulse_of_run pulse329_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 330 pulses. -/
def start_330 : Level := canon 330

checkpoints pulse330 := schedule from start_330

theorem pulse_330 : Pulse 330 :=
  pulse_of_run pulse330_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 331 pulses. -/
def start_331 : Level := canon 331

checkpoints pulse331 := schedule from start_331

theorem pulse_331 : Pulse 331 :=
  pulse_of_run pulse331_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 332 pulses. -/
def start_332 : Level := canon 332

checkpoints pulse332 := schedule from start_332

theorem pulse_332 : Pulse 332 :=
  pulse_of_run pulse332_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 333 pulses. -/
def start_333 : Level := canon 333

checkpoints pulse333 := schedule from start_333

theorem pulse_333 : Pulse 333 :=
  pulse_of_run pulse333_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 334 pulses. -/
def start_334 : Level := canon 334

checkpoints pulse334 := schedule from start_334

theorem pulse_334 : Pulse 334 :=
  pulse_of_run pulse334_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 335 pulses. -/
def start_335 : Level := canon 335

checkpoints pulse335 := schedule from start_335

theorem pulse_335 : Pulse 335 :=
  pulse_of_run pulse335_run (by circuit_decide) (by circuit_decide)

theorem pulses_312 (j : ℕ) (h1 : 312 ≤ j) (h2 : j < 336) : Pulse j := by
  interval_cases j
  exacts [
    pulse_312, pulse_313, pulse_314, pulse_315, pulse_316, pulse_317, pulse_318, pulse_319,
    pulse_320, pulse_321, pulse_322, pulse_323, pulse_324, pulse_325, pulse_326, pulse_327,
    pulse_328, pulse_329, pulse_330, pulse_331, pulse_332, pulse_333, pulse_334, pulse_335]

assert_standard_axioms pulses_312

end Redstone.Exhaustive.DropperTFF
