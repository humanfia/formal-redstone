import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `336 ≤ j < 360` (`pulses_336`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 336 pulses. -/
def start_336 : Level := canon 336

checkpoints pulse336 := schedule from start_336

theorem pulse_336 : Pulse 336 :=
  pulse_of_run pulse336_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 337 pulses. -/
def start_337 : Level := canon 337

checkpoints pulse337 := schedule from start_337

theorem pulse_337 : Pulse 337 :=
  pulse_of_run pulse337_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 338 pulses. -/
def start_338 : Level := canon 338

checkpoints pulse338 := schedule from start_338

theorem pulse_338 : Pulse 338 :=
  pulse_of_run pulse338_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 339 pulses. -/
def start_339 : Level := canon 339

checkpoints pulse339 := schedule from start_339

theorem pulse_339 : Pulse 339 :=
  pulse_of_run pulse339_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 340 pulses. -/
def start_340 : Level := canon 340

checkpoints pulse340 := schedule from start_340

theorem pulse_340 : Pulse 340 :=
  pulse_of_run pulse340_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 341 pulses. -/
def start_341 : Level := canon 341

checkpoints pulse341 := schedule from start_341

theorem pulse_341 : Pulse 341 :=
  pulse_of_run pulse341_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 342 pulses. -/
def start_342 : Level := canon 342

checkpoints pulse342 := schedule from start_342

theorem pulse_342 : Pulse 342 :=
  pulse_of_run pulse342_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 343 pulses. -/
def start_343 : Level := canon 343

checkpoints pulse343 := schedule from start_343

theorem pulse_343 : Pulse 343 :=
  pulse_of_run pulse343_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 344 pulses. -/
def start_344 : Level := canon 344

checkpoints pulse344 := schedule from start_344

theorem pulse_344 : Pulse 344 :=
  pulse_of_run pulse344_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 345 pulses. -/
def start_345 : Level := canon 345

checkpoints pulse345 := schedule from start_345

theorem pulse_345 : Pulse 345 :=
  pulse_of_run pulse345_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 346 pulses. -/
def start_346 : Level := canon 346

checkpoints pulse346 := schedule from start_346

theorem pulse_346 : Pulse 346 :=
  pulse_of_run pulse346_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 347 pulses. -/
def start_347 : Level := canon 347

checkpoints pulse347 := schedule from start_347

theorem pulse_347 : Pulse 347 :=
  pulse_of_run pulse347_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 348 pulses. -/
def start_348 : Level := canon 348

checkpoints pulse348 := schedule from start_348

theorem pulse_348 : Pulse 348 :=
  pulse_of_run pulse348_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 349 pulses. -/
def start_349 : Level := canon 349

checkpoints pulse349 := schedule from start_349

theorem pulse_349 : Pulse 349 :=
  pulse_of_run pulse349_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 350 pulses. -/
def start_350 : Level := canon 350

checkpoints pulse350 := schedule from start_350

theorem pulse_350 : Pulse 350 :=
  pulse_of_run pulse350_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 351 pulses. -/
def start_351 : Level := canon 351

checkpoints pulse351 := schedule from start_351

theorem pulse_351 : Pulse 351 :=
  pulse_of_run pulse351_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 352 pulses. -/
def start_352 : Level := canon 352

checkpoints pulse352 := schedule from start_352

theorem pulse_352 : Pulse 352 :=
  pulse_of_run pulse352_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 353 pulses. -/
def start_353 : Level := canon 353

checkpoints pulse353 := schedule from start_353

theorem pulse_353 : Pulse 353 :=
  pulse_of_run pulse353_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 354 pulses. -/
def start_354 : Level := canon 354

checkpoints pulse354 := schedule from start_354

theorem pulse_354 : Pulse 354 :=
  pulse_of_run pulse354_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 355 pulses. -/
def start_355 : Level := canon 355

checkpoints pulse355 := schedule from start_355

theorem pulse_355 : Pulse 355 :=
  pulse_of_run pulse355_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 356 pulses. -/
def start_356 : Level := canon 356

checkpoints pulse356 := schedule from start_356

theorem pulse_356 : Pulse 356 :=
  pulse_of_run pulse356_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 357 pulses. -/
def start_357 : Level := canon 357

checkpoints pulse357 := schedule from start_357

theorem pulse_357 : Pulse 357 :=
  pulse_of_run pulse357_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 358 pulses. -/
def start_358 : Level := canon 358

checkpoints pulse358 := schedule from start_358

theorem pulse_358 : Pulse 358 :=
  pulse_of_run pulse358_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 359 pulses. -/
def start_359 : Level := canon 359

checkpoints pulse359 := schedule from start_359

theorem pulse_359 : Pulse 359 :=
  pulse_of_run pulse359_run (by circuit_decide) (by circuit_decide)

theorem pulses_336 (j : ℕ) (h1 : 336 ≤ j) (h2 : j < 360) : Pulse j := by
  interval_cases j
  exacts [
    pulse_336, pulse_337, pulse_338, pulse_339, pulse_340, pulse_341, pulse_342, pulse_343,
    pulse_344, pulse_345, pulse_346, pulse_347, pulse_348, pulse_349, pulse_350, pulse_351,
    pulse_352, pulse_353, pulse_354, pulse_355, pulse_356, pulse_357, pulse_358, pulse_359]

assert_standard_axioms pulses_336

end Redstone.Exhaustive.DropperTFF
