import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `360 ≤ j < 384` (`pulses_360`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 360 pulses. -/
def start_360 : Level := canon 360

checkpoints pulse360 := schedule from start_360

theorem pulse_360 : Pulse 360 :=
  pulse_of_run pulse360_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 361 pulses. -/
def start_361 : Level := canon 361

checkpoints pulse361 := schedule from start_361

theorem pulse_361 : Pulse 361 :=
  pulse_of_run pulse361_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 362 pulses. -/
def start_362 : Level := canon 362

checkpoints pulse362 := schedule from start_362

theorem pulse_362 : Pulse 362 :=
  pulse_of_run pulse362_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 363 pulses. -/
def start_363 : Level := canon 363

checkpoints pulse363 := schedule from start_363

theorem pulse_363 : Pulse 363 :=
  pulse_of_run pulse363_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 364 pulses. -/
def start_364 : Level := canon 364

checkpoints pulse364 := schedule from start_364

theorem pulse_364 : Pulse 364 :=
  pulse_of_run pulse364_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 365 pulses. -/
def start_365 : Level := canon 365

checkpoints pulse365 := schedule from start_365

theorem pulse_365 : Pulse 365 :=
  pulse_of_run pulse365_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 366 pulses. -/
def start_366 : Level := canon 366

checkpoints pulse366 := schedule from start_366

theorem pulse_366 : Pulse 366 :=
  pulse_of_run pulse366_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 367 pulses. -/
def start_367 : Level := canon 367

checkpoints pulse367 := schedule from start_367

theorem pulse_367 : Pulse 367 :=
  pulse_of_run pulse367_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 368 pulses. -/
def start_368 : Level := canon 368

checkpoints pulse368 := schedule from start_368

theorem pulse_368 : Pulse 368 :=
  pulse_of_run pulse368_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 369 pulses. -/
def start_369 : Level := canon 369

checkpoints pulse369 := schedule from start_369

theorem pulse_369 : Pulse 369 :=
  pulse_of_run pulse369_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 370 pulses. -/
def start_370 : Level := canon 370

checkpoints pulse370 := schedule from start_370

theorem pulse_370 : Pulse 370 :=
  pulse_of_run pulse370_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 371 pulses. -/
def start_371 : Level := canon 371

checkpoints pulse371 := schedule from start_371

theorem pulse_371 : Pulse 371 :=
  pulse_of_run pulse371_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 372 pulses. -/
def start_372 : Level := canon 372

checkpoints pulse372 := schedule from start_372

theorem pulse_372 : Pulse 372 :=
  pulse_of_run pulse372_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 373 pulses. -/
def start_373 : Level := canon 373

checkpoints pulse373 := schedule from start_373

theorem pulse_373 : Pulse 373 :=
  pulse_of_run pulse373_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 374 pulses. -/
def start_374 : Level := canon 374

checkpoints pulse374 := schedule from start_374

theorem pulse_374 : Pulse 374 :=
  pulse_of_run pulse374_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 375 pulses. -/
def start_375 : Level := canon 375

checkpoints pulse375 := schedule from start_375

theorem pulse_375 : Pulse 375 :=
  pulse_of_run pulse375_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 376 pulses. -/
def start_376 : Level := canon 376

checkpoints pulse376 := schedule from start_376

theorem pulse_376 : Pulse 376 :=
  pulse_of_run pulse376_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 377 pulses. -/
def start_377 : Level := canon 377

checkpoints pulse377 := schedule from start_377

theorem pulse_377 : Pulse 377 :=
  pulse_of_run pulse377_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 378 pulses. -/
def start_378 : Level := canon 378

checkpoints pulse378 := schedule from start_378

theorem pulse_378 : Pulse 378 :=
  pulse_of_run pulse378_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 379 pulses. -/
def start_379 : Level := canon 379

checkpoints pulse379 := schedule from start_379

theorem pulse_379 : Pulse 379 :=
  pulse_of_run pulse379_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 380 pulses. -/
def start_380 : Level := canon 380

checkpoints pulse380 := schedule from start_380

theorem pulse_380 : Pulse 380 :=
  pulse_of_run pulse380_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 381 pulses. -/
def start_381 : Level := canon 381

checkpoints pulse381 := schedule from start_381

theorem pulse_381 : Pulse 381 :=
  pulse_of_run pulse381_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 382 pulses. -/
def start_382 : Level := canon 382

checkpoints pulse382 := schedule from start_382

theorem pulse_382 : Pulse 382 :=
  pulse_of_run pulse382_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 383 pulses. -/
def start_383 : Level := canon 383

checkpoints pulse383 := schedule from start_383

theorem pulse_383 : Pulse 383 :=
  pulse_of_run pulse383_run (by circuit_decide) (by circuit_decide)

theorem pulses_360 (j : ℕ) (h1 : 360 ≤ j) (h2 : j < 384) : Pulse j := by
  interval_cases j
  exacts [
    pulse_360, pulse_361, pulse_362, pulse_363, pulse_364, pulse_365, pulse_366, pulse_367,
    pulse_368, pulse_369, pulse_370, pulse_371, pulse_372, pulse_373, pulse_374, pulse_375,
    pulse_376, pulse_377, pulse_378, pulse_379, pulse_380, pulse_381, pulse_382, pulse_383]

assert_standard_axioms pulses_360

end Redstone.Exhaustive.DropperTFF
