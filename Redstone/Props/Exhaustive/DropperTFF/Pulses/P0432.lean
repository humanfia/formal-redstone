import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `432 ≤ j < 456` (`pulses_432`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 432 pulses. -/
def start_432 : Level := canon 432

checkpoints pulse432 := schedule from start_432

theorem pulse_432 : Pulse 432 :=
  pulse_of_run pulse432_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 433 pulses. -/
def start_433 : Level := canon 433

checkpoints pulse433 := schedule from start_433

theorem pulse_433 : Pulse 433 :=
  pulse_of_run pulse433_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 434 pulses. -/
def start_434 : Level := canon 434

checkpoints pulse434 := schedule from start_434

theorem pulse_434 : Pulse 434 :=
  pulse_of_run pulse434_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 435 pulses. -/
def start_435 : Level := canon 435

checkpoints pulse435 := schedule from start_435

theorem pulse_435 : Pulse 435 :=
  pulse_of_run pulse435_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 436 pulses. -/
def start_436 : Level := canon 436

checkpoints pulse436 := schedule from start_436

theorem pulse_436 : Pulse 436 :=
  pulse_of_run pulse436_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 437 pulses. -/
def start_437 : Level := canon 437

checkpoints pulse437 := schedule from start_437

theorem pulse_437 : Pulse 437 :=
  pulse_of_run pulse437_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 438 pulses. -/
def start_438 : Level := canon 438

checkpoints pulse438 := schedule from start_438

theorem pulse_438 : Pulse 438 :=
  pulse_of_run pulse438_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 439 pulses. -/
def start_439 : Level := canon 439

checkpoints pulse439 := schedule from start_439

theorem pulse_439 : Pulse 439 :=
  pulse_of_run pulse439_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 440 pulses. -/
def start_440 : Level := canon 440

checkpoints pulse440 := schedule from start_440

theorem pulse_440 : Pulse 440 :=
  pulse_of_run pulse440_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 441 pulses. -/
def start_441 : Level := canon 441

checkpoints pulse441 := schedule from start_441

theorem pulse_441 : Pulse 441 :=
  pulse_of_run pulse441_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 442 pulses. -/
def start_442 : Level := canon 442

checkpoints pulse442 := schedule from start_442

theorem pulse_442 : Pulse 442 :=
  pulse_of_run pulse442_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 443 pulses. -/
def start_443 : Level := canon 443

checkpoints pulse443 := schedule from start_443

theorem pulse_443 : Pulse 443 :=
  pulse_of_run pulse443_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 444 pulses. -/
def start_444 : Level := canon 444

checkpoints pulse444 := schedule from start_444

theorem pulse_444 : Pulse 444 :=
  pulse_of_run pulse444_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 445 pulses. -/
def start_445 : Level := canon 445

checkpoints pulse445 := schedule from start_445

theorem pulse_445 : Pulse 445 :=
  pulse_of_run pulse445_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 446 pulses. -/
def start_446 : Level := canon 446

checkpoints pulse446 := schedule from start_446

theorem pulse_446 : Pulse 446 :=
  pulse_of_run pulse446_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 447 pulses. -/
def start_447 : Level := canon 447

checkpoints pulse447 := schedule from start_447

theorem pulse_447 : Pulse 447 :=
  pulse_of_run pulse447_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 448 pulses. -/
def start_448 : Level := canon 448

checkpoints pulse448 := schedule from start_448

theorem pulse_448 : Pulse 448 :=
  pulse_of_run pulse448_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 449 pulses. -/
def start_449 : Level := canon 449

checkpoints pulse449 := schedule from start_449

theorem pulse_449 : Pulse 449 :=
  pulse_of_run pulse449_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 450 pulses. -/
def start_450 : Level := canon 450

checkpoints pulse450 := schedule from start_450

theorem pulse_450 : Pulse 450 :=
  pulse_of_run pulse450_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 451 pulses. -/
def start_451 : Level := canon 451

checkpoints pulse451 := schedule from start_451

theorem pulse_451 : Pulse 451 :=
  pulse_of_run pulse451_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 452 pulses. -/
def start_452 : Level := canon 452

checkpoints pulse452 := schedule from start_452

theorem pulse_452 : Pulse 452 :=
  pulse_of_run pulse452_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 453 pulses. -/
def start_453 : Level := canon 453

checkpoints pulse453 := schedule from start_453

theorem pulse_453 : Pulse 453 :=
  pulse_of_run pulse453_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 454 pulses. -/
def start_454 : Level := canon 454

checkpoints pulse454 := schedule from start_454

theorem pulse_454 : Pulse 454 :=
  pulse_of_run pulse454_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 455 pulses. -/
def start_455 : Level := canon 455

checkpoints pulse455 := schedule from start_455

theorem pulse_455 : Pulse 455 :=
  pulse_of_run pulse455_run (by circuit_decide) (by circuit_decide)

theorem pulses_432 (j : ℕ) (h1 : 432 ≤ j) (h2 : j < 456) : Pulse j := by
  interval_cases j
  exacts [
    pulse_432, pulse_433, pulse_434, pulse_435, pulse_436, pulse_437, pulse_438, pulse_439,
    pulse_440, pulse_441, pulse_442, pulse_443, pulse_444, pulse_445, pulse_446, pulse_447,
    pulse_448, pulse_449, pulse_450, pulse_451, pulse_452, pulse_453, pulse_454, pulse_455]

assert_standard_axioms pulses_432

end Redstone.Exhaustive.DropperTFF
