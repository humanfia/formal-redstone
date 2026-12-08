import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `456 ≤ j < 480` (`pulses_456`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 456 pulses. -/
def start_456 : Level := canon 456

checkpoints pulse456 := schedule from start_456

theorem pulse_456 : Pulse 456 :=
  pulse_of_run pulse456_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 457 pulses. -/
def start_457 : Level := canon 457

checkpoints pulse457 := schedule from start_457

theorem pulse_457 : Pulse 457 :=
  pulse_of_run pulse457_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 458 pulses. -/
def start_458 : Level := canon 458

checkpoints pulse458 := schedule from start_458

theorem pulse_458 : Pulse 458 :=
  pulse_of_run pulse458_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 459 pulses. -/
def start_459 : Level := canon 459

checkpoints pulse459 := schedule from start_459

theorem pulse_459 : Pulse 459 :=
  pulse_of_run pulse459_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 460 pulses. -/
def start_460 : Level := canon 460

checkpoints pulse460 := schedule from start_460

theorem pulse_460 : Pulse 460 :=
  pulse_of_run pulse460_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 461 pulses. -/
def start_461 : Level := canon 461

checkpoints pulse461 := schedule from start_461

theorem pulse_461 : Pulse 461 :=
  pulse_of_run pulse461_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 462 pulses. -/
def start_462 : Level := canon 462

checkpoints pulse462 := schedule from start_462

theorem pulse_462 : Pulse 462 :=
  pulse_of_run pulse462_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 463 pulses. -/
def start_463 : Level := canon 463

checkpoints pulse463 := schedule from start_463

theorem pulse_463 : Pulse 463 :=
  pulse_of_run pulse463_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 464 pulses. -/
def start_464 : Level := canon 464

checkpoints pulse464 := schedule from start_464

theorem pulse_464 : Pulse 464 :=
  pulse_of_run pulse464_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 465 pulses. -/
def start_465 : Level := canon 465

checkpoints pulse465 := schedule from start_465

theorem pulse_465 : Pulse 465 :=
  pulse_of_run pulse465_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 466 pulses. -/
def start_466 : Level := canon 466

checkpoints pulse466 := schedule from start_466

theorem pulse_466 : Pulse 466 :=
  pulse_of_run pulse466_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 467 pulses. -/
def start_467 : Level := canon 467

checkpoints pulse467 := schedule from start_467

theorem pulse_467 : Pulse 467 :=
  pulse_of_run pulse467_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 468 pulses. -/
def start_468 : Level := canon 468

checkpoints pulse468 := schedule from start_468

theorem pulse_468 : Pulse 468 :=
  pulse_of_run pulse468_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 469 pulses. -/
def start_469 : Level := canon 469

checkpoints pulse469 := schedule from start_469

theorem pulse_469 : Pulse 469 :=
  pulse_of_run pulse469_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 470 pulses. -/
def start_470 : Level := canon 470

checkpoints pulse470 := schedule from start_470

theorem pulse_470 : Pulse 470 :=
  pulse_of_run pulse470_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 471 pulses. -/
def start_471 : Level := canon 471

checkpoints pulse471 := schedule from start_471

theorem pulse_471 : Pulse 471 :=
  pulse_of_run pulse471_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 472 pulses. -/
def start_472 : Level := canon 472

checkpoints pulse472 := schedule from start_472

theorem pulse_472 : Pulse 472 :=
  pulse_of_run pulse472_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 473 pulses. -/
def start_473 : Level := canon 473

checkpoints pulse473 := schedule from start_473

theorem pulse_473 : Pulse 473 :=
  pulse_of_run pulse473_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 474 pulses. -/
def start_474 : Level := canon 474

checkpoints pulse474 := schedule from start_474

theorem pulse_474 : Pulse 474 :=
  pulse_of_run pulse474_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 475 pulses. -/
def start_475 : Level := canon 475

checkpoints pulse475 := schedule from start_475

theorem pulse_475 : Pulse 475 :=
  pulse_of_run pulse475_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 476 pulses. -/
def start_476 : Level := canon 476

checkpoints pulse476 := schedule from start_476

theorem pulse_476 : Pulse 476 :=
  pulse_of_run pulse476_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 477 pulses. -/
def start_477 : Level := canon 477

checkpoints pulse477 := schedule from start_477

theorem pulse_477 : Pulse 477 :=
  pulse_of_run pulse477_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 478 pulses. -/
def start_478 : Level := canon 478

checkpoints pulse478 := schedule from start_478

theorem pulse_478 : Pulse 478 :=
  pulse_of_run pulse478_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 479 pulses. -/
def start_479 : Level := canon 479

checkpoints pulse479 := schedule from start_479

theorem pulse_479 : Pulse 479 :=
  pulse_of_run pulse479_run (by circuit_decide) (by circuit_decide)

theorem pulses_456 (j : ℕ) (h1 : 456 ≤ j) (h2 : j < 480) : Pulse j := by
  interval_cases j
  exacts [
    pulse_456, pulse_457, pulse_458, pulse_459, pulse_460, pulse_461, pulse_462, pulse_463,
    pulse_464, pulse_465, pulse_466, pulse_467, pulse_468, pulse_469, pulse_470, pulse_471,
    pulse_472, pulse_473, pulse_474, pulse_475, pulse_476, pulse_477, pulse_478, pulse_479]

assert_standard_axioms pulses_456

end Redstone.Exhaustive.DropperTFF
