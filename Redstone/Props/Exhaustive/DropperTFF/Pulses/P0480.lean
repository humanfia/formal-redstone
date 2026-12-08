import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `480 ≤ j < 504` (`pulses_480`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 480 pulses. -/
def start_480 : Level := canon 480

checkpoints pulse480 := schedule from start_480

theorem pulse_480 : Pulse 480 :=
  pulse_of_run pulse480_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 481 pulses. -/
def start_481 : Level := canon 481

checkpoints pulse481 := schedule from start_481

theorem pulse_481 : Pulse 481 :=
  pulse_of_run pulse481_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 482 pulses. -/
def start_482 : Level := canon 482

checkpoints pulse482 := schedule from start_482

theorem pulse_482 : Pulse 482 :=
  pulse_of_run pulse482_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 483 pulses. -/
def start_483 : Level := canon 483

checkpoints pulse483 := schedule from start_483

theorem pulse_483 : Pulse 483 :=
  pulse_of_run pulse483_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 484 pulses. -/
def start_484 : Level := canon 484

checkpoints pulse484 := schedule from start_484

theorem pulse_484 : Pulse 484 :=
  pulse_of_run pulse484_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 485 pulses. -/
def start_485 : Level := canon 485

checkpoints pulse485 := schedule from start_485

theorem pulse_485 : Pulse 485 :=
  pulse_of_run pulse485_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 486 pulses. -/
def start_486 : Level := canon 486

checkpoints pulse486 := schedule from start_486

theorem pulse_486 : Pulse 486 :=
  pulse_of_run pulse486_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 487 pulses. -/
def start_487 : Level := canon 487

checkpoints pulse487 := schedule from start_487

theorem pulse_487 : Pulse 487 :=
  pulse_of_run pulse487_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 488 pulses. -/
def start_488 : Level := canon 488

checkpoints pulse488 := schedule from start_488

theorem pulse_488 : Pulse 488 :=
  pulse_of_run pulse488_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 489 pulses. -/
def start_489 : Level := canon 489

checkpoints pulse489 := schedule from start_489

theorem pulse_489 : Pulse 489 :=
  pulse_of_run pulse489_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 490 pulses. -/
def start_490 : Level := canon 490

checkpoints pulse490 := schedule from start_490

theorem pulse_490 : Pulse 490 :=
  pulse_of_run pulse490_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 491 pulses. -/
def start_491 : Level := canon 491

checkpoints pulse491 := schedule from start_491

theorem pulse_491 : Pulse 491 :=
  pulse_of_run pulse491_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 492 pulses. -/
def start_492 : Level := canon 492

checkpoints pulse492 := schedule from start_492

theorem pulse_492 : Pulse 492 :=
  pulse_of_run pulse492_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 493 pulses. -/
def start_493 : Level := canon 493

checkpoints pulse493 := schedule from start_493

theorem pulse_493 : Pulse 493 :=
  pulse_of_run pulse493_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 494 pulses. -/
def start_494 : Level := canon 494

checkpoints pulse494 := schedule from start_494

theorem pulse_494 : Pulse 494 :=
  pulse_of_run pulse494_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 495 pulses. -/
def start_495 : Level := canon 495

checkpoints pulse495 := schedule from start_495

theorem pulse_495 : Pulse 495 :=
  pulse_of_run pulse495_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 496 pulses. -/
def start_496 : Level := canon 496

checkpoints pulse496 := schedule from start_496

theorem pulse_496 : Pulse 496 :=
  pulse_of_run pulse496_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 497 pulses. -/
def start_497 : Level := canon 497

checkpoints pulse497 := schedule from start_497

theorem pulse_497 : Pulse 497 :=
  pulse_of_run pulse497_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 498 pulses. -/
def start_498 : Level := canon 498

checkpoints pulse498 := schedule from start_498

theorem pulse_498 : Pulse 498 :=
  pulse_of_run pulse498_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 499 pulses. -/
def start_499 : Level := canon 499

checkpoints pulse499 := schedule from start_499

theorem pulse_499 : Pulse 499 :=
  pulse_of_run pulse499_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 500 pulses. -/
def start_500 : Level := canon 500

checkpoints pulse500 := schedule from start_500

theorem pulse_500 : Pulse 500 :=
  pulse_of_run pulse500_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 501 pulses. -/
def start_501 : Level := canon 501

checkpoints pulse501 := schedule from start_501

theorem pulse_501 : Pulse 501 :=
  pulse_of_run pulse501_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 502 pulses. -/
def start_502 : Level := canon 502

checkpoints pulse502 := schedule from start_502

theorem pulse_502 : Pulse 502 :=
  pulse_of_run pulse502_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 503 pulses. -/
def start_503 : Level := canon 503

checkpoints pulse503 := schedule from start_503

theorem pulse_503 : Pulse 503 :=
  pulse_of_run pulse503_run (by circuit_decide) (by circuit_decide)

theorem pulses_480 (j : ℕ) (h1 : 480 ≤ j) (h2 : j < 504) : Pulse j := by
  interval_cases j
  exacts [
    pulse_480, pulse_481, pulse_482, pulse_483, pulse_484, pulse_485, pulse_486, pulse_487,
    pulse_488, pulse_489, pulse_490, pulse_491, pulse_492, pulse_493, pulse_494, pulse_495,
    pulse_496, pulse_497, pulse_498, pulse_499, pulse_500, pulse_501, pulse_502, pulse_503]

assert_standard_axioms pulses_480

end Redstone.Exhaustive.DropperTFF
