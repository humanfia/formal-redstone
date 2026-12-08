import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `504 ≤ j < 528` (`pulses_504`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 504 pulses. -/
def start_504 : Level := canon 504

checkpoints pulse504 := schedule from start_504

theorem pulse_504 : Pulse 504 :=
  pulse_of_run pulse504_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 505 pulses. -/
def start_505 : Level := canon 505

checkpoints pulse505 := schedule from start_505

theorem pulse_505 : Pulse 505 :=
  pulse_of_run pulse505_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 506 pulses. -/
def start_506 : Level := canon 506

checkpoints pulse506 := schedule from start_506

theorem pulse_506 : Pulse 506 :=
  pulse_of_run pulse506_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 507 pulses. -/
def start_507 : Level := canon 507

checkpoints pulse507 := schedule from start_507

theorem pulse_507 : Pulse 507 :=
  pulse_of_run pulse507_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 508 pulses. -/
def start_508 : Level := canon 508

checkpoints pulse508 := schedule from start_508

theorem pulse_508 : Pulse 508 :=
  pulse_of_run pulse508_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 509 pulses. -/
def start_509 : Level := canon 509

checkpoints pulse509 := schedule from start_509

theorem pulse_509 : Pulse 509 :=
  pulse_of_run pulse509_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 510 pulses. -/
def start_510 : Level := canon 510

checkpoints pulse510 := schedule from start_510

theorem pulse_510 : Pulse 510 :=
  pulse_of_run pulse510_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 511 pulses. -/
def start_511 : Level := canon 511

checkpoints pulse511 := schedule from start_511

theorem pulse_511 : Pulse 511 :=
  pulse_of_run pulse511_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 512 pulses. -/
def start_512 : Level := canon 512

checkpoints pulse512 := schedule from start_512

theorem pulse_512 : Pulse 512 :=
  pulse_of_run pulse512_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 513 pulses. -/
def start_513 : Level := canon 513

checkpoints pulse513 := schedule from start_513

theorem pulse_513 : Pulse 513 :=
  pulse_of_run pulse513_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 514 pulses. -/
def start_514 : Level := canon 514

checkpoints pulse514 := schedule from start_514

theorem pulse_514 : Pulse 514 :=
  pulse_of_run pulse514_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 515 pulses. -/
def start_515 : Level := canon 515

checkpoints pulse515 := schedule from start_515

theorem pulse_515 : Pulse 515 :=
  pulse_of_run pulse515_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 516 pulses. -/
def start_516 : Level := canon 516

checkpoints pulse516 := schedule from start_516

theorem pulse_516 : Pulse 516 :=
  pulse_of_run pulse516_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 517 pulses. -/
def start_517 : Level := canon 517

checkpoints pulse517 := schedule from start_517

theorem pulse_517 : Pulse 517 :=
  pulse_of_run pulse517_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 518 pulses. -/
def start_518 : Level := canon 518

checkpoints pulse518 := schedule from start_518

theorem pulse_518 : Pulse 518 :=
  pulse_of_run pulse518_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 519 pulses. -/
def start_519 : Level := canon 519

checkpoints pulse519 := schedule from start_519

theorem pulse_519 : Pulse 519 :=
  pulse_of_run pulse519_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 520 pulses. -/
def start_520 : Level := canon 520

checkpoints pulse520 := schedule from start_520

theorem pulse_520 : Pulse 520 :=
  pulse_of_run pulse520_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 521 pulses. -/
def start_521 : Level := canon 521

checkpoints pulse521 := schedule from start_521

theorem pulse_521 : Pulse 521 :=
  pulse_of_run pulse521_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 522 pulses. -/
def start_522 : Level := canon 522

checkpoints pulse522 := schedule from start_522

theorem pulse_522 : Pulse 522 :=
  pulse_of_run pulse522_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 523 pulses. -/
def start_523 : Level := canon 523

checkpoints pulse523 := schedule from start_523

theorem pulse_523 : Pulse 523 :=
  pulse_of_run pulse523_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 524 pulses. -/
def start_524 : Level := canon 524

checkpoints pulse524 := schedule from start_524

theorem pulse_524 : Pulse 524 :=
  pulse_of_run pulse524_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 525 pulses. -/
def start_525 : Level := canon 525

checkpoints pulse525 := schedule from start_525

theorem pulse_525 : Pulse 525 :=
  pulse_of_run pulse525_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 526 pulses. -/
def start_526 : Level := canon 526

checkpoints pulse526 := schedule from start_526

theorem pulse_526 : Pulse 526 :=
  pulse_of_run pulse526_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 527 pulses. -/
def start_527 : Level := canon 527

checkpoints pulse527 := schedule from start_527

theorem pulse_527 : Pulse 527 :=
  pulse_of_run pulse527_run (by circuit_decide) (by circuit_decide)

theorem pulses_504 (j : ℕ) (h1 : 504 ≤ j) (h2 : j < 528) : Pulse j := by
  interval_cases j
  exacts [
    pulse_504, pulse_505, pulse_506, pulse_507, pulse_508, pulse_509, pulse_510, pulse_511,
    pulse_512, pulse_513, pulse_514, pulse_515, pulse_516, pulse_517, pulse_518, pulse_519,
    pulse_520, pulse_521, pulse_522, pulse_523, pulse_524, pulse_525, pulse_526, pulse_527]

assert_standard_axioms pulses_504

end Redstone.Exhaustive.DropperTFF
