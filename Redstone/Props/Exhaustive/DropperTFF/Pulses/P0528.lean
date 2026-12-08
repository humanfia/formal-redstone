import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `528 ≤ j < 552` (`pulses_528`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 528 pulses. -/
def start_528 : Level := canon 528

checkpoints pulse528 := schedule from start_528

theorem pulse_528 : Pulse 528 :=
  pulse_of_run pulse528_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 529 pulses. -/
def start_529 : Level := canon 529

checkpoints pulse529 := schedule from start_529

theorem pulse_529 : Pulse 529 :=
  pulse_of_run pulse529_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 530 pulses. -/
def start_530 : Level := canon 530

checkpoints pulse530 := schedule from start_530

theorem pulse_530 : Pulse 530 :=
  pulse_of_run pulse530_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 531 pulses. -/
def start_531 : Level := canon 531

checkpoints pulse531 := schedule from start_531

theorem pulse_531 : Pulse 531 :=
  pulse_of_run pulse531_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 532 pulses. -/
def start_532 : Level := canon 532

checkpoints pulse532 := schedule from start_532

theorem pulse_532 : Pulse 532 :=
  pulse_of_run pulse532_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 533 pulses. -/
def start_533 : Level := canon 533

checkpoints pulse533 := schedule from start_533

theorem pulse_533 : Pulse 533 :=
  pulse_of_run pulse533_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 534 pulses. -/
def start_534 : Level := canon 534

checkpoints pulse534 := schedule from start_534

theorem pulse_534 : Pulse 534 :=
  pulse_of_run pulse534_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 535 pulses. -/
def start_535 : Level := canon 535

checkpoints pulse535 := schedule from start_535

theorem pulse_535 : Pulse 535 :=
  pulse_of_run pulse535_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 536 pulses. -/
def start_536 : Level := canon 536

checkpoints pulse536 := schedule from start_536

theorem pulse_536 : Pulse 536 :=
  pulse_of_run pulse536_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 537 pulses. -/
def start_537 : Level := canon 537

checkpoints pulse537 := schedule from start_537

theorem pulse_537 : Pulse 537 :=
  pulse_of_run pulse537_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 538 pulses. -/
def start_538 : Level := canon 538

checkpoints pulse538 := schedule from start_538

theorem pulse_538 : Pulse 538 :=
  pulse_of_run pulse538_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 539 pulses. -/
def start_539 : Level := canon 539

checkpoints pulse539 := schedule from start_539

theorem pulse_539 : Pulse 539 :=
  pulse_of_run pulse539_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 540 pulses. -/
def start_540 : Level := canon 540

checkpoints pulse540 := schedule from start_540

theorem pulse_540 : Pulse 540 :=
  pulse_of_run pulse540_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 541 pulses. -/
def start_541 : Level := canon 541

checkpoints pulse541 := schedule from start_541

theorem pulse_541 : Pulse 541 :=
  pulse_of_run pulse541_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 542 pulses. -/
def start_542 : Level := canon 542

checkpoints pulse542 := schedule from start_542

theorem pulse_542 : Pulse 542 :=
  pulse_of_run pulse542_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 543 pulses. -/
def start_543 : Level := canon 543

checkpoints pulse543 := schedule from start_543

theorem pulse_543 : Pulse 543 :=
  pulse_of_run pulse543_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 544 pulses. -/
def start_544 : Level := canon 544

checkpoints pulse544 := schedule from start_544

theorem pulse_544 : Pulse 544 :=
  pulse_of_run pulse544_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 545 pulses. -/
def start_545 : Level := canon 545

checkpoints pulse545 := schedule from start_545

theorem pulse_545 : Pulse 545 :=
  pulse_of_run pulse545_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 546 pulses. -/
def start_546 : Level := canon 546

checkpoints pulse546 := schedule from start_546

theorem pulse_546 : Pulse 546 :=
  pulse_of_run pulse546_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 547 pulses. -/
def start_547 : Level := canon 547

checkpoints pulse547 := schedule from start_547

theorem pulse_547 : Pulse 547 :=
  pulse_of_run pulse547_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 548 pulses. -/
def start_548 : Level := canon 548

checkpoints pulse548 := schedule from start_548

theorem pulse_548 : Pulse 548 :=
  pulse_of_run pulse548_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 549 pulses. -/
def start_549 : Level := canon 549

checkpoints pulse549 := schedule from start_549

theorem pulse_549 : Pulse 549 :=
  pulse_of_run pulse549_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 550 pulses. -/
def start_550 : Level := canon 550

checkpoints pulse550 := schedule from start_550

theorem pulse_550 : Pulse 550 :=
  pulse_of_run pulse550_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 551 pulses. -/
def start_551 : Level := canon 551

checkpoints pulse551 := schedule from start_551

theorem pulse_551 : Pulse 551 :=
  pulse_of_run pulse551_run (by circuit_decide) (by circuit_decide)

theorem pulses_528 (j : ℕ) (h1 : 528 ≤ j) (h2 : j < 552) : Pulse j := by
  interval_cases j
  exacts [
    pulse_528, pulse_529, pulse_530, pulse_531, pulse_532, pulse_533, pulse_534, pulse_535,
    pulse_536, pulse_537, pulse_538, pulse_539, pulse_540, pulse_541, pulse_542, pulse_543,
    pulse_544, pulse_545, pulse_546, pulse_547, pulse_548, pulse_549, pulse_550, pulse_551]

assert_standard_axioms pulses_528

end Redstone.Exhaustive.DropperTFF
