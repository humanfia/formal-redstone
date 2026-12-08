import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `552 ≤ j < 576` (`pulses_552`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 552 pulses. -/
def start_552 : Level := canon 552

checkpoints pulse552 := schedule from start_552

theorem pulse_552 : Pulse 552 :=
  pulse_of_run pulse552_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 553 pulses. -/
def start_553 : Level := canon 553

checkpoints pulse553 := schedule from start_553

theorem pulse_553 : Pulse 553 :=
  pulse_of_run pulse553_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 554 pulses. -/
def start_554 : Level := canon 554

checkpoints pulse554 := schedule from start_554

theorem pulse_554 : Pulse 554 :=
  pulse_of_run pulse554_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 555 pulses. -/
def start_555 : Level := canon 555

checkpoints pulse555 := schedule from start_555

theorem pulse_555 : Pulse 555 :=
  pulse_of_run pulse555_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 556 pulses. -/
def start_556 : Level := canon 556

checkpoints pulse556 := schedule from start_556

theorem pulse_556 : Pulse 556 :=
  pulse_of_run pulse556_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 557 pulses. -/
def start_557 : Level := canon 557

checkpoints pulse557 := schedule from start_557

theorem pulse_557 : Pulse 557 :=
  pulse_of_run pulse557_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 558 pulses. -/
def start_558 : Level := canon 558

checkpoints pulse558 := schedule from start_558

theorem pulse_558 : Pulse 558 :=
  pulse_of_run pulse558_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 559 pulses. -/
def start_559 : Level := canon 559

checkpoints pulse559 := schedule from start_559

theorem pulse_559 : Pulse 559 :=
  pulse_of_run pulse559_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 560 pulses. -/
def start_560 : Level := canon 560

checkpoints pulse560 := schedule from start_560

theorem pulse_560 : Pulse 560 :=
  pulse_of_run pulse560_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 561 pulses. -/
def start_561 : Level := canon 561

checkpoints pulse561 := schedule from start_561

theorem pulse_561 : Pulse 561 :=
  pulse_of_run pulse561_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 562 pulses. -/
def start_562 : Level := canon 562

checkpoints pulse562 := schedule from start_562

theorem pulse_562 : Pulse 562 :=
  pulse_of_run pulse562_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 563 pulses. -/
def start_563 : Level := canon 563

checkpoints pulse563 := schedule from start_563

theorem pulse_563 : Pulse 563 :=
  pulse_of_run pulse563_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 564 pulses. -/
def start_564 : Level := canon 564

checkpoints pulse564 := schedule from start_564

theorem pulse_564 : Pulse 564 :=
  pulse_of_run pulse564_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 565 pulses. -/
def start_565 : Level := canon 565

checkpoints pulse565 := schedule from start_565

theorem pulse_565 : Pulse 565 :=
  pulse_of_run pulse565_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 566 pulses. -/
def start_566 : Level := canon 566

checkpoints pulse566 := schedule from start_566

theorem pulse_566 : Pulse 566 :=
  pulse_of_run pulse566_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 567 pulses. -/
def start_567 : Level := canon 567

checkpoints pulse567 := schedule from start_567

theorem pulse_567 : Pulse 567 :=
  pulse_of_run pulse567_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 568 pulses. -/
def start_568 : Level := canon 568

checkpoints pulse568 := schedule from start_568

theorem pulse_568 : Pulse 568 :=
  pulse_of_run pulse568_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 569 pulses. -/
def start_569 : Level := canon 569

checkpoints pulse569 := schedule from start_569

theorem pulse_569 : Pulse 569 :=
  pulse_of_run pulse569_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 570 pulses. -/
def start_570 : Level := canon 570

checkpoints pulse570 := schedule from start_570

theorem pulse_570 : Pulse 570 :=
  pulse_of_run pulse570_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 571 pulses. -/
def start_571 : Level := canon 571

checkpoints pulse571 := schedule from start_571

theorem pulse_571 : Pulse 571 :=
  pulse_of_run pulse571_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 572 pulses. -/
def start_572 : Level := canon 572

checkpoints pulse572 := schedule from start_572

theorem pulse_572 : Pulse 572 :=
  pulse_of_run pulse572_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 573 pulses. -/
def start_573 : Level := canon 573

checkpoints pulse573 := schedule from start_573

theorem pulse_573 : Pulse 573 :=
  pulse_of_run pulse573_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 574 pulses. -/
def start_574 : Level := canon 574

checkpoints pulse574 := schedule from start_574

theorem pulse_574 : Pulse 574 :=
  pulse_of_run pulse574_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 575 pulses. -/
def start_575 : Level := canon 575

checkpoints pulse575 := schedule from start_575

theorem pulse_575 : Pulse 575 :=
  pulse_of_run pulse575_run (by circuit_decide) (by circuit_decide)

theorem pulses_552 (j : ℕ) (h1 : 552 ≤ j) (h2 : j < 576) : Pulse j := by
  interval_cases j
  exacts [
    pulse_552, pulse_553, pulse_554, pulse_555, pulse_556, pulse_557, pulse_558, pulse_559,
    pulse_560, pulse_561, pulse_562, pulse_563, pulse_564, pulse_565, pulse_566, pulse_567,
    pulse_568, pulse_569, pulse_570, pulse_571, pulse_572, pulse_573, pulse_574, pulse_575]

assert_standard_axioms pulses_552

end Redstone.Exhaustive.DropperTFF
