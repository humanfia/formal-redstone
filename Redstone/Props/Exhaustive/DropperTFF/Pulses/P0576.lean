import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `576 ≤ j < 600` (`pulses_576`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 576 pulses. -/
def start_576 : Level := canon 576

checkpoints pulse576 := schedule from start_576

theorem pulse_576 : Pulse 576 :=
  pulse_of_run pulse576_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 577 pulses. -/
def start_577 : Level := canon 577

checkpoints pulse577 := schedule from start_577

theorem pulse_577 : Pulse 577 :=
  pulse_of_run pulse577_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 578 pulses. -/
def start_578 : Level := canon 578

checkpoints pulse578 := schedule from start_578

theorem pulse_578 : Pulse 578 :=
  pulse_of_run pulse578_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 579 pulses. -/
def start_579 : Level := canon 579

checkpoints pulse579 := schedule from start_579

theorem pulse_579 : Pulse 579 :=
  pulse_of_run pulse579_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 580 pulses. -/
def start_580 : Level := canon 580

checkpoints pulse580 := schedule from start_580

theorem pulse_580 : Pulse 580 :=
  pulse_of_run pulse580_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 581 pulses. -/
def start_581 : Level := canon 581

checkpoints pulse581 := schedule from start_581

theorem pulse_581 : Pulse 581 :=
  pulse_of_run pulse581_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 582 pulses. -/
def start_582 : Level := canon 582

checkpoints pulse582 := schedule from start_582

theorem pulse_582 : Pulse 582 :=
  pulse_of_run pulse582_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 583 pulses. -/
def start_583 : Level := canon 583

checkpoints pulse583 := schedule from start_583

theorem pulse_583 : Pulse 583 :=
  pulse_of_run pulse583_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 584 pulses. -/
def start_584 : Level := canon 584

checkpoints pulse584 := schedule from start_584

theorem pulse_584 : Pulse 584 :=
  pulse_of_run pulse584_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 585 pulses. -/
def start_585 : Level := canon 585

checkpoints pulse585 := schedule from start_585

theorem pulse_585 : Pulse 585 :=
  pulse_of_run pulse585_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 586 pulses. -/
def start_586 : Level := canon 586

checkpoints pulse586 := schedule from start_586

theorem pulse_586 : Pulse 586 :=
  pulse_of_run pulse586_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 587 pulses. -/
def start_587 : Level := canon 587

checkpoints pulse587 := schedule from start_587

theorem pulse_587 : Pulse 587 :=
  pulse_of_run pulse587_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 588 pulses. -/
def start_588 : Level := canon 588

checkpoints pulse588 := schedule from start_588

theorem pulse_588 : Pulse 588 :=
  pulse_of_run pulse588_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 589 pulses. -/
def start_589 : Level := canon 589

checkpoints pulse589 := schedule from start_589

theorem pulse_589 : Pulse 589 :=
  pulse_of_run pulse589_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 590 pulses. -/
def start_590 : Level := canon 590

checkpoints pulse590 := schedule from start_590

theorem pulse_590 : Pulse 590 :=
  pulse_of_run pulse590_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 591 pulses. -/
def start_591 : Level := canon 591

checkpoints pulse591 := schedule from start_591

theorem pulse_591 : Pulse 591 :=
  pulse_of_run pulse591_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 592 pulses. -/
def start_592 : Level := canon 592

checkpoints pulse592 := schedule from start_592

theorem pulse_592 : Pulse 592 :=
  pulse_of_run pulse592_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 593 pulses. -/
def start_593 : Level := canon 593

checkpoints pulse593 := schedule from start_593

theorem pulse_593 : Pulse 593 :=
  pulse_of_run pulse593_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 594 pulses. -/
def start_594 : Level := canon 594

checkpoints pulse594 := schedule from start_594

theorem pulse_594 : Pulse 594 :=
  pulse_of_run pulse594_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 595 pulses. -/
def start_595 : Level := canon 595

checkpoints pulse595 := schedule from start_595

theorem pulse_595 : Pulse 595 :=
  pulse_of_run pulse595_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 596 pulses. -/
def start_596 : Level := canon 596

checkpoints pulse596 := schedule from start_596

theorem pulse_596 : Pulse 596 :=
  pulse_of_run pulse596_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 597 pulses. -/
def start_597 : Level := canon 597

checkpoints pulse597 := schedule from start_597

theorem pulse_597 : Pulse 597 :=
  pulse_of_run pulse597_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 598 pulses. -/
def start_598 : Level := canon 598

checkpoints pulse598 := schedule from start_598

theorem pulse_598 : Pulse 598 :=
  pulse_of_run pulse598_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 599 pulses. -/
def start_599 : Level := canon 599

checkpoints pulse599 := schedule from start_599

theorem pulse_599 : Pulse 599 :=
  pulse_of_run pulse599_run (by circuit_decide) (by circuit_decide)

theorem pulses_576 (j : ℕ) (h1 : 576 ≤ j) (h2 : j < 600) : Pulse j := by
  interval_cases j
  exacts [
    pulse_576, pulse_577, pulse_578, pulse_579, pulse_580, pulse_581, pulse_582, pulse_583,
    pulse_584, pulse_585, pulse_586, pulse_587, pulse_588, pulse_589, pulse_590, pulse_591,
    pulse_592, pulse_593, pulse_594, pulse_595, pulse_596, pulse_597, pulse_598, pulse_599]

assert_standard_axioms pulses_576

end Redstone.Exhaustive.DropperTFF
