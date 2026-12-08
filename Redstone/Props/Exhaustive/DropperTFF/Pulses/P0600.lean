import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `600 ≤ j < 624` (`pulses_600`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 600 pulses. -/
def start_600 : Level := canon 600

checkpoints pulse600 := schedule from start_600

theorem pulse_600 : Pulse 600 :=
  pulse_of_run pulse600_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 601 pulses. -/
def start_601 : Level := canon 601

checkpoints pulse601 := schedule from start_601

theorem pulse_601 : Pulse 601 :=
  pulse_of_run pulse601_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 602 pulses. -/
def start_602 : Level := canon 602

checkpoints pulse602 := schedule from start_602

theorem pulse_602 : Pulse 602 :=
  pulse_of_run pulse602_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 603 pulses. -/
def start_603 : Level := canon 603

checkpoints pulse603 := schedule from start_603

theorem pulse_603 : Pulse 603 :=
  pulse_of_run pulse603_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 604 pulses. -/
def start_604 : Level := canon 604

checkpoints pulse604 := schedule from start_604

theorem pulse_604 : Pulse 604 :=
  pulse_of_run pulse604_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 605 pulses. -/
def start_605 : Level := canon 605

checkpoints pulse605 := schedule from start_605

theorem pulse_605 : Pulse 605 :=
  pulse_of_run pulse605_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 606 pulses. -/
def start_606 : Level := canon 606

checkpoints pulse606 := schedule from start_606

theorem pulse_606 : Pulse 606 :=
  pulse_of_run pulse606_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 607 pulses. -/
def start_607 : Level := canon 607

checkpoints pulse607 := schedule from start_607

theorem pulse_607 : Pulse 607 :=
  pulse_of_run pulse607_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 608 pulses. -/
def start_608 : Level := canon 608

checkpoints pulse608 := schedule from start_608

theorem pulse_608 : Pulse 608 :=
  pulse_of_run pulse608_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 609 pulses. -/
def start_609 : Level := canon 609

checkpoints pulse609 := schedule from start_609

theorem pulse_609 : Pulse 609 :=
  pulse_of_run pulse609_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 610 pulses. -/
def start_610 : Level := canon 610

checkpoints pulse610 := schedule from start_610

theorem pulse_610 : Pulse 610 :=
  pulse_of_run pulse610_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 611 pulses. -/
def start_611 : Level := canon 611

checkpoints pulse611 := schedule from start_611

theorem pulse_611 : Pulse 611 :=
  pulse_of_run pulse611_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 612 pulses. -/
def start_612 : Level := canon 612

checkpoints pulse612 := schedule from start_612

theorem pulse_612 : Pulse 612 :=
  pulse_of_run pulse612_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 613 pulses. -/
def start_613 : Level := canon 613

checkpoints pulse613 := schedule from start_613

theorem pulse_613 : Pulse 613 :=
  pulse_of_run pulse613_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 614 pulses. -/
def start_614 : Level := canon 614

checkpoints pulse614 := schedule from start_614

theorem pulse_614 : Pulse 614 :=
  pulse_of_run pulse614_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 615 pulses. -/
def start_615 : Level := canon 615

checkpoints pulse615 := schedule from start_615

theorem pulse_615 : Pulse 615 :=
  pulse_of_run pulse615_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 616 pulses. -/
def start_616 : Level := canon 616

checkpoints pulse616 := schedule from start_616

theorem pulse_616 : Pulse 616 :=
  pulse_of_run pulse616_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 617 pulses. -/
def start_617 : Level := canon 617

checkpoints pulse617 := schedule from start_617

theorem pulse_617 : Pulse 617 :=
  pulse_of_run pulse617_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 618 pulses. -/
def start_618 : Level := canon 618

checkpoints pulse618 := schedule from start_618

theorem pulse_618 : Pulse 618 :=
  pulse_of_run pulse618_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 619 pulses. -/
def start_619 : Level := canon 619

checkpoints pulse619 := schedule from start_619

theorem pulse_619 : Pulse 619 :=
  pulse_of_run pulse619_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 620 pulses. -/
def start_620 : Level := canon 620

checkpoints pulse620 := schedule from start_620

theorem pulse_620 : Pulse 620 :=
  pulse_of_run pulse620_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 621 pulses. -/
def start_621 : Level := canon 621

checkpoints pulse621 := schedule from start_621

theorem pulse_621 : Pulse 621 :=
  pulse_of_run pulse621_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 622 pulses. -/
def start_622 : Level := canon 622

checkpoints pulse622 := schedule from start_622

theorem pulse_622 : Pulse 622 :=
  pulse_of_run pulse622_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 623 pulses. -/
def start_623 : Level := canon 623

checkpoints pulse623 := schedule from start_623

theorem pulse_623 : Pulse 623 :=
  pulse_of_run pulse623_run (by circuit_decide) (by circuit_decide)

theorem pulses_600 (j : ℕ) (h1 : 600 ≤ j) (h2 : j < 624) : Pulse j := by
  interval_cases j
  exacts [
    pulse_600, pulse_601, pulse_602, pulse_603, pulse_604, pulse_605, pulse_606, pulse_607,
    pulse_608, pulse_609, pulse_610, pulse_611, pulse_612, pulse_613, pulse_614, pulse_615,
    pulse_616, pulse_617, pulse_618, pulse_619, pulse_620, pulse_621, pulse_622, pulse_623]

assert_standard_axioms pulses_600

end Redstone.Exhaustive.DropperTFF
