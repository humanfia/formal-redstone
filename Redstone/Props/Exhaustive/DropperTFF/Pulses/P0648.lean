import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `648 ≤ j < 672` (`pulses_648`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 648 pulses. -/
def start_648 : Level := canon 648

checkpoints pulse648 := schedule from start_648

theorem pulse_648 : Pulse 648 :=
  pulse_of_run pulse648_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 649 pulses. -/
def start_649 : Level := canon 649

checkpoints pulse649 := schedule from start_649

theorem pulse_649 : Pulse 649 :=
  pulse_of_run pulse649_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 650 pulses. -/
def start_650 : Level := canon 650

checkpoints pulse650 := schedule from start_650

theorem pulse_650 : Pulse 650 :=
  pulse_of_run pulse650_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 651 pulses. -/
def start_651 : Level := canon 651

checkpoints pulse651 := schedule from start_651

theorem pulse_651 : Pulse 651 :=
  pulse_of_run pulse651_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 652 pulses. -/
def start_652 : Level := canon 652

checkpoints pulse652 := schedule from start_652

theorem pulse_652 : Pulse 652 :=
  pulse_of_run pulse652_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 653 pulses. -/
def start_653 : Level := canon 653

checkpoints pulse653 := schedule from start_653

theorem pulse_653 : Pulse 653 :=
  pulse_of_run pulse653_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 654 pulses. -/
def start_654 : Level := canon 654

checkpoints pulse654 := schedule from start_654

theorem pulse_654 : Pulse 654 :=
  pulse_of_run pulse654_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 655 pulses. -/
def start_655 : Level := canon 655

checkpoints pulse655 := schedule from start_655

theorem pulse_655 : Pulse 655 :=
  pulse_of_run pulse655_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 656 pulses. -/
def start_656 : Level := canon 656

checkpoints pulse656 := schedule from start_656

theorem pulse_656 : Pulse 656 :=
  pulse_of_run pulse656_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 657 pulses. -/
def start_657 : Level := canon 657

checkpoints pulse657 := schedule from start_657

theorem pulse_657 : Pulse 657 :=
  pulse_of_run pulse657_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 658 pulses. -/
def start_658 : Level := canon 658

checkpoints pulse658 := schedule from start_658

theorem pulse_658 : Pulse 658 :=
  pulse_of_run pulse658_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 659 pulses. -/
def start_659 : Level := canon 659

checkpoints pulse659 := schedule from start_659

theorem pulse_659 : Pulse 659 :=
  pulse_of_run pulse659_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 660 pulses. -/
def start_660 : Level := canon 660

checkpoints pulse660 := schedule from start_660

theorem pulse_660 : Pulse 660 :=
  pulse_of_run pulse660_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 661 pulses. -/
def start_661 : Level := canon 661

checkpoints pulse661 := schedule from start_661

theorem pulse_661 : Pulse 661 :=
  pulse_of_run pulse661_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 662 pulses. -/
def start_662 : Level := canon 662

checkpoints pulse662 := schedule from start_662

theorem pulse_662 : Pulse 662 :=
  pulse_of_run pulse662_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 663 pulses. -/
def start_663 : Level := canon 663

checkpoints pulse663 := schedule from start_663

theorem pulse_663 : Pulse 663 :=
  pulse_of_run pulse663_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 664 pulses. -/
def start_664 : Level := canon 664

checkpoints pulse664 := schedule from start_664

theorem pulse_664 : Pulse 664 :=
  pulse_of_run pulse664_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 665 pulses. -/
def start_665 : Level := canon 665

checkpoints pulse665 := schedule from start_665

theorem pulse_665 : Pulse 665 :=
  pulse_of_run pulse665_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 666 pulses. -/
def start_666 : Level := canon 666

checkpoints pulse666 := schedule from start_666

theorem pulse_666 : Pulse 666 :=
  pulse_of_run pulse666_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 667 pulses. -/
def start_667 : Level := canon 667

checkpoints pulse667 := schedule from start_667

theorem pulse_667 : Pulse 667 :=
  pulse_of_run pulse667_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 668 pulses. -/
def start_668 : Level := canon 668

checkpoints pulse668 := schedule from start_668

theorem pulse_668 : Pulse 668 :=
  pulse_of_run pulse668_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 669 pulses. -/
def start_669 : Level := canon 669

checkpoints pulse669 := schedule from start_669

theorem pulse_669 : Pulse 669 :=
  pulse_of_run pulse669_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 670 pulses. -/
def start_670 : Level := canon 670

checkpoints pulse670 := schedule from start_670

theorem pulse_670 : Pulse 670 :=
  pulse_of_run pulse670_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 671 pulses. -/
def start_671 : Level := canon 671

checkpoints pulse671 := schedule from start_671

theorem pulse_671 : Pulse 671 :=
  pulse_of_run pulse671_run (by circuit_decide) (by circuit_decide)

theorem pulses_648 (j : ℕ) (h1 : 648 ≤ j) (h2 : j < 672) : Pulse j := by
  interval_cases j
  exacts [
    pulse_648, pulse_649, pulse_650, pulse_651, pulse_652, pulse_653, pulse_654, pulse_655,
    pulse_656, pulse_657, pulse_658, pulse_659, pulse_660, pulse_661, pulse_662, pulse_663,
    pulse_664, pulse_665, pulse_666, pulse_667, pulse_668, pulse_669, pulse_670, pulse_671]

assert_standard_axioms pulses_648

end Redstone.Exhaustive.DropperTFF
