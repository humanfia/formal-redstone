import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `672 ≤ j < 696` (`pulses_672`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 672 pulses. -/
def start_672 : Level := canon 672

checkpoints pulse672 := schedule from start_672

theorem pulse_672 : Pulse 672 :=
  pulse_of_run pulse672_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 673 pulses. -/
def start_673 : Level := canon 673

checkpoints pulse673 := schedule from start_673

theorem pulse_673 : Pulse 673 :=
  pulse_of_run pulse673_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 674 pulses. -/
def start_674 : Level := canon 674

checkpoints pulse674 := schedule from start_674

theorem pulse_674 : Pulse 674 :=
  pulse_of_run pulse674_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 675 pulses. -/
def start_675 : Level := canon 675

checkpoints pulse675 := schedule from start_675

theorem pulse_675 : Pulse 675 :=
  pulse_of_run pulse675_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 676 pulses. -/
def start_676 : Level := canon 676

checkpoints pulse676 := schedule from start_676

theorem pulse_676 : Pulse 676 :=
  pulse_of_run pulse676_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 677 pulses. -/
def start_677 : Level := canon 677

checkpoints pulse677 := schedule from start_677

theorem pulse_677 : Pulse 677 :=
  pulse_of_run pulse677_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 678 pulses. -/
def start_678 : Level := canon 678

checkpoints pulse678 := schedule from start_678

theorem pulse_678 : Pulse 678 :=
  pulse_of_run pulse678_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 679 pulses. -/
def start_679 : Level := canon 679

checkpoints pulse679 := schedule from start_679

theorem pulse_679 : Pulse 679 :=
  pulse_of_run pulse679_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 680 pulses. -/
def start_680 : Level := canon 680

checkpoints pulse680 := schedule from start_680

theorem pulse_680 : Pulse 680 :=
  pulse_of_run pulse680_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 681 pulses. -/
def start_681 : Level := canon 681

checkpoints pulse681 := schedule from start_681

theorem pulse_681 : Pulse 681 :=
  pulse_of_run pulse681_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 682 pulses. -/
def start_682 : Level := canon 682

checkpoints pulse682 := schedule from start_682

theorem pulse_682 : Pulse 682 :=
  pulse_of_run pulse682_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 683 pulses. -/
def start_683 : Level := canon 683

checkpoints pulse683 := schedule from start_683

theorem pulse_683 : Pulse 683 :=
  pulse_of_run pulse683_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 684 pulses. -/
def start_684 : Level := canon 684

checkpoints pulse684 := schedule from start_684

theorem pulse_684 : Pulse 684 :=
  pulse_of_run pulse684_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 685 pulses. -/
def start_685 : Level := canon 685

checkpoints pulse685 := schedule from start_685

theorem pulse_685 : Pulse 685 :=
  pulse_of_run pulse685_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 686 pulses. -/
def start_686 : Level := canon 686

checkpoints pulse686 := schedule from start_686

theorem pulse_686 : Pulse 686 :=
  pulse_of_run pulse686_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 687 pulses. -/
def start_687 : Level := canon 687

checkpoints pulse687 := schedule from start_687

theorem pulse_687 : Pulse 687 :=
  pulse_of_run pulse687_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 688 pulses. -/
def start_688 : Level := canon 688

checkpoints pulse688 := schedule from start_688

theorem pulse_688 : Pulse 688 :=
  pulse_of_run pulse688_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 689 pulses. -/
def start_689 : Level := canon 689

checkpoints pulse689 := schedule from start_689

theorem pulse_689 : Pulse 689 :=
  pulse_of_run pulse689_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 690 pulses. -/
def start_690 : Level := canon 690

checkpoints pulse690 := schedule from start_690

theorem pulse_690 : Pulse 690 :=
  pulse_of_run pulse690_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 691 pulses. -/
def start_691 : Level := canon 691

checkpoints pulse691 := schedule from start_691

theorem pulse_691 : Pulse 691 :=
  pulse_of_run pulse691_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 692 pulses. -/
def start_692 : Level := canon 692

checkpoints pulse692 := schedule from start_692

theorem pulse_692 : Pulse 692 :=
  pulse_of_run pulse692_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 693 pulses. -/
def start_693 : Level := canon 693

checkpoints pulse693 := schedule from start_693

theorem pulse_693 : Pulse 693 :=
  pulse_of_run pulse693_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 694 pulses. -/
def start_694 : Level := canon 694

checkpoints pulse694 := schedule from start_694

theorem pulse_694 : Pulse 694 :=
  pulse_of_run pulse694_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 695 pulses. -/
def start_695 : Level := canon 695

checkpoints pulse695 := schedule from start_695

theorem pulse_695 : Pulse 695 :=
  pulse_of_run pulse695_run (by circuit_decide) (by circuit_decide)

theorem pulses_672 (j : ℕ) (h1 : 672 ≤ j) (h2 : j < 696) : Pulse j := by
  interval_cases j
  exacts [
    pulse_672, pulse_673, pulse_674, pulse_675, pulse_676, pulse_677, pulse_678, pulse_679,
    pulse_680, pulse_681, pulse_682, pulse_683, pulse_684, pulse_685, pulse_686, pulse_687,
    pulse_688, pulse_689, pulse_690, pulse_691, pulse_692, pulse_693, pulse_694, pulse_695]

assert_standard_axioms pulses_672

end Redstone.Exhaustive.DropperTFF
