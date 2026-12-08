import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `720 ≤ j < 744` (`pulses_720`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 720 pulses. -/
def start_720 : Level := canon 720

checkpoints pulse720 := schedule from start_720

theorem pulse_720 : Pulse 720 :=
  pulse_of_run pulse720_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 721 pulses. -/
def start_721 : Level := canon 721

checkpoints pulse721 := schedule from start_721

theorem pulse_721 : Pulse 721 :=
  pulse_of_run pulse721_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 722 pulses. -/
def start_722 : Level := canon 722

checkpoints pulse722 := schedule from start_722

theorem pulse_722 : Pulse 722 :=
  pulse_of_run pulse722_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 723 pulses. -/
def start_723 : Level := canon 723

checkpoints pulse723 := schedule from start_723

theorem pulse_723 : Pulse 723 :=
  pulse_of_run pulse723_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 724 pulses. -/
def start_724 : Level := canon 724

checkpoints pulse724 := schedule from start_724

theorem pulse_724 : Pulse 724 :=
  pulse_of_run pulse724_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 725 pulses. -/
def start_725 : Level := canon 725

checkpoints pulse725 := schedule from start_725

theorem pulse_725 : Pulse 725 :=
  pulse_of_run pulse725_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 726 pulses. -/
def start_726 : Level := canon 726

checkpoints pulse726 := schedule from start_726

theorem pulse_726 : Pulse 726 :=
  pulse_of_run pulse726_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 727 pulses. -/
def start_727 : Level := canon 727

checkpoints pulse727 := schedule from start_727

theorem pulse_727 : Pulse 727 :=
  pulse_of_run pulse727_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 728 pulses. -/
def start_728 : Level := canon 728

checkpoints pulse728 := schedule from start_728

theorem pulse_728 : Pulse 728 :=
  pulse_of_run pulse728_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 729 pulses. -/
def start_729 : Level := canon 729

checkpoints pulse729 := schedule from start_729

theorem pulse_729 : Pulse 729 :=
  pulse_of_run pulse729_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 730 pulses. -/
def start_730 : Level := canon 730

checkpoints pulse730 := schedule from start_730

theorem pulse_730 : Pulse 730 :=
  pulse_of_run pulse730_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 731 pulses. -/
def start_731 : Level := canon 731

checkpoints pulse731 := schedule from start_731

theorem pulse_731 : Pulse 731 :=
  pulse_of_run pulse731_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 732 pulses. -/
def start_732 : Level := canon 732

checkpoints pulse732 := schedule from start_732

theorem pulse_732 : Pulse 732 :=
  pulse_of_run pulse732_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 733 pulses. -/
def start_733 : Level := canon 733

checkpoints pulse733 := schedule from start_733

theorem pulse_733 : Pulse 733 :=
  pulse_of_run pulse733_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 734 pulses. -/
def start_734 : Level := canon 734

checkpoints pulse734 := schedule from start_734

theorem pulse_734 : Pulse 734 :=
  pulse_of_run pulse734_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 735 pulses. -/
def start_735 : Level := canon 735

checkpoints pulse735 := schedule from start_735

theorem pulse_735 : Pulse 735 :=
  pulse_of_run pulse735_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 736 pulses. -/
def start_736 : Level := canon 736

checkpoints pulse736 := schedule from start_736

theorem pulse_736 : Pulse 736 :=
  pulse_of_run pulse736_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 737 pulses. -/
def start_737 : Level := canon 737

checkpoints pulse737 := schedule from start_737

theorem pulse_737 : Pulse 737 :=
  pulse_of_run pulse737_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 738 pulses. -/
def start_738 : Level := canon 738

checkpoints pulse738 := schedule from start_738

theorem pulse_738 : Pulse 738 :=
  pulse_of_run pulse738_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 739 pulses. -/
def start_739 : Level := canon 739

checkpoints pulse739 := schedule from start_739

theorem pulse_739 : Pulse 739 :=
  pulse_of_run pulse739_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 740 pulses. -/
def start_740 : Level := canon 740

checkpoints pulse740 := schedule from start_740

theorem pulse_740 : Pulse 740 :=
  pulse_of_run pulse740_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 741 pulses. -/
def start_741 : Level := canon 741

checkpoints pulse741 := schedule from start_741

theorem pulse_741 : Pulse 741 :=
  pulse_of_run pulse741_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 742 pulses. -/
def start_742 : Level := canon 742

checkpoints pulse742 := schedule from start_742

theorem pulse_742 : Pulse 742 :=
  pulse_of_run pulse742_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 743 pulses. -/
def start_743 : Level := canon 743

checkpoints pulse743 := schedule from start_743

theorem pulse_743 : Pulse 743 :=
  pulse_of_run pulse743_run (by circuit_decide) (by circuit_decide)

theorem pulses_720 (j : ℕ) (h1 : 720 ≤ j) (h2 : j < 744) : Pulse j := by
  interval_cases j
  exacts [
    pulse_720, pulse_721, pulse_722, pulse_723, pulse_724, pulse_725, pulse_726, pulse_727,
    pulse_728, pulse_729, pulse_730, pulse_731, pulse_732, pulse_733, pulse_734, pulse_735,
    pulse_736, pulse_737, pulse_738, pulse_739, pulse_740, pulse_741, pulse_742, pulse_743]

assert_standard_axioms pulses_720

end Redstone.Exhaustive.DropperTFF
