import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `696 ≤ j < 720` (`pulses_696`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 696 pulses. -/
def start_696 : Level := canon 696

checkpoints pulse696 := schedule from start_696

theorem pulse_696 : Pulse 696 :=
  pulse_of_run pulse696_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 697 pulses. -/
def start_697 : Level := canon 697

checkpoints pulse697 := schedule from start_697

theorem pulse_697 : Pulse 697 :=
  pulse_of_run pulse697_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 698 pulses. -/
def start_698 : Level := canon 698

checkpoints pulse698 := schedule from start_698

theorem pulse_698 : Pulse 698 :=
  pulse_of_run pulse698_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 699 pulses. -/
def start_699 : Level := canon 699

checkpoints pulse699 := schedule from start_699

theorem pulse_699 : Pulse 699 :=
  pulse_of_run pulse699_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 700 pulses. -/
def start_700 : Level := canon 700

checkpoints pulse700 := schedule from start_700

theorem pulse_700 : Pulse 700 :=
  pulse_of_run pulse700_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 701 pulses. -/
def start_701 : Level := canon 701

checkpoints pulse701 := schedule from start_701

theorem pulse_701 : Pulse 701 :=
  pulse_of_run pulse701_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 702 pulses. -/
def start_702 : Level := canon 702

checkpoints pulse702 := schedule from start_702

theorem pulse_702 : Pulse 702 :=
  pulse_of_run pulse702_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 703 pulses. -/
def start_703 : Level := canon 703

checkpoints pulse703 := schedule from start_703

theorem pulse_703 : Pulse 703 :=
  pulse_of_run pulse703_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 704 pulses. -/
def start_704 : Level := canon 704

checkpoints pulse704 := schedule from start_704

theorem pulse_704 : Pulse 704 :=
  pulse_of_run pulse704_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 705 pulses. -/
def start_705 : Level := canon 705

checkpoints pulse705 := schedule from start_705

theorem pulse_705 : Pulse 705 :=
  pulse_of_run pulse705_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 706 pulses. -/
def start_706 : Level := canon 706

checkpoints pulse706 := schedule from start_706

theorem pulse_706 : Pulse 706 :=
  pulse_of_run pulse706_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 707 pulses. -/
def start_707 : Level := canon 707

checkpoints pulse707 := schedule from start_707

theorem pulse_707 : Pulse 707 :=
  pulse_of_run pulse707_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 708 pulses. -/
def start_708 : Level := canon 708

checkpoints pulse708 := schedule from start_708

theorem pulse_708 : Pulse 708 :=
  pulse_of_run pulse708_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 709 pulses. -/
def start_709 : Level := canon 709

checkpoints pulse709 := schedule from start_709

theorem pulse_709 : Pulse 709 :=
  pulse_of_run pulse709_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 710 pulses. -/
def start_710 : Level := canon 710

checkpoints pulse710 := schedule from start_710

theorem pulse_710 : Pulse 710 :=
  pulse_of_run pulse710_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 711 pulses. -/
def start_711 : Level := canon 711

checkpoints pulse711 := schedule from start_711

theorem pulse_711 : Pulse 711 :=
  pulse_of_run pulse711_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 712 pulses. -/
def start_712 : Level := canon 712

checkpoints pulse712 := schedule from start_712

theorem pulse_712 : Pulse 712 :=
  pulse_of_run pulse712_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 713 pulses. -/
def start_713 : Level := canon 713

checkpoints pulse713 := schedule from start_713

theorem pulse_713 : Pulse 713 :=
  pulse_of_run pulse713_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 714 pulses. -/
def start_714 : Level := canon 714

checkpoints pulse714 := schedule from start_714

theorem pulse_714 : Pulse 714 :=
  pulse_of_run pulse714_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 715 pulses. -/
def start_715 : Level := canon 715

checkpoints pulse715 := schedule from start_715

theorem pulse_715 : Pulse 715 :=
  pulse_of_run pulse715_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 716 pulses. -/
def start_716 : Level := canon 716

checkpoints pulse716 := schedule from start_716

theorem pulse_716 : Pulse 716 :=
  pulse_of_run pulse716_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 717 pulses. -/
def start_717 : Level := canon 717

checkpoints pulse717 := schedule from start_717

theorem pulse_717 : Pulse 717 :=
  pulse_of_run pulse717_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 718 pulses. -/
def start_718 : Level := canon 718

checkpoints pulse718 := schedule from start_718

theorem pulse_718 : Pulse 718 :=
  pulse_of_run pulse718_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 719 pulses. -/
def start_719 : Level := canon 719

checkpoints pulse719 := schedule from start_719

theorem pulse_719 : Pulse 719 :=
  pulse_of_run pulse719_run (by circuit_decide) (by circuit_decide)

theorem pulses_696 (j : ℕ) (h1 : 696 ≤ j) (h2 : j < 720) : Pulse j := by
  interval_cases j
  exacts [
    pulse_696, pulse_697, pulse_698, pulse_699, pulse_700, pulse_701, pulse_702, pulse_703,
    pulse_704, pulse_705, pulse_706, pulse_707, pulse_708, pulse_709, pulse_710, pulse_711,
    pulse_712, pulse_713, pulse_714, pulse_715, pulse_716, pulse_717, pulse_718, pulse_719]

assert_standard_axioms pulses_696

end Redstone.Exhaustive.DropperTFF
