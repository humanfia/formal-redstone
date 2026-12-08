import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `768 ≤ j < 792` (`pulses_768`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 768 pulses. -/
def start_768 : Level := canon 768

checkpoints pulse768 := schedule from start_768

theorem pulse_768 : Pulse 768 :=
  pulse_of_run pulse768_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 769 pulses. -/
def start_769 : Level := canon 769

checkpoints pulse769 := schedule from start_769

theorem pulse_769 : Pulse 769 :=
  pulse_of_run pulse769_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 770 pulses. -/
def start_770 : Level := canon 770

checkpoints pulse770 := schedule from start_770

theorem pulse_770 : Pulse 770 :=
  pulse_of_run pulse770_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 771 pulses. -/
def start_771 : Level := canon 771

checkpoints pulse771 := schedule from start_771

theorem pulse_771 : Pulse 771 :=
  pulse_of_run pulse771_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 772 pulses. -/
def start_772 : Level := canon 772

checkpoints pulse772 := schedule from start_772

theorem pulse_772 : Pulse 772 :=
  pulse_of_run pulse772_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 773 pulses. -/
def start_773 : Level := canon 773

checkpoints pulse773 := schedule from start_773

theorem pulse_773 : Pulse 773 :=
  pulse_of_run pulse773_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 774 pulses. -/
def start_774 : Level := canon 774

checkpoints pulse774 := schedule from start_774

theorem pulse_774 : Pulse 774 :=
  pulse_of_run pulse774_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 775 pulses. -/
def start_775 : Level := canon 775

checkpoints pulse775 := schedule from start_775

theorem pulse_775 : Pulse 775 :=
  pulse_of_run pulse775_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 776 pulses. -/
def start_776 : Level := canon 776

checkpoints pulse776 := schedule from start_776

theorem pulse_776 : Pulse 776 :=
  pulse_of_run pulse776_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 777 pulses. -/
def start_777 : Level := canon 777

checkpoints pulse777 := schedule from start_777

theorem pulse_777 : Pulse 777 :=
  pulse_of_run pulse777_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 778 pulses. -/
def start_778 : Level := canon 778

checkpoints pulse778 := schedule from start_778

theorem pulse_778 : Pulse 778 :=
  pulse_of_run pulse778_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 779 pulses. -/
def start_779 : Level := canon 779

checkpoints pulse779 := schedule from start_779

theorem pulse_779 : Pulse 779 :=
  pulse_of_run pulse779_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 780 pulses. -/
def start_780 : Level := canon 780

checkpoints pulse780 := schedule from start_780

theorem pulse_780 : Pulse 780 :=
  pulse_of_run pulse780_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 781 pulses. -/
def start_781 : Level := canon 781

checkpoints pulse781 := schedule from start_781

theorem pulse_781 : Pulse 781 :=
  pulse_of_run pulse781_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 782 pulses. -/
def start_782 : Level := canon 782

checkpoints pulse782 := schedule from start_782

theorem pulse_782 : Pulse 782 :=
  pulse_of_run pulse782_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 783 pulses. -/
def start_783 : Level := canon 783

checkpoints pulse783 := schedule from start_783

theorem pulse_783 : Pulse 783 :=
  pulse_of_run pulse783_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 784 pulses. -/
def start_784 : Level := canon 784

checkpoints pulse784 := schedule from start_784

theorem pulse_784 : Pulse 784 :=
  pulse_of_run pulse784_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 785 pulses. -/
def start_785 : Level := canon 785

checkpoints pulse785 := schedule from start_785

theorem pulse_785 : Pulse 785 :=
  pulse_of_run pulse785_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 786 pulses. -/
def start_786 : Level := canon 786

checkpoints pulse786 := schedule from start_786

theorem pulse_786 : Pulse 786 :=
  pulse_of_run pulse786_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 787 pulses. -/
def start_787 : Level := canon 787

checkpoints pulse787 := schedule from start_787

theorem pulse_787 : Pulse 787 :=
  pulse_of_run pulse787_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 788 pulses. -/
def start_788 : Level := canon 788

checkpoints pulse788 := schedule from start_788

theorem pulse_788 : Pulse 788 :=
  pulse_of_run pulse788_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 789 pulses. -/
def start_789 : Level := canon 789

checkpoints pulse789 := schedule from start_789

theorem pulse_789 : Pulse 789 :=
  pulse_of_run pulse789_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 790 pulses. -/
def start_790 : Level := canon 790

checkpoints pulse790 := schedule from start_790

theorem pulse_790 : Pulse 790 :=
  pulse_of_run pulse790_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 791 pulses. -/
def start_791 : Level := canon 791

checkpoints pulse791 := schedule from start_791

theorem pulse_791 : Pulse 791 :=
  pulse_of_run pulse791_run (by circuit_decide) (by circuit_decide)

theorem pulses_768 (j : ℕ) (h1 : 768 ≤ j) (h2 : j < 792) : Pulse j := by
  interval_cases j
  exacts [
    pulse_768, pulse_769, pulse_770, pulse_771, pulse_772, pulse_773, pulse_774, pulse_775,
    pulse_776, pulse_777, pulse_778, pulse_779, pulse_780, pulse_781, pulse_782, pulse_783,
    pulse_784, pulse_785, pulse_786, pulse_787, pulse_788, pulse_789, pulse_790, pulse_791]

assert_standard_axioms pulses_768

end Redstone.Exhaustive.DropperTFF
