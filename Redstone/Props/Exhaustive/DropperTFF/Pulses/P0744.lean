import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `744 ≤ j < 768` (`pulses_744`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 744 pulses. -/
def start_744 : Level := canon 744

checkpoints pulse744 := schedule from start_744

theorem pulse_744 : Pulse 744 :=
  pulse_of_run pulse744_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 745 pulses. -/
def start_745 : Level := canon 745

checkpoints pulse745 := schedule from start_745

theorem pulse_745 : Pulse 745 :=
  pulse_of_run pulse745_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 746 pulses. -/
def start_746 : Level := canon 746

checkpoints pulse746 := schedule from start_746

theorem pulse_746 : Pulse 746 :=
  pulse_of_run pulse746_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 747 pulses. -/
def start_747 : Level := canon 747

checkpoints pulse747 := schedule from start_747

theorem pulse_747 : Pulse 747 :=
  pulse_of_run pulse747_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 748 pulses. -/
def start_748 : Level := canon 748

checkpoints pulse748 := schedule from start_748

theorem pulse_748 : Pulse 748 :=
  pulse_of_run pulse748_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 749 pulses. -/
def start_749 : Level := canon 749

checkpoints pulse749 := schedule from start_749

theorem pulse_749 : Pulse 749 :=
  pulse_of_run pulse749_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 750 pulses. -/
def start_750 : Level := canon 750

checkpoints pulse750 := schedule from start_750

theorem pulse_750 : Pulse 750 :=
  pulse_of_run pulse750_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 751 pulses. -/
def start_751 : Level := canon 751

checkpoints pulse751 := schedule from start_751

theorem pulse_751 : Pulse 751 :=
  pulse_of_run pulse751_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 752 pulses. -/
def start_752 : Level := canon 752

checkpoints pulse752 := schedule from start_752

theorem pulse_752 : Pulse 752 :=
  pulse_of_run pulse752_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 753 pulses. -/
def start_753 : Level := canon 753

checkpoints pulse753 := schedule from start_753

theorem pulse_753 : Pulse 753 :=
  pulse_of_run pulse753_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 754 pulses. -/
def start_754 : Level := canon 754

checkpoints pulse754 := schedule from start_754

theorem pulse_754 : Pulse 754 :=
  pulse_of_run pulse754_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 755 pulses. -/
def start_755 : Level := canon 755

checkpoints pulse755 := schedule from start_755

theorem pulse_755 : Pulse 755 :=
  pulse_of_run pulse755_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 756 pulses. -/
def start_756 : Level := canon 756

checkpoints pulse756 := schedule from start_756

theorem pulse_756 : Pulse 756 :=
  pulse_of_run pulse756_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 757 pulses. -/
def start_757 : Level := canon 757

checkpoints pulse757 := schedule from start_757

theorem pulse_757 : Pulse 757 :=
  pulse_of_run pulse757_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 758 pulses. -/
def start_758 : Level := canon 758

checkpoints pulse758 := schedule from start_758

theorem pulse_758 : Pulse 758 :=
  pulse_of_run pulse758_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 759 pulses. -/
def start_759 : Level := canon 759

checkpoints pulse759 := schedule from start_759

theorem pulse_759 : Pulse 759 :=
  pulse_of_run pulse759_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 760 pulses. -/
def start_760 : Level := canon 760

checkpoints pulse760 := schedule from start_760

theorem pulse_760 : Pulse 760 :=
  pulse_of_run pulse760_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 761 pulses. -/
def start_761 : Level := canon 761

checkpoints pulse761 := schedule from start_761

theorem pulse_761 : Pulse 761 :=
  pulse_of_run pulse761_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 762 pulses. -/
def start_762 : Level := canon 762

checkpoints pulse762 := schedule from start_762

theorem pulse_762 : Pulse 762 :=
  pulse_of_run pulse762_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 763 pulses. -/
def start_763 : Level := canon 763

checkpoints pulse763 := schedule from start_763

theorem pulse_763 : Pulse 763 :=
  pulse_of_run pulse763_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 764 pulses. -/
def start_764 : Level := canon 764

checkpoints pulse764 := schedule from start_764

theorem pulse_764 : Pulse 764 :=
  pulse_of_run pulse764_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 765 pulses. -/
def start_765 : Level := canon 765

checkpoints pulse765 := schedule from start_765

theorem pulse_765 : Pulse 765 :=
  pulse_of_run pulse765_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 766 pulses. -/
def start_766 : Level := canon 766

checkpoints pulse766 := schedule from start_766

theorem pulse_766 : Pulse 766 :=
  pulse_of_run pulse766_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 767 pulses. -/
def start_767 : Level := canon 767

checkpoints pulse767 := schedule from start_767

theorem pulse_767 : Pulse 767 :=
  pulse_of_run pulse767_run (by circuit_decide) (by circuit_decide)

theorem pulses_744 (j : ℕ) (h1 : 744 ≤ j) (h2 : j < 768) : Pulse j := by
  interval_cases j
  exacts [
    pulse_744, pulse_745, pulse_746, pulse_747, pulse_748, pulse_749, pulse_750, pulse_751,
    pulse_752, pulse_753, pulse_754, pulse_755, pulse_756, pulse_757, pulse_758, pulse_759,
    pulse_760, pulse_761, pulse_762, pulse_763, pulse_764, pulse_765, pulse_766, pulse_767]

assert_standard_axioms pulses_744

end Redstone.Exhaustive.DropperTFF
