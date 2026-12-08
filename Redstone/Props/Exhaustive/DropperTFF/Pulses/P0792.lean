import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `792 ≤ j < 816` (`pulses_792`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 792 pulses. -/
def start_792 : Level := canon 792

checkpoints pulse792 := schedule from start_792

theorem pulse_792 : Pulse 792 :=
  pulse_of_run pulse792_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 793 pulses. -/
def start_793 : Level := canon 793

checkpoints pulse793 := schedule from start_793

theorem pulse_793 : Pulse 793 :=
  pulse_of_run pulse793_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 794 pulses. -/
def start_794 : Level := canon 794

checkpoints pulse794 := schedule from start_794

theorem pulse_794 : Pulse 794 :=
  pulse_of_run pulse794_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 795 pulses. -/
def start_795 : Level := canon 795

checkpoints pulse795 := schedule from start_795

theorem pulse_795 : Pulse 795 :=
  pulse_of_run pulse795_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 796 pulses. -/
def start_796 : Level := canon 796

checkpoints pulse796 := schedule from start_796

theorem pulse_796 : Pulse 796 :=
  pulse_of_run pulse796_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 797 pulses. -/
def start_797 : Level := canon 797

checkpoints pulse797 := schedule from start_797

theorem pulse_797 : Pulse 797 :=
  pulse_of_run pulse797_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 798 pulses. -/
def start_798 : Level := canon 798

checkpoints pulse798 := schedule from start_798

theorem pulse_798 : Pulse 798 :=
  pulse_of_run pulse798_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 799 pulses. -/
def start_799 : Level := canon 799

checkpoints pulse799 := schedule from start_799

theorem pulse_799 : Pulse 799 :=
  pulse_of_run pulse799_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 800 pulses. -/
def start_800 : Level := canon 800

checkpoints pulse800 := schedule from start_800

theorem pulse_800 : Pulse 800 :=
  pulse_of_run pulse800_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 801 pulses. -/
def start_801 : Level := canon 801

checkpoints pulse801 := schedule from start_801

theorem pulse_801 : Pulse 801 :=
  pulse_of_run pulse801_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 802 pulses. -/
def start_802 : Level := canon 802

checkpoints pulse802 := schedule from start_802

theorem pulse_802 : Pulse 802 :=
  pulse_of_run pulse802_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 803 pulses. -/
def start_803 : Level := canon 803

checkpoints pulse803 := schedule from start_803

theorem pulse_803 : Pulse 803 :=
  pulse_of_run pulse803_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 804 pulses. -/
def start_804 : Level := canon 804

checkpoints pulse804 := schedule from start_804

theorem pulse_804 : Pulse 804 :=
  pulse_of_run pulse804_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 805 pulses. -/
def start_805 : Level := canon 805

checkpoints pulse805 := schedule from start_805

theorem pulse_805 : Pulse 805 :=
  pulse_of_run pulse805_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 806 pulses. -/
def start_806 : Level := canon 806

checkpoints pulse806 := schedule from start_806

theorem pulse_806 : Pulse 806 :=
  pulse_of_run pulse806_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 807 pulses. -/
def start_807 : Level := canon 807

checkpoints pulse807 := schedule from start_807

theorem pulse_807 : Pulse 807 :=
  pulse_of_run pulse807_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 808 pulses. -/
def start_808 : Level := canon 808

checkpoints pulse808 := schedule from start_808

theorem pulse_808 : Pulse 808 :=
  pulse_of_run pulse808_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 809 pulses. -/
def start_809 : Level := canon 809

checkpoints pulse809 := schedule from start_809

theorem pulse_809 : Pulse 809 :=
  pulse_of_run pulse809_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 810 pulses. -/
def start_810 : Level := canon 810

checkpoints pulse810 := schedule from start_810

theorem pulse_810 : Pulse 810 :=
  pulse_of_run pulse810_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 811 pulses. -/
def start_811 : Level := canon 811

checkpoints pulse811 := schedule from start_811

theorem pulse_811 : Pulse 811 :=
  pulse_of_run pulse811_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 812 pulses. -/
def start_812 : Level := canon 812

checkpoints pulse812 := schedule from start_812

theorem pulse_812 : Pulse 812 :=
  pulse_of_run pulse812_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 813 pulses. -/
def start_813 : Level := canon 813

checkpoints pulse813 := schedule from start_813

theorem pulse_813 : Pulse 813 :=
  pulse_of_run pulse813_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 814 pulses. -/
def start_814 : Level := canon 814

checkpoints pulse814 := schedule from start_814

theorem pulse_814 : Pulse 814 :=
  pulse_of_run pulse814_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 815 pulses. -/
def start_815 : Level := canon 815

checkpoints pulse815 := schedule from start_815

theorem pulse_815 : Pulse 815 :=
  pulse_of_run pulse815_run (by circuit_decide) (by circuit_decide)

theorem pulses_792 (j : ℕ) (h1 : 792 ≤ j) (h2 : j < 816) : Pulse j := by
  interval_cases j
  exacts [
    pulse_792, pulse_793, pulse_794, pulse_795, pulse_796, pulse_797, pulse_798, pulse_799,
    pulse_800, pulse_801, pulse_802, pulse_803, pulse_804, pulse_805, pulse_806, pulse_807,
    pulse_808, pulse_809, pulse_810, pulse_811, pulse_812, pulse_813, pulse_814, pulse_815]

assert_standard_axioms pulses_792

end Redstone.Exhaustive.DropperTFF
