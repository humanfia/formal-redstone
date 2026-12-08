import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `816 ≤ j < 840` (`pulses_816`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 816 pulses. -/
def start_816 : Level := canon 816

checkpoints pulse816 := schedule from start_816

theorem pulse_816 : Pulse 816 :=
  pulse_of_run pulse816_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 817 pulses. -/
def start_817 : Level := canon 817

checkpoints pulse817 := schedule from start_817

theorem pulse_817 : Pulse 817 :=
  pulse_of_run pulse817_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 818 pulses. -/
def start_818 : Level := canon 818

checkpoints pulse818 := schedule from start_818

theorem pulse_818 : Pulse 818 :=
  pulse_of_run pulse818_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 819 pulses. -/
def start_819 : Level := canon 819

checkpoints pulse819 := schedule from start_819

theorem pulse_819 : Pulse 819 :=
  pulse_of_run pulse819_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 820 pulses. -/
def start_820 : Level := canon 820

checkpoints pulse820 := schedule from start_820

theorem pulse_820 : Pulse 820 :=
  pulse_of_run pulse820_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 821 pulses. -/
def start_821 : Level := canon 821

checkpoints pulse821 := schedule from start_821

theorem pulse_821 : Pulse 821 :=
  pulse_of_run pulse821_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 822 pulses. -/
def start_822 : Level := canon 822

checkpoints pulse822 := schedule from start_822

theorem pulse_822 : Pulse 822 :=
  pulse_of_run pulse822_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 823 pulses. -/
def start_823 : Level := canon 823

checkpoints pulse823 := schedule from start_823

theorem pulse_823 : Pulse 823 :=
  pulse_of_run pulse823_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 824 pulses. -/
def start_824 : Level := canon 824

checkpoints pulse824 := schedule from start_824

theorem pulse_824 : Pulse 824 :=
  pulse_of_run pulse824_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 825 pulses. -/
def start_825 : Level := canon 825

checkpoints pulse825 := schedule from start_825

theorem pulse_825 : Pulse 825 :=
  pulse_of_run pulse825_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 826 pulses. -/
def start_826 : Level := canon 826

checkpoints pulse826 := schedule from start_826

theorem pulse_826 : Pulse 826 :=
  pulse_of_run pulse826_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 827 pulses. -/
def start_827 : Level := canon 827

checkpoints pulse827 := schedule from start_827

theorem pulse_827 : Pulse 827 :=
  pulse_of_run pulse827_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 828 pulses. -/
def start_828 : Level := canon 828

checkpoints pulse828 := schedule from start_828

theorem pulse_828 : Pulse 828 :=
  pulse_of_run pulse828_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 829 pulses. -/
def start_829 : Level := canon 829

checkpoints pulse829 := schedule from start_829

theorem pulse_829 : Pulse 829 :=
  pulse_of_run pulse829_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 830 pulses. -/
def start_830 : Level := canon 830

checkpoints pulse830 := schedule from start_830

theorem pulse_830 : Pulse 830 :=
  pulse_of_run pulse830_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 831 pulses. -/
def start_831 : Level := canon 831

checkpoints pulse831 := schedule from start_831

theorem pulse_831 : Pulse 831 :=
  pulse_of_run pulse831_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 832 pulses. -/
def start_832 : Level := canon 832

checkpoints pulse832 := schedule from start_832

theorem pulse_832 : Pulse 832 :=
  pulse_of_run pulse832_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 833 pulses. -/
def start_833 : Level := canon 833

checkpoints pulse833 := schedule from start_833

theorem pulse_833 : Pulse 833 :=
  pulse_of_run pulse833_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 834 pulses. -/
def start_834 : Level := canon 834

checkpoints pulse834 := schedule from start_834

theorem pulse_834 : Pulse 834 :=
  pulse_of_run pulse834_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 835 pulses. -/
def start_835 : Level := canon 835

checkpoints pulse835 := schedule from start_835

theorem pulse_835 : Pulse 835 :=
  pulse_of_run pulse835_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 836 pulses. -/
def start_836 : Level := canon 836

checkpoints pulse836 := schedule from start_836

theorem pulse_836 : Pulse 836 :=
  pulse_of_run pulse836_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 837 pulses. -/
def start_837 : Level := canon 837

checkpoints pulse837 := schedule from start_837

theorem pulse_837 : Pulse 837 :=
  pulse_of_run pulse837_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 838 pulses. -/
def start_838 : Level := canon 838

checkpoints pulse838 := schedule from start_838

theorem pulse_838 : Pulse 838 :=
  pulse_of_run pulse838_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 839 pulses. -/
def start_839 : Level := canon 839

checkpoints pulse839 := schedule from start_839

theorem pulse_839 : Pulse 839 :=
  pulse_of_run pulse839_run (by circuit_decide) (by circuit_decide)

theorem pulses_816 (j : ℕ) (h1 : 816 ≤ j) (h2 : j < 840) : Pulse j := by
  interval_cases j
  exacts [
    pulse_816, pulse_817, pulse_818, pulse_819, pulse_820, pulse_821, pulse_822, pulse_823,
    pulse_824, pulse_825, pulse_826, pulse_827, pulse_828, pulse_829, pulse_830, pulse_831,
    pulse_832, pulse_833, pulse_834, pulse_835, pulse_836, pulse_837, pulse_838, pulse_839]

assert_standard_axioms pulses_816

end Redstone.Exhaustive.DropperTFF
