import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `840 ≤ j < 864` (`pulses_840`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 840 pulses. -/
def start_840 : Level := canon 840

checkpoints pulse840 := schedule from start_840

theorem pulse_840 : Pulse 840 :=
  pulse_of_run pulse840_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 841 pulses. -/
def start_841 : Level := canon 841

checkpoints pulse841 := schedule from start_841

theorem pulse_841 : Pulse 841 :=
  pulse_of_run pulse841_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 842 pulses. -/
def start_842 : Level := canon 842

checkpoints pulse842 := schedule from start_842

theorem pulse_842 : Pulse 842 :=
  pulse_of_run pulse842_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 843 pulses. -/
def start_843 : Level := canon 843

checkpoints pulse843 := schedule from start_843

theorem pulse_843 : Pulse 843 :=
  pulse_of_run pulse843_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 844 pulses. -/
def start_844 : Level := canon 844

checkpoints pulse844 := schedule from start_844

theorem pulse_844 : Pulse 844 :=
  pulse_of_run pulse844_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 845 pulses. -/
def start_845 : Level := canon 845

checkpoints pulse845 := schedule from start_845

theorem pulse_845 : Pulse 845 :=
  pulse_of_run pulse845_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 846 pulses. -/
def start_846 : Level := canon 846

checkpoints pulse846 := schedule from start_846

theorem pulse_846 : Pulse 846 :=
  pulse_of_run pulse846_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 847 pulses. -/
def start_847 : Level := canon 847

checkpoints pulse847 := schedule from start_847

theorem pulse_847 : Pulse 847 :=
  pulse_of_run pulse847_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 848 pulses. -/
def start_848 : Level := canon 848

checkpoints pulse848 := schedule from start_848

theorem pulse_848 : Pulse 848 :=
  pulse_of_run pulse848_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 849 pulses. -/
def start_849 : Level := canon 849

checkpoints pulse849 := schedule from start_849

theorem pulse_849 : Pulse 849 :=
  pulse_of_run pulse849_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 850 pulses. -/
def start_850 : Level := canon 850

checkpoints pulse850 := schedule from start_850

theorem pulse_850 : Pulse 850 :=
  pulse_of_run pulse850_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 851 pulses. -/
def start_851 : Level := canon 851

checkpoints pulse851 := schedule from start_851

theorem pulse_851 : Pulse 851 :=
  pulse_of_run pulse851_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 852 pulses. -/
def start_852 : Level := canon 852

checkpoints pulse852 := schedule from start_852

theorem pulse_852 : Pulse 852 :=
  pulse_of_run pulse852_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 853 pulses. -/
def start_853 : Level := canon 853

checkpoints pulse853 := schedule from start_853

theorem pulse_853 : Pulse 853 :=
  pulse_of_run pulse853_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 854 pulses. -/
def start_854 : Level := canon 854

checkpoints pulse854 := schedule from start_854

theorem pulse_854 : Pulse 854 :=
  pulse_of_run pulse854_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 855 pulses. -/
def start_855 : Level := canon 855

checkpoints pulse855 := schedule from start_855

theorem pulse_855 : Pulse 855 :=
  pulse_of_run pulse855_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 856 pulses. -/
def start_856 : Level := canon 856

checkpoints pulse856 := schedule from start_856

theorem pulse_856 : Pulse 856 :=
  pulse_of_run pulse856_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 857 pulses. -/
def start_857 : Level := canon 857

checkpoints pulse857 := schedule from start_857

theorem pulse_857 : Pulse 857 :=
  pulse_of_run pulse857_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 858 pulses. -/
def start_858 : Level := canon 858

checkpoints pulse858 := schedule from start_858

theorem pulse_858 : Pulse 858 :=
  pulse_of_run pulse858_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 859 pulses. -/
def start_859 : Level := canon 859

checkpoints pulse859 := schedule from start_859

theorem pulse_859 : Pulse 859 :=
  pulse_of_run pulse859_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 860 pulses. -/
def start_860 : Level := canon 860

checkpoints pulse860 := schedule from start_860

theorem pulse_860 : Pulse 860 :=
  pulse_of_run pulse860_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 861 pulses. -/
def start_861 : Level := canon 861

checkpoints pulse861 := schedule from start_861

theorem pulse_861 : Pulse 861 :=
  pulse_of_run pulse861_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 862 pulses. -/
def start_862 : Level := canon 862

checkpoints pulse862 := schedule from start_862

theorem pulse_862 : Pulse 862 :=
  pulse_of_run pulse862_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 863 pulses. -/
def start_863 : Level := canon 863

checkpoints pulse863 := schedule from start_863

theorem pulse_863 : Pulse 863 :=
  pulse_of_run pulse863_run (by circuit_decide) (by circuit_decide)

theorem pulses_840 (j : ℕ) (h1 : 840 ≤ j) (h2 : j < 864) : Pulse j := by
  interval_cases j
  exacts [
    pulse_840, pulse_841, pulse_842, pulse_843, pulse_844, pulse_845, pulse_846, pulse_847,
    pulse_848, pulse_849, pulse_850, pulse_851, pulse_852, pulse_853, pulse_854, pulse_855,
    pulse_856, pulse_857, pulse_858, pulse_859, pulse_860, pulse_861, pulse_862, pulse_863]

assert_standard_axioms pulses_840

end Redstone.Exhaustive.DropperTFF
