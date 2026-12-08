import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `48 ≤ j < 72` (`pulses_48`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 48 pulses. -/
def start_48 : Level := canon 48

checkpoints pulse48 := schedule from start_48

theorem pulse_48 : Pulse 48 :=
  pulse_of_run pulse48_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 49 pulses. -/
def start_49 : Level := canon 49

checkpoints pulse49 := schedule from start_49

theorem pulse_49 : Pulse 49 :=
  pulse_of_run pulse49_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 50 pulses. -/
def start_50 : Level := canon 50

checkpoints pulse50 := schedule from start_50

theorem pulse_50 : Pulse 50 :=
  pulse_of_run pulse50_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 51 pulses. -/
def start_51 : Level := canon 51

checkpoints pulse51 := schedule from start_51

theorem pulse_51 : Pulse 51 :=
  pulse_of_run pulse51_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 52 pulses. -/
def start_52 : Level := canon 52

checkpoints pulse52 := schedule from start_52

theorem pulse_52 : Pulse 52 :=
  pulse_of_run pulse52_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 53 pulses. -/
def start_53 : Level := canon 53

checkpoints pulse53 := schedule from start_53

theorem pulse_53 : Pulse 53 :=
  pulse_of_run pulse53_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 54 pulses. -/
def start_54 : Level := canon 54

checkpoints pulse54 := schedule from start_54

theorem pulse_54 : Pulse 54 :=
  pulse_of_run pulse54_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 55 pulses. -/
def start_55 : Level := canon 55

checkpoints pulse55 := schedule from start_55

theorem pulse_55 : Pulse 55 :=
  pulse_of_run pulse55_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 56 pulses. -/
def start_56 : Level := canon 56

checkpoints pulse56 := schedule from start_56

theorem pulse_56 : Pulse 56 :=
  pulse_of_run pulse56_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 57 pulses. -/
def start_57 : Level := canon 57

checkpoints pulse57 := schedule from start_57

theorem pulse_57 : Pulse 57 :=
  pulse_of_run pulse57_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 58 pulses. -/
def start_58 : Level := canon 58

checkpoints pulse58 := schedule from start_58

theorem pulse_58 : Pulse 58 :=
  pulse_of_run pulse58_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 59 pulses. -/
def start_59 : Level := canon 59

checkpoints pulse59 := schedule from start_59

theorem pulse_59 : Pulse 59 :=
  pulse_of_run pulse59_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 60 pulses. -/
def start_60 : Level := canon 60

checkpoints pulse60 := schedule from start_60

theorem pulse_60 : Pulse 60 :=
  pulse_of_run pulse60_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 61 pulses. -/
def start_61 : Level := canon 61

checkpoints pulse61 := schedule from start_61

theorem pulse_61 : Pulse 61 :=
  pulse_of_run pulse61_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 62 pulses. -/
def start_62 : Level := canon 62

checkpoints pulse62 := schedule from start_62

theorem pulse_62 : Pulse 62 :=
  pulse_of_run pulse62_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 63 pulses. -/
def start_63 : Level := canon 63

checkpoints pulse63 := schedule from start_63

theorem pulse_63 : Pulse 63 :=
  pulse_of_run pulse63_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 64 pulses. -/
def start_64 : Level := canon 64

checkpoints pulse64 := schedule from start_64

theorem pulse_64 : Pulse 64 :=
  pulse_of_run pulse64_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 65 pulses. -/
def start_65 : Level := canon 65

checkpoints pulse65 := schedule from start_65

theorem pulse_65 : Pulse 65 :=
  pulse_of_run pulse65_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 66 pulses. -/
def start_66 : Level := canon 66

checkpoints pulse66 := schedule from start_66

theorem pulse_66 : Pulse 66 :=
  pulse_of_run pulse66_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 67 pulses. -/
def start_67 : Level := canon 67

checkpoints pulse67 := schedule from start_67

theorem pulse_67 : Pulse 67 :=
  pulse_of_run pulse67_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 68 pulses. -/
def start_68 : Level := canon 68

checkpoints pulse68 := schedule from start_68

theorem pulse_68 : Pulse 68 :=
  pulse_of_run pulse68_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 69 pulses. -/
def start_69 : Level := canon 69

checkpoints pulse69 := schedule from start_69

theorem pulse_69 : Pulse 69 :=
  pulse_of_run pulse69_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 70 pulses. -/
def start_70 : Level := canon 70

checkpoints pulse70 := schedule from start_70

theorem pulse_70 : Pulse 70 :=
  pulse_of_run pulse70_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 71 pulses. -/
def start_71 : Level := canon 71

checkpoints pulse71 := schedule from start_71

theorem pulse_71 : Pulse 71 :=
  pulse_of_run pulse71_run (by circuit_decide) (by circuit_decide)

theorem pulses_48 (j : ℕ) (h1 : 48 ≤ j) (h2 : j < 72) : Pulse j := by
  interval_cases j
  exacts [
    pulse_48, pulse_49, pulse_50, pulse_51, pulse_52, pulse_53, pulse_54, pulse_55, pulse_56,
    pulse_57, pulse_58, pulse_59, pulse_60, pulse_61, pulse_62, pulse_63, pulse_64, pulse_65,
    pulse_66, pulse_67, pulse_68, pulse_69, pulse_70, pulse_71]

assert_standard_axioms pulses_48

end Redstone.Exhaustive.DropperTFF
