import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `984 ≤ j < 1008` (`pulses_984`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 984 pulses. -/
def start_984 : Level := canon 984

checkpoints pulse984 := schedule from start_984

theorem pulse_984 : Pulse 984 :=
  pulse_of_run pulse984_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 985 pulses. -/
def start_985 : Level := canon 985

checkpoints pulse985 := schedule from start_985

theorem pulse_985 : Pulse 985 :=
  pulse_of_run pulse985_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 986 pulses. -/
def start_986 : Level := canon 986

checkpoints pulse986 := schedule from start_986

theorem pulse_986 : Pulse 986 :=
  pulse_of_run pulse986_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 987 pulses. -/
def start_987 : Level := canon 987

checkpoints pulse987 := schedule from start_987

theorem pulse_987 : Pulse 987 :=
  pulse_of_run pulse987_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 988 pulses. -/
def start_988 : Level := canon 988

checkpoints pulse988 := schedule from start_988

theorem pulse_988 : Pulse 988 :=
  pulse_of_run pulse988_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 989 pulses. -/
def start_989 : Level := canon 989

checkpoints pulse989 := schedule from start_989

theorem pulse_989 : Pulse 989 :=
  pulse_of_run pulse989_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 990 pulses. -/
def start_990 : Level := canon 990

checkpoints pulse990 := schedule from start_990

theorem pulse_990 : Pulse 990 :=
  pulse_of_run pulse990_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 991 pulses. -/
def start_991 : Level := canon 991

checkpoints pulse991 := schedule from start_991

theorem pulse_991 : Pulse 991 :=
  pulse_of_run pulse991_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 992 pulses. -/
def start_992 : Level := canon 992

checkpoints pulse992 := schedule from start_992

theorem pulse_992 : Pulse 992 :=
  pulse_of_run pulse992_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 993 pulses. -/
def start_993 : Level := canon 993

checkpoints pulse993 := schedule from start_993

theorem pulse_993 : Pulse 993 :=
  pulse_of_run pulse993_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 994 pulses. -/
def start_994 : Level := canon 994

checkpoints pulse994 := schedule from start_994

theorem pulse_994 : Pulse 994 :=
  pulse_of_run pulse994_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 995 pulses. -/
def start_995 : Level := canon 995

checkpoints pulse995 := schedule from start_995

theorem pulse_995 : Pulse 995 :=
  pulse_of_run pulse995_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 996 pulses. -/
def start_996 : Level := canon 996

checkpoints pulse996 := schedule from start_996

theorem pulse_996 : Pulse 996 :=
  pulse_of_run pulse996_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 997 pulses. -/
def start_997 : Level := canon 997

checkpoints pulse997 := schedule from start_997

theorem pulse_997 : Pulse 997 :=
  pulse_of_run pulse997_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 998 pulses. -/
def start_998 : Level := canon 998

checkpoints pulse998 := schedule from start_998

theorem pulse_998 : Pulse 998 :=
  pulse_of_run pulse998_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 999 pulses. -/
def start_999 : Level := canon 999

checkpoints pulse999 := schedule from start_999

theorem pulse_999 : Pulse 999 :=
  pulse_of_run pulse999_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 1000 pulses. -/
def start_1000 : Level := canon 1000

checkpoints pulse1000 := schedule from start_1000

theorem pulse_1000 : Pulse 1000 :=
  pulse_of_run pulse1000_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 1001 pulses. -/
def start_1001 : Level := canon 1001

checkpoints pulse1001 := schedule from start_1001

theorem pulse_1001 : Pulse 1001 :=
  pulse_of_run pulse1001_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 1002 pulses. -/
def start_1002 : Level := canon 1002

checkpoints pulse1002 := schedule from start_1002

theorem pulse_1002 : Pulse 1002 :=
  pulse_of_run pulse1002_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 1003 pulses. -/
def start_1003 : Level := canon 1003

checkpoints pulse1003 := schedule from start_1003

theorem pulse_1003 : Pulse 1003 :=
  pulse_of_run pulse1003_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 1004 pulses. -/
def start_1004 : Level := canon 1004

checkpoints pulse1004 := schedule from start_1004

theorem pulse_1004 : Pulse 1004 :=
  pulse_of_run pulse1004_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 1005 pulses. -/
def start_1005 : Level := canon 1005

checkpoints pulse1005 := schedule from start_1005

theorem pulse_1005 : Pulse 1005 :=
  pulse_of_run pulse1005_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 1006 pulses. -/
def start_1006 : Level := canon 1006

checkpoints pulse1006 := schedule from start_1006

theorem pulse_1006 : Pulse 1006 :=
  pulse_of_run pulse1006_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 1007 pulses. -/
def start_1007 : Level := canon 1007

checkpoints pulse1007 := schedule from start_1007

theorem pulse_1007 : Pulse 1007 :=
  pulse_of_run pulse1007_run (by circuit_decide) (by circuit_decide)

theorem pulses_984 (j : ℕ) (h1 : 984 ≤ j) (h2 : j < 1008) : Pulse j := by
  interval_cases j
  exacts [
    pulse_984, pulse_985, pulse_986, pulse_987, pulse_988, pulse_989, pulse_990, pulse_991,
    pulse_992, pulse_993, pulse_994, pulse_995, pulse_996, pulse_997, pulse_998, pulse_999,
    pulse_1000, pulse_1001, pulse_1002, pulse_1003, pulse_1004, pulse_1005, pulse_1006, pulse_1007]

assert_standard_axioms pulses_984

end Redstone.Exhaustive.DropperTFF
