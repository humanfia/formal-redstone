import Redstone.Props.Exhaustive.DropperTFF.Basic

/-! The dropper T flip-flop: the pulses from `canon j` for `624 ≤ j < 648` (`pulses_624`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The circuit after 624 pulses. -/
def start_624 : Level := canon 624

checkpoints pulse624 := schedule from start_624

theorem pulse_624 : Pulse 624 :=
  pulse_of_run pulse624_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 625 pulses. -/
def start_625 : Level := canon 625

checkpoints pulse625 := schedule from start_625

theorem pulse_625 : Pulse 625 :=
  pulse_of_run pulse625_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 626 pulses. -/
def start_626 : Level := canon 626

checkpoints pulse626 := schedule from start_626

theorem pulse_626 : Pulse 626 :=
  pulse_of_run pulse626_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 627 pulses. -/
def start_627 : Level := canon 627

checkpoints pulse627 := schedule from start_627

theorem pulse_627 : Pulse 627 :=
  pulse_of_run pulse627_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 628 pulses. -/
def start_628 : Level := canon 628

checkpoints pulse628 := schedule from start_628

theorem pulse_628 : Pulse 628 :=
  pulse_of_run pulse628_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 629 pulses. -/
def start_629 : Level := canon 629

checkpoints pulse629 := schedule from start_629

theorem pulse_629 : Pulse 629 :=
  pulse_of_run pulse629_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 630 pulses. -/
def start_630 : Level := canon 630

checkpoints pulse630 := schedule from start_630

theorem pulse_630 : Pulse 630 :=
  pulse_of_run pulse630_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 631 pulses. -/
def start_631 : Level := canon 631

checkpoints pulse631 := schedule from start_631

theorem pulse_631 : Pulse 631 :=
  pulse_of_run pulse631_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 632 pulses. -/
def start_632 : Level := canon 632

checkpoints pulse632 := schedule from start_632

theorem pulse_632 : Pulse 632 :=
  pulse_of_run pulse632_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 633 pulses. -/
def start_633 : Level := canon 633

checkpoints pulse633 := schedule from start_633

theorem pulse_633 : Pulse 633 :=
  pulse_of_run pulse633_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 634 pulses. -/
def start_634 : Level := canon 634

checkpoints pulse634 := schedule from start_634

theorem pulse_634 : Pulse 634 :=
  pulse_of_run pulse634_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 635 pulses. -/
def start_635 : Level := canon 635

checkpoints pulse635 := schedule from start_635

theorem pulse_635 : Pulse 635 :=
  pulse_of_run pulse635_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 636 pulses. -/
def start_636 : Level := canon 636

checkpoints pulse636 := schedule from start_636

theorem pulse_636 : Pulse 636 :=
  pulse_of_run pulse636_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 637 pulses. -/
def start_637 : Level := canon 637

checkpoints pulse637 := schedule from start_637

theorem pulse_637 : Pulse 637 :=
  pulse_of_run pulse637_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 638 pulses. -/
def start_638 : Level := canon 638

checkpoints pulse638 := schedule from start_638

theorem pulse_638 : Pulse 638 :=
  pulse_of_run pulse638_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 639 pulses. -/
def start_639 : Level := canon 639

checkpoints pulse639 := schedule from start_639

theorem pulse_639 : Pulse 639 :=
  pulse_of_run pulse639_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 640 pulses. -/
def start_640 : Level := canon 640

checkpoints pulse640 := schedule from start_640

theorem pulse_640 : Pulse 640 :=
  pulse_of_run pulse640_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 641 pulses. -/
def start_641 : Level := canon 641

checkpoints pulse641 := schedule from start_641

theorem pulse_641 : Pulse 641 :=
  pulse_of_run pulse641_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 642 pulses. -/
def start_642 : Level := canon 642

checkpoints pulse642 := schedule from start_642

theorem pulse_642 : Pulse 642 :=
  pulse_of_run pulse642_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 643 pulses. -/
def start_643 : Level := canon 643

checkpoints pulse643 := schedule from start_643

theorem pulse_643 : Pulse 643 :=
  pulse_of_run pulse643_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 644 pulses. -/
def start_644 : Level := canon 644

checkpoints pulse644 := schedule from start_644

theorem pulse_644 : Pulse 644 :=
  pulse_of_run pulse644_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 645 pulses. -/
def start_645 : Level := canon 645

checkpoints pulse645 := schedule from start_645

theorem pulse_645 : Pulse 645 :=
  pulse_of_run pulse645_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 646 pulses. -/
def start_646 : Level := canon 646

checkpoints pulse646 := schedule from start_646

theorem pulse_646 : Pulse 646 :=
  pulse_of_run pulse646_run (by circuit_decide) (by circuit_decide)

/-- The circuit after 647 pulses. -/
def start_647 : Level := canon 647

checkpoints pulse647 := schedule from start_647

theorem pulse_647 : Pulse 647 :=
  pulse_of_run pulse647_run (by circuit_decide) (by circuit_decide)

theorem pulses_624 (j : ℕ) (h1 : 624 ≤ j) (h2 : j < 648) : Pulse j := by
  interval_cases j
  exacts [
    pulse_624, pulse_625, pulse_626, pulse_627, pulse_628, pulse_629, pulse_630, pulse_631,
    pulse_632, pulse_633, pulse_634, pulse_635, pulse_636, pulse_637, pulse_638, pulse_639,
    pulse_640, pulse_641, pulse_642, pulse_643, pulse_644, pulse_645, pulse_646, pulse_647]

assert_standard_axioms pulses_624

end Redstone.Exhaustive.DropperTFF
