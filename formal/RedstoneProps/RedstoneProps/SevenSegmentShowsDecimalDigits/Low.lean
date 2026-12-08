import RedstoneProps.SevenSegmentShowsDecimalDigits

/-!
# The decimal seven-segment decoder: the inputs 1 to 4

The runs of the truth table of
`formal/RedstoneProps/RedstoneProps/SevenSegmentShowsDecimalDigits.lean` for the inputs 1 to 4, each
from the circuit at rest with the levers of the bits of the input used before game tick 1, followed
for 60 game ticks, after which the level is at rest; so the lamps show the digit from game tick 60
on, for ever. They are in a file of their own because each run costs the kernel 12 to 18 seconds (a
level of 447 blocks, up to 27 game ticks in which blocks change). `SevenSegmentDecimal/Table.lean`
joins them.
-/

set_option Elab.async false

namespace Redstone.Theorems.Arithmetic.SevenSegmentDecimal

/-- The input 1: its levers, then 60 game ticks. -/
def schedule1 : Schedule := schedule 1 60

checkpoints run1 := schedule1 from circuit

theorem shows1 (n : ℕ) : Shows 1 n := by
  have h0 : rules.runSchedule (Schedule.first (inputs 1) 60) circuit = run1_60 := run1_run
  have h := runSchedule_first_of_quiescent (m := n) (by decide) h0 (by circuit_decide)
  unfold Shows schedule
  rw [h, lit_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows1

/-- The input 2: its levers, then 60 game ticks. -/
def schedule2 : Schedule := schedule 2 60

checkpoints run2 := schedule2 from circuit

theorem shows2 (n : ℕ) : Shows 2 n := by
  have h0 : rules.runSchedule (Schedule.first (inputs 2) 60) circuit = run2_60 := run2_run
  have h := runSchedule_first_of_quiescent (m := n) (by decide) h0 (by circuit_decide)
  unfold Shows schedule
  rw [h, lit_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows2

/-- The input 3: its levers, then 60 game ticks. -/
def schedule3 : Schedule := schedule 3 60

checkpoints run3 := schedule3 from circuit

theorem shows3 (n : ℕ) : Shows 3 n := by
  have h0 : rules.runSchedule (Schedule.first (inputs 3) 60) circuit = run3_60 := run3_run
  have h := runSchedule_first_of_quiescent (m := n) (by decide) h0 (by circuit_decide)
  unfold Shows schedule
  rw [h, lit_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows3

/-- The input 4: its levers, then 60 game ticks. -/
def schedule4 : Schedule := schedule 4 60

checkpoints run4 := schedule4 from circuit

theorem shows4 (n : ℕ) : Shows 4 n := by
  have h0 : rules.runSchedule (Schedule.first (inputs 4) 60) circuit = run4_60 := run4_run
  have h := runSchedule_first_of_quiescent (m := n) (by decide) h0 (by circuit_decide)
  unfold Shows schedule
  rw [h, lit_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows4

end Redstone.Theorems.Arithmetic.SevenSegmentDecimal
