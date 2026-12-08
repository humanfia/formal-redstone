import RedstoneProps.SevenSegmentShowsDecimalDigits

/-!
# The decimal seven-segment decoder: the inputs 5, 6, 7 and 9

The runs of the truth table of
`formal/RedstoneProps/RedstoneProps/SevenSegmentShowsDecimalDigits.lean` for the inputs 5, 6, 7 and
9, each from the circuit at rest with the levers of the bits of the input used before game tick 1,
followed for 60 game ticks, after which the level is at rest; so the lamps show the digit from game
tick 60 on, for ever. They are in a file of their own because each run costs the kernel 12 to 18
seconds (a level of 447 blocks, up to 27 game ticks in which blocks change).
`SevenSegmentDecimal/Table.lean` joins them.
-/

set_option Elab.async false

namespace Redstone.Theorems.Arithmetic.SevenSegmentDecimal

/-- The input 5: its levers, then 60 game ticks. -/
def schedule5 : Schedule := schedule 5 60

checkpoints run5 := schedule5 from circuit

theorem shows5 (n : ℕ) : Shows 5 n := by
  have h0 : rules.runSchedule (Schedule.first (inputs 5) 60) circuit = run5_60 := run5_run
  have h := runSchedule_first_of_quiescent (m := n) (by decide) h0 (by circuit_decide)
  unfold Shows schedule
  rw [h, lit_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows5

/-- The input 6: its levers, then 60 game ticks. -/
def schedule6 : Schedule := schedule 6 60

checkpoints run6 := schedule6 from circuit

theorem shows6 (n : ℕ) : Shows 6 n := by
  have h0 : rules.runSchedule (Schedule.first (inputs 6) 60) circuit = run6_60 := run6_run
  have h := runSchedule_first_of_quiescent (m := n) (by decide) h0 (by circuit_decide)
  unfold Shows schedule
  rw [h, lit_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows6

/-- The input 7: its levers, then 60 game ticks. -/
def schedule7 : Schedule := schedule 7 60

checkpoints run7 := schedule7 from circuit

theorem shows7 (n : ℕ) : Shows 7 n := by
  have h0 : rules.runSchedule (Schedule.first (inputs 7) 60) circuit = run7_60 := run7_run
  have h := runSchedule_first_of_quiescent (m := n) (by decide) h0 (by circuit_decide)
  unfold Shows schedule
  rw [h, lit_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows7

/-- The input 9: its levers, then 60 game ticks. -/
def schedule9 : Schedule := schedule 9 60

checkpoints run9 := schedule9 from circuit

theorem shows9 (n : ℕ) : Shows 9 n := by
  have h0 : rules.runSchedule (Schedule.first (inputs 9) 60) circuit = run9_60 := run9_run
  have h := runSchedule_first_of_quiescent (m := n) (by decide) h0 (by circuit_decide)
  unfold Shows schedule
  rw [h, lit_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows9

end Redstone.Theorems.Arithmetic.SevenSegmentDecimal
