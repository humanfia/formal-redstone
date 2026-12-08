import Redstone.Props.Theorems.Arithmetic.SevenSegmentDecimal.Low
import Redstone.Props.Theorems.Arithmetic.SevenSegmentDecimal.High

/-!
# The decimal seven-segment decoder: the truth table

The ten runs of `SevenSegmentDecimal.lean`, `SevenSegmentDecimal/Low.lean` and
`SevenSegmentDecimal/High.lean`, joined.
-/

set_option Elab.async false

namespace Redstone.Theorems.Arithmetic.SevenSegmentDecimal

/-- **The truth table of the display.** Whatever the input `v` from 0 to 9: when the levers of
its bits are used on the circuit at rest, then after 60 game ticks, and after any number of
game ticks more, the lit segments are exactly those of the digit `v`, and the model has reached
no bound. -/
theorem shows (v : Fin 10) (n : ℕ) :
    lit (rules.runSchedule (schedule v (60 + n)) circuit) = some (digit v) ∧
      (rules.runSchedule (schedule v (60 + n)) circuit).overflow = false := by
  fin_cases v
  exacts [shows0 n, shows1 n, shows2 n, shows3 n, shows4 n, shows5 n, shows6 n, shows7 n,
    shows8 n, shows9 n]

assert_standard_axioms shows

end Redstone.Theorems.Arithmetic.SevenSegmentDecimal
