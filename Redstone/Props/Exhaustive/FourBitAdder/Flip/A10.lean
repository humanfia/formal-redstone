import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B00C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B00C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B01C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B01C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B02C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B02C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B03C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B03C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B04C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B04C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B05C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B05C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B06C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B06C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B07C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B07C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B08C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B08C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B09C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B09C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B10C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B10C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B11C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B11C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B12C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B12C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B13C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B13C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B14C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B14C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B15C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A10B15C1

/-! One lever used on the 4-bit adder at rest: the 288 runs with `a = 10`, joined. -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

theorem flipsA_10 (b : ℕ) (hb : b < 16) (c : Bool) (i : ℕ) (hi : i < 9) (n : ℕ) :
    Flips 10 b c i n := by
  interval_cases b <;> cases c
  exacts [
    flips_10_0_0 i hi n, flips_10_0_1 i hi n, flips_10_1_0 i hi n, flips_10_1_1 i hi n,
    flips_10_2_0 i hi n, flips_10_2_1 i hi n, flips_10_3_0 i hi n, flips_10_3_1 i hi n,
    flips_10_4_0 i hi n, flips_10_4_1 i hi n, flips_10_5_0 i hi n, flips_10_5_1 i hi n,
    flips_10_6_0 i hi n, flips_10_6_1 i hi n, flips_10_7_0 i hi n, flips_10_7_1 i hi n,
    flips_10_8_0 i hi n, flips_10_8_1 i hi n, flips_10_9_0 i hi n, flips_10_9_1 i hi n,
    flips_10_10_0 i hi n, flips_10_10_1 i hi n, flips_10_11_0 i hi n, flips_10_11_1 i hi n,
    flips_10_12_0 i hi n, flips_10_12_1 i hi n, flips_10_13_0 i hi n, flips_10_13_1 i hi n,
    flips_10_14_0 i hi n, flips_10_14_1 i hi n, flips_10_15_0 i hi n, flips_10_15_1 i hi n]

assert_standard_axioms flipsA_10

end Redstone.Exhaustive.FourBitAdder
