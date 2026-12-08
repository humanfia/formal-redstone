import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B00C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B00C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B01C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B01C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B02C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B02C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B03C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B03C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B04C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B04C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B05C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B05C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B06C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B06C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B07C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B07C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B08C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B08C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B09C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B09C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B10C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B10C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B11C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B11C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B12C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B12C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B13C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B13C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B14C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B14C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B15C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A06B15C1

/-! One lever used on the 4-bit adder at rest: the 288 runs with `a = 6`, joined. -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

theorem flipsA_6 (b : ℕ) (hb : b < 16) (c : Bool) (i : ℕ) (hi : i < 9) (n : ℕ) :
    Flips 6 b c i n := by
  interval_cases b <;> cases c
  exacts [
    flips_6_0_0 i hi n, flips_6_0_1 i hi n, flips_6_1_0 i hi n, flips_6_1_1 i hi n,
    flips_6_2_0 i hi n, flips_6_2_1 i hi n, flips_6_3_0 i hi n, flips_6_3_1 i hi n,
    flips_6_4_0 i hi n, flips_6_4_1 i hi n, flips_6_5_0 i hi n, flips_6_5_1 i hi n,
    flips_6_6_0 i hi n, flips_6_6_1 i hi n, flips_6_7_0 i hi n, flips_6_7_1 i hi n,
    flips_6_8_0 i hi n, flips_6_8_1 i hi n, flips_6_9_0 i hi n, flips_6_9_1 i hi n,
    flips_6_10_0 i hi n, flips_6_10_1 i hi n, flips_6_11_0 i hi n, flips_6_11_1 i hi n,
    flips_6_12_0 i hi n, flips_6_12_1 i hi n, flips_6_13_0 i hi n, flips_6_13_1 i hi n,
    flips_6_14_0 i hi n, flips_6_14_1 i hi n, flips_6_15_0 i hi n, flips_6_15_1 i hi n]

assert_standard_axioms flipsA_6

end Redstone.Exhaustive.FourBitAdder
