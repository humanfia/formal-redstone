import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B00C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B00C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B01C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B01C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B02C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B02C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B03C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B03C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B04C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B04C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B05C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B05C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B06C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B06C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B07C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B07C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B08C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B08C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B09C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B09C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B10C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B10C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B11C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B11C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B12C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B12C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B13C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B13C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B14C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B14C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B15C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A09B15C1

/-! One lever used on the 4-bit adder at rest: the 288 runs with `a = 9`, joined. -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

theorem flipsA_9 (b : ℕ) (hb : b < 16) (c : Bool) (i : ℕ) (hi : i < 9) (n : ℕ) :
    Flips 9 b c i n := by
  interval_cases b <;> cases c
  exacts [
    flips_9_0_0 i hi n, flips_9_0_1 i hi n, flips_9_1_0 i hi n, flips_9_1_1 i hi n,
    flips_9_2_0 i hi n, flips_9_2_1 i hi n, flips_9_3_0 i hi n, flips_9_3_1 i hi n,
    flips_9_4_0 i hi n, flips_9_4_1 i hi n, flips_9_5_0 i hi n, flips_9_5_1 i hi n,
    flips_9_6_0 i hi n, flips_9_6_1 i hi n, flips_9_7_0 i hi n, flips_9_7_1 i hi n,
    flips_9_8_0 i hi n, flips_9_8_1 i hi n, flips_9_9_0 i hi n, flips_9_9_1 i hi n,
    flips_9_10_0 i hi n, flips_9_10_1 i hi n, flips_9_11_0 i hi n, flips_9_11_1 i hi n,
    flips_9_12_0 i hi n, flips_9_12_1 i hi n, flips_9_13_0 i hi n, flips_9_13_1 i hi n,
    flips_9_14_0 i hi n, flips_9_14_1 i hi n, flips_9_15_0 i hi n, flips_9_15_1 i hi n]

assert_standard_axioms flipsA_9

end Redstone.Exhaustive.FourBitAdder
