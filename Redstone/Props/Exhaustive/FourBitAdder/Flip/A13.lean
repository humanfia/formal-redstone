import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B00C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B00C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B01C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B01C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B02C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B02C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B03C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B03C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B04C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B04C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B05C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B05C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B06C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B06C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B07C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B07C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B08C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B08C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B09C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B09C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B10C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B10C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B11C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B11C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B12C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B12C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B13C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B13C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B14C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B14C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B15C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A13B15C1

/-! One lever used on the 4-bit adder at rest: the 288 runs with `a = 13`, joined. -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

theorem flipsA_13 (b : ℕ) (hb : b < 16) (c : Bool) (i : ℕ) (hi : i < 9) (n : ℕ) :
    Flips 13 b c i n := by
  interval_cases b <;> cases c
  exacts [
    flips_13_0_0 i hi n, flips_13_0_1 i hi n, flips_13_1_0 i hi n, flips_13_1_1 i hi n,
    flips_13_2_0 i hi n, flips_13_2_1 i hi n, flips_13_3_0 i hi n, flips_13_3_1 i hi n,
    flips_13_4_0 i hi n, flips_13_4_1 i hi n, flips_13_5_0 i hi n, flips_13_5_1 i hi n,
    flips_13_6_0 i hi n, flips_13_6_1 i hi n, flips_13_7_0 i hi n, flips_13_7_1 i hi n,
    flips_13_8_0 i hi n, flips_13_8_1 i hi n, flips_13_9_0 i hi n, flips_13_9_1 i hi n,
    flips_13_10_0 i hi n, flips_13_10_1 i hi n, flips_13_11_0 i hi n, flips_13_11_1 i hi n,
    flips_13_12_0 i hi n, flips_13_12_1 i hi n, flips_13_13_0 i hi n, flips_13_13_1 i hi n,
    flips_13_14_0 i hi n, flips_13_14_1 i hi n, flips_13_15_0 i hi n, flips_13_15_1 i hi n]

assert_standard_axioms flipsA_13

end Redstone.Exhaustive.FourBitAdder
