import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B00C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B00C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B01C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B01C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B02C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B02C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B03C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B03C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B04C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B04C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B05C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B05C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B06C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B06C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B07C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B07C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B08C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B08C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B09C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B09C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B10C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B10C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B11C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B11C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B12C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B12C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B13C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B13C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B14C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B14C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B15C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A02B15C1

/-! One lever used on the 4-bit adder at rest: the 288 runs with `a = 2`, joined. -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

theorem flipsA_2 (b : ℕ) (hb : b < 16) (c : Bool) (i : ℕ) (hi : i < 9) (n : ℕ) :
    Flips 2 b c i n := by
  interval_cases b <;> cases c
  exacts [
    flips_2_0_0 i hi n, flips_2_0_1 i hi n, flips_2_1_0 i hi n, flips_2_1_1 i hi n,
    flips_2_2_0 i hi n, flips_2_2_1 i hi n, flips_2_3_0 i hi n, flips_2_3_1 i hi n,
    flips_2_4_0 i hi n, flips_2_4_1 i hi n, flips_2_5_0 i hi n, flips_2_5_1 i hi n,
    flips_2_6_0 i hi n, flips_2_6_1 i hi n, flips_2_7_0 i hi n, flips_2_7_1 i hi n,
    flips_2_8_0 i hi n, flips_2_8_1 i hi n, flips_2_9_0 i hi n, flips_2_9_1 i hi n,
    flips_2_10_0 i hi n, flips_2_10_1 i hi n, flips_2_11_0 i hi n, flips_2_11_1 i hi n,
    flips_2_12_0 i hi n, flips_2_12_1 i hi n, flips_2_13_0 i hi n, flips_2_13_1 i hi n,
    flips_2_14_0 i hi n, flips_2_14_1 i hi n, flips_2_15_0 i hi n, flips_2_15_1 i hi n]

assert_standard_axioms flipsA_2

end Redstone.Exhaustive.FourBitAdder
