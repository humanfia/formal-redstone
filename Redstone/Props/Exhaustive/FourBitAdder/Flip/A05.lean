import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B00C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B00C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B01C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B01C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B02C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B02C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B03C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B03C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B04C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B04C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B05C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B05C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B06C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B06C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B07C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B07C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B08C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B08C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B09C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B09C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B10C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B10C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B11C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B11C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B12C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B12C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B13C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B13C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B14C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B14C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B15C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A05B15C1

/-! One lever used on the 4-bit adder at rest: the 288 runs with `a = 5`, joined. -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

theorem flipsA_5 (b : ℕ) (hb : b < 16) (c : Bool) (i : ℕ) (hi : i < 9) (n : ℕ) :
    Flips 5 b c i n := by
  interval_cases b <;> cases c
  exacts [
    flips_5_0_0 i hi n, flips_5_0_1 i hi n, flips_5_1_0 i hi n, flips_5_1_1 i hi n,
    flips_5_2_0 i hi n, flips_5_2_1 i hi n, flips_5_3_0 i hi n, flips_5_3_1 i hi n,
    flips_5_4_0 i hi n, flips_5_4_1 i hi n, flips_5_5_0 i hi n, flips_5_5_1 i hi n,
    flips_5_6_0 i hi n, flips_5_6_1 i hi n, flips_5_7_0 i hi n, flips_5_7_1 i hi n,
    flips_5_8_0 i hi n, flips_5_8_1 i hi n, flips_5_9_0 i hi n, flips_5_9_1 i hi n,
    flips_5_10_0 i hi n, flips_5_10_1 i hi n, flips_5_11_0 i hi n, flips_5_11_1 i hi n,
    flips_5_12_0 i hi n, flips_5_12_1 i hi n, flips_5_13_0 i hi n, flips_5_13_1 i hi n,
    flips_5_14_0 i hi n, flips_5_14_1 i hi n, flips_5_15_0 i hi n, flips_5_15_1 i hi n]

assert_standard_axioms flipsA_5

end Redstone.Exhaustive.FourBitAdder
