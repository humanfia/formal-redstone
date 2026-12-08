import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B00C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B00C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B01C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B01C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B02C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B02C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B03C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B03C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B04C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B04C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B05C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B05C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B06C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B06C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B07C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B07C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B08C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B08C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B09C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B09C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B10C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B10C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B11C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B11C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B12C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B12C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B13C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B13C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B14C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B14C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B15C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A07B15C1

/-! One lever used on the 4-bit adder at rest: the 288 runs with `a = 7`, joined. -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

theorem flipsA_7 (b : ℕ) (hb : b < 16) (c : Bool) (i : ℕ) (hi : i < 9) (n : ℕ) :
    Flips 7 b c i n := by
  interval_cases b <;> cases c
  exacts [
    flips_7_0_0 i hi n, flips_7_0_1 i hi n, flips_7_1_0 i hi n, flips_7_1_1 i hi n,
    flips_7_2_0 i hi n, flips_7_2_1 i hi n, flips_7_3_0 i hi n, flips_7_3_1 i hi n,
    flips_7_4_0 i hi n, flips_7_4_1 i hi n, flips_7_5_0 i hi n, flips_7_5_1 i hi n,
    flips_7_6_0 i hi n, flips_7_6_1 i hi n, flips_7_7_0 i hi n, flips_7_7_1 i hi n,
    flips_7_8_0 i hi n, flips_7_8_1 i hi n, flips_7_9_0 i hi n, flips_7_9_1 i hi n,
    flips_7_10_0 i hi n, flips_7_10_1 i hi n, flips_7_11_0 i hi n, flips_7_11_1 i hi n,
    flips_7_12_0 i hi n, flips_7_12_1 i hi n, flips_7_13_0 i hi n, flips_7_13_1 i hi n,
    flips_7_14_0 i hi n, flips_7_14_1 i hi n, flips_7_15_0 i hi n, flips_7_15_1 i hi n]

assert_standard_axioms flipsA_7

end Redstone.Exhaustive.FourBitAdder
