import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B00C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B00C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B01C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B01C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B02C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B02C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B03C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B03C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B04C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B04C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B05C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B05C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B06C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B06C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B07C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B07C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B08C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B08C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B09C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B09C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B10C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B10C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B11C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B11C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B12C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B12C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B13C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B13C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B14C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B14C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B15C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A14B15C1

/-! One lever used on the 4-bit adder at rest: the 288 runs with `a = 14`, joined. -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

theorem flipsA_14 (b : ℕ) (hb : b < 16) (c : Bool) (i : ℕ) (hi : i < 9) (n : ℕ) :
    Flips 14 b c i n := by
  interval_cases b <;> cases c
  exacts [
    flips_14_0_0 i hi n, flips_14_0_1 i hi n, flips_14_1_0 i hi n, flips_14_1_1 i hi n,
    flips_14_2_0 i hi n, flips_14_2_1 i hi n, flips_14_3_0 i hi n, flips_14_3_1 i hi n,
    flips_14_4_0 i hi n, flips_14_4_1 i hi n, flips_14_5_0 i hi n, flips_14_5_1 i hi n,
    flips_14_6_0 i hi n, flips_14_6_1 i hi n, flips_14_7_0 i hi n, flips_14_7_1 i hi n,
    flips_14_8_0 i hi n, flips_14_8_1 i hi n, flips_14_9_0 i hi n, flips_14_9_1 i hi n,
    flips_14_10_0 i hi n, flips_14_10_1 i hi n, flips_14_11_0 i hi n, flips_14_11_1 i hi n,
    flips_14_12_0 i hi n, flips_14_12_1 i hi n, flips_14_13_0 i hi n, flips_14_13_1 i hi n,
    flips_14_14_0 i hi n, flips_14_14_1 i hi n, flips_14_15_0 i hi n, flips_14_15_1 i hi n]

assert_standard_axioms flipsA_14

end Redstone.Exhaustive.FourBitAdder
