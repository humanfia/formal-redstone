import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B00C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B00C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B01C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B01C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B02C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B02C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B03C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B03C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B04C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B04C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B05C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B05C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B06C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B06C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B07C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B07C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B08C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B08C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B09C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B09C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B10C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B10C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B11C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B11C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B12C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B12C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B13C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B13C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B14C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B14C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B15C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A03B15C1

/-! One lever used on the 4-bit adder at rest: the 288 runs with `a = 3`, joined. -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

theorem flipsA_3 (b : ℕ) (hb : b < 16) (c : Bool) (i : ℕ) (hi : i < 9) (n : ℕ) :
    Flips 3 b c i n := by
  interval_cases b <;> cases c
  exacts [
    flips_3_0_0 i hi n, flips_3_0_1 i hi n, flips_3_1_0 i hi n, flips_3_1_1 i hi n,
    flips_3_2_0 i hi n, flips_3_2_1 i hi n, flips_3_3_0 i hi n, flips_3_3_1 i hi n,
    flips_3_4_0 i hi n, flips_3_4_1 i hi n, flips_3_5_0 i hi n, flips_3_5_1 i hi n,
    flips_3_6_0 i hi n, flips_3_6_1 i hi n, flips_3_7_0 i hi n, flips_3_7_1 i hi n,
    flips_3_8_0 i hi n, flips_3_8_1 i hi n, flips_3_9_0 i hi n, flips_3_9_1 i hi n,
    flips_3_10_0 i hi n, flips_3_10_1 i hi n, flips_3_11_0 i hi n, flips_3_11_1 i hi n,
    flips_3_12_0 i hi n, flips_3_12_1 i hi n, flips_3_13_0 i hi n, flips_3_13_1 i hi n,
    flips_3_14_0 i hi n, flips_3_14_1 i hi n, flips_3_15_0 i hi n, flips_3_15_1 i hi n]

assert_standard_axioms flipsA_3

end Redstone.Exhaustive.FourBitAdder
