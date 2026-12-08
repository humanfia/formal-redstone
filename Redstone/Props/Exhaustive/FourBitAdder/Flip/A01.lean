import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B00C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B00C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B01C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B01C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B02C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B02C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B03C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B03C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B04C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B04C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B05C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B05C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B06C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B06C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B07C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B07C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B08C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B08C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B09C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B09C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B10C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B10C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B11C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B11C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B12C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B12C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B13C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B13C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B14C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B14C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B15C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A01B15C1

/-! One lever used on the 4-bit adder at rest: the 288 runs with `a = 1`, joined. -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

theorem flipsA_1 (b : ℕ) (hb : b < 16) (c : Bool) (i : ℕ) (hi : i < 9) (n : ℕ) :
    Flips 1 b c i n := by
  interval_cases b <;> cases c
  exacts [
    flips_1_0_0 i hi n, flips_1_0_1 i hi n, flips_1_1_0 i hi n, flips_1_1_1 i hi n,
    flips_1_2_0 i hi n, flips_1_2_1 i hi n, flips_1_3_0 i hi n, flips_1_3_1 i hi n,
    flips_1_4_0 i hi n, flips_1_4_1 i hi n, flips_1_5_0 i hi n, flips_1_5_1 i hi n,
    flips_1_6_0 i hi n, flips_1_6_1 i hi n, flips_1_7_0 i hi n, flips_1_7_1 i hi n,
    flips_1_8_0 i hi n, flips_1_8_1 i hi n, flips_1_9_0 i hi n, flips_1_9_1 i hi n,
    flips_1_10_0 i hi n, flips_1_10_1 i hi n, flips_1_11_0 i hi n, flips_1_11_1 i hi n,
    flips_1_12_0 i hi n, flips_1_12_1 i hi n, flips_1_13_0 i hi n, flips_1_13_1 i hi n,
    flips_1_14_0 i hi n, flips_1_14_1 i hi n, flips_1_15_0 i hi n, flips_1_15_1 i hi n]

assert_standard_axioms flipsA_1

end Redstone.Exhaustive.FourBitAdder
