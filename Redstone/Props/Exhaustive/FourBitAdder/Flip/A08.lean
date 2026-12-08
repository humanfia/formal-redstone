import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B00C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B00C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B01C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B01C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B02C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B02C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B03C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B03C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B04C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B04C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B05C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B05C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B06C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B06C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B07C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B07C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B08C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B08C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B09C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B09C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B10C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B10C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B11C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B11C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B12C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B12C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B13C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B13C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B14C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B14C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B15C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A08B15C1

/-! One lever used on the 4-bit adder at rest: the 288 runs with `a = 8`, joined. -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

theorem flipsA_8 (b : ℕ) (hb : b < 16) (c : Bool) (i : ℕ) (hi : i < 9) (n : ℕ) :
    Flips 8 b c i n := by
  interval_cases b <;> cases c
  exacts [
    flips_8_0_0 i hi n, flips_8_0_1 i hi n, flips_8_1_0 i hi n, flips_8_1_1 i hi n,
    flips_8_2_0 i hi n, flips_8_2_1 i hi n, flips_8_3_0 i hi n, flips_8_3_1 i hi n,
    flips_8_4_0 i hi n, flips_8_4_1 i hi n, flips_8_5_0 i hi n, flips_8_5_1 i hi n,
    flips_8_6_0 i hi n, flips_8_6_1 i hi n, flips_8_7_0 i hi n, flips_8_7_1 i hi n,
    flips_8_8_0 i hi n, flips_8_8_1 i hi n, flips_8_9_0 i hi n, flips_8_9_1 i hi n,
    flips_8_10_0 i hi n, flips_8_10_1 i hi n, flips_8_11_0 i hi n, flips_8_11_1 i hi n,
    flips_8_12_0 i hi n, flips_8_12_1 i hi n, flips_8_13_0 i hi n, flips_8_13_1 i hi n,
    flips_8_14_0 i hi n, flips_8_14_1 i hi n, flips_8_15_0 i hi n, flips_8_15_1 i hi n]

assert_standard_axioms flipsA_8

end Redstone.Exhaustive.FourBitAdder
