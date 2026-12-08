import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B00C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B00C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B01C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B01C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B02C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B02C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B03C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B03C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B04C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B04C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B05C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B05C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B06C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B06C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B07C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B07C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B08C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B08C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B09C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B09C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B10C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B10C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B11C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B11C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B12C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B12C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B13C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B13C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B14C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B14C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B15C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A04B15C1

/-! One lever used on the 4-bit adder at rest: the 288 runs with `a = 4`, joined. -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

theorem flipsA_4 (b : ℕ) (hb : b < 16) (c : Bool) (i : ℕ) (hi : i < 9) (n : ℕ) :
    Flips 4 b c i n := by
  interval_cases b <;> cases c
  exacts [
    flips_4_0_0 i hi n, flips_4_0_1 i hi n, flips_4_1_0 i hi n, flips_4_1_1 i hi n,
    flips_4_2_0 i hi n, flips_4_2_1 i hi n, flips_4_3_0 i hi n, flips_4_3_1 i hi n,
    flips_4_4_0 i hi n, flips_4_4_1 i hi n, flips_4_5_0 i hi n, flips_4_5_1 i hi n,
    flips_4_6_0 i hi n, flips_4_6_1 i hi n, flips_4_7_0 i hi n, flips_4_7_1 i hi n,
    flips_4_8_0 i hi n, flips_4_8_1 i hi n, flips_4_9_0 i hi n, flips_4_9_1 i hi n,
    flips_4_10_0 i hi n, flips_4_10_1 i hi n, flips_4_11_0 i hi n, flips_4_11_1 i hi n,
    flips_4_12_0 i hi n, flips_4_12_1 i hi n, flips_4_13_0 i hi n, flips_4_13_1 i hi n,
    flips_4_14_0 i hi n, flips_4_14_1 i hi n, flips_4_15_0 i hi n, flips_4_15_1 i hi n]

assert_standard_axioms flipsA_4

end Redstone.Exhaustive.FourBitAdder
