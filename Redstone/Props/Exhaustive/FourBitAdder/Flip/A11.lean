import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B00C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B00C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B01C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B01C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B02C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B02C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B03C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B03C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B04C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B04C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B05C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B05C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B06C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B06C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B07C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B07C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B08C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B08C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B09C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B09C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B10C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B10C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B11C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B11C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B12C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B12C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B13C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B13C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B14C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B14C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B15C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A11B15C1

/-! One lever used on the 4-bit adder at rest: the 288 runs with `a = 11`, joined. -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

theorem flipsA_11 (b : ℕ) (hb : b < 16) (c : Bool) (i : ℕ) (hi : i < 9) (n : ℕ) :
    Flips 11 b c i n := by
  interval_cases b <;> cases c
  exacts [
    flips_11_0_0 i hi n, flips_11_0_1 i hi n, flips_11_1_0 i hi n, flips_11_1_1 i hi n,
    flips_11_2_0 i hi n, flips_11_2_1 i hi n, flips_11_3_0 i hi n, flips_11_3_1 i hi n,
    flips_11_4_0 i hi n, flips_11_4_1 i hi n, flips_11_5_0 i hi n, flips_11_5_1 i hi n,
    flips_11_6_0 i hi n, flips_11_6_1 i hi n, flips_11_7_0 i hi n, flips_11_7_1 i hi n,
    flips_11_8_0 i hi n, flips_11_8_1 i hi n, flips_11_9_0 i hi n, flips_11_9_1 i hi n,
    flips_11_10_0 i hi n, flips_11_10_1 i hi n, flips_11_11_0 i hi n, flips_11_11_1 i hi n,
    flips_11_12_0 i hi n, flips_11_12_1 i hi n, flips_11_13_0 i hi n, flips_11_13_1 i hi n,
    flips_11_14_0 i hi n, flips_11_14_1 i hi n, flips_11_15_0 i hi n, flips_11_15_1 i hi n]

assert_standard_axioms flipsA_11

end Redstone.Exhaustive.FourBitAdder
