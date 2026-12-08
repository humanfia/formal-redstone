import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B00C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B00C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B01C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B01C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B02C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B02C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B03C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B03C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B04C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B04C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B05C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B05C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B06C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B06C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B07C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B07C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B08C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B08C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B09C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B09C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B10C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B10C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B11C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B11C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B12C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B12C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B13C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B13C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B14C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B14C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B15C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A15B15C1

/-! One lever used on the 4-bit adder at rest: the 288 runs with `a = 15`, joined. -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

theorem flipsA_15 (b : ℕ) (hb : b < 16) (c : Bool) (i : ℕ) (hi : i < 9) (n : ℕ) :
    Flips 15 b c i n := by
  interval_cases b <;> cases c
  exacts [
    flips_15_0_0 i hi n, flips_15_0_1 i hi n, flips_15_1_0 i hi n, flips_15_1_1 i hi n,
    flips_15_2_0 i hi n, flips_15_2_1 i hi n, flips_15_3_0 i hi n, flips_15_3_1 i hi n,
    flips_15_4_0 i hi n, flips_15_4_1 i hi n, flips_15_5_0 i hi n, flips_15_5_1 i hi n,
    flips_15_6_0 i hi n, flips_15_6_1 i hi n, flips_15_7_0 i hi n, flips_15_7_1 i hi n,
    flips_15_8_0 i hi n, flips_15_8_1 i hi n, flips_15_9_0 i hi n, flips_15_9_1 i hi n,
    flips_15_10_0 i hi n, flips_15_10_1 i hi n, flips_15_11_0 i hi n, flips_15_11_1 i hi n,
    flips_15_12_0 i hi n, flips_15_12_1 i hi n, flips_15_13_0 i hi n, flips_15_13_1 i hi n,
    flips_15_14_0 i hi n, flips_15_14_1 i hi n, flips_15_15_0 i hi n, flips_15_15_1 i hi n]

assert_standard_axioms flipsA_15

end Redstone.Exhaustive.FourBitAdder
