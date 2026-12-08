import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B00C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B00C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B01C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B01C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B02C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B02C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B03C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B03C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B04C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B04C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B05C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B05C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B06C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B06C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B07C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B07C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B08C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B08C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B09C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B09C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B10C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B10C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B11C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B11C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B12C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B12C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B13C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B13C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B14C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B14C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B15C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A00B15C1

/-! One lever used on the 4-bit adder at rest: the 288 runs with `a = 0`, joined. -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

theorem flipsA_0 (b : ℕ) (hb : b < 16) (c : Bool) (i : ℕ) (hi : i < 9) (n : ℕ) :
    Flips 0 b c i n := by
  interval_cases b <;> cases c
  exacts [
    flips_0_0_0 i hi n, flips_0_0_1 i hi n, flips_0_1_0 i hi n, flips_0_1_1 i hi n,
    flips_0_2_0 i hi n, flips_0_2_1 i hi n, flips_0_3_0 i hi n, flips_0_3_1 i hi n,
    flips_0_4_0 i hi n, flips_0_4_1 i hi n, flips_0_5_0 i hi n, flips_0_5_1 i hi n,
    flips_0_6_0 i hi n, flips_0_6_1 i hi n, flips_0_7_0 i hi n, flips_0_7_1 i hi n,
    flips_0_8_0 i hi n, flips_0_8_1 i hi n, flips_0_9_0 i hi n, flips_0_9_1 i hi n,
    flips_0_10_0 i hi n, flips_0_10_1 i hi n, flips_0_11_0 i hi n, flips_0_11_1 i hi n,
    flips_0_12_0 i hi n, flips_0_12_1 i hi n, flips_0_13_0 i hi n, flips_0_13_1 i hi n,
    flips_0_14_0 i hi n, flips_0_14_1 i hi n, flips_0_15_0 i hi n, flips_0_15_1 i hi n]

assert_standard_axioms flipsA_0

end Redstone.Exhaustive.FourBitAdder
