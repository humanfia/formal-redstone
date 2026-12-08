import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B00C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B00C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B01C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B01C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B02C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B02C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B03C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B03C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B04C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B04C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B05C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B05C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B06C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B06C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B07C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B07C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B08C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B08C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B09C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B09C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B10C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B10C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B11C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B11C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B12C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B12C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B13C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B13C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B14C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B14C1
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B15C0
import Redstone.Props.Exhaustive.FourBitAdder.Flip.A12B15C1

/-! One lever used on the 4-bit adder at rest: the 288 runs with `a = 12`, joined. -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

theorem flipsA_12 (b : ℕ) (hb : b < 16) (c : Bool) (i : ℕ) (hi : i < 9) (n : ℕ) :
    Flips 12 b c i n := by
  interval_cases b <;> cases c
  exacts [
    flips_12_0_0 i hi n, flips_12_0_1 i hi n, flips_12_1_0 i hi n, flips_12_1_1 i hi n,
    flips_12_2_0 i hi n, flips_12_2_1 i hi n, flips_12_3_0 i hi n, flips_12_3_1 i hi n,
    flips_12_4_0 i hi n, flips_12_4_1 i hi n, flips_12_5_0 i hi n, flips_12_5_1 i hi n,
    flips_12_6_0 i hi n, flips_12_6_1 i hi n, flips_12_7_0 i hi n, flips_12_7_1 i hi n,
    flips_12_8_0 i hi n, flips_12_8_1 i hi n, flips_12_9_0 i hi n, flips_12_9_1 i hi n,
    flips_12_10_0 i hi n, flips_12_10_1 i hi n, flips_12_11_0 i hi n, flips_12_11_1 i hi n,
    flips_12_12_0 i hi n, flips_12_12_1 i hi n, flips_12_13_0 i hi n, flips_12_13_1 i hi n,
    flips_12_14_0 i hi n, flips_12_14_1 i hi n, flips_12_15_0 i hi n, flips_12_15_1 i hi n]

assert_standard_axioms flipsA_12

end Redstone.Exhaustive.FourBitAdder
