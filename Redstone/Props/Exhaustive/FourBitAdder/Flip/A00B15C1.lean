import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! One lever used on the 4-bit adder at rest with the input `0 + 15` and carry in `1`: the nine
levers (`flips_0_15_1`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

flip_row 0 15 1

end Redstone.Exhaustive.FourBitAdder
