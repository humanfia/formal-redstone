import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! One lever used on the 4-bit adder at rest with the input `1 + 3` and carry in `0`: the nine
levers (`flips_1_3_0`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

flip_row 1 3 0

end Redstone.Exhaustive.FourBitAdder
