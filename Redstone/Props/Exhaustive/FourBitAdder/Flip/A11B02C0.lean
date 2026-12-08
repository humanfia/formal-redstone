import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! One lever used on the 4-bit adder at rest with the input `11 + 2` and carry in `0`: the nine
levers (`flips_11_2_0`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

flip_row 11 2 0

end Redstone.Exhaustive.FourBitAdder
