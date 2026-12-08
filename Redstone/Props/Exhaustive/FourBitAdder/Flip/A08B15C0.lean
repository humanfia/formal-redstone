import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! One lever used on the 4-bit adder at rest with the input `8 + 15` and carry in `0`: the nine
levers (`flips_8_15_0`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

flip_row 8 15 0

end Redstone.Exhaustive.FourBitAdder
