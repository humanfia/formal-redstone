import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! One lever used on the 4-bit adder at rest with the input `2 + 7` and carry in `0`: the nine
levers (`flips_2_7_0`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

flip_row 2 7 0

end Redstone.Exhaustive.FourBitAdder
