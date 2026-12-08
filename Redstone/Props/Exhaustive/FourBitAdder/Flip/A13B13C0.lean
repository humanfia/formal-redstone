import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! One lever used on the 4-bit adder at rest with the input `13 + 13` and carry in `0`: the nine
levers (`flips_13_13_0`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

flip_row 13 13 0

end Redstone.Exhaustive.FourBitAdder
