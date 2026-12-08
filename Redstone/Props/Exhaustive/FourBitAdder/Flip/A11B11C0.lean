import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! One lever used on the 4-bit adder at rest with the input `11 + 11` and carry in `0`: the nine
levers (`flips_11_11_0`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

flip_row 11 11 0

end Redstone.Exhaustive.FourBitAdder
