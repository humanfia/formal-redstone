import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! One lever used on the 4-bit adder at rest with the input `11 + 10` and carry in `1`: the nine
levers (`flips_11_10_1`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

flip_row 11 10 1

end Redstone.Exhaustive.FourBitAdder
