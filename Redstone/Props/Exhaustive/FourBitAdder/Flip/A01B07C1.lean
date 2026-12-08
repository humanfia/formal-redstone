import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! One lever used on the 4-bit adder at rest with the input `1 + 7` and carry in `1`: the nine
levers (`flips_1_7_1`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

flip_row 1 7 1

end Redstone.Exhaustive.FourBitAdder
