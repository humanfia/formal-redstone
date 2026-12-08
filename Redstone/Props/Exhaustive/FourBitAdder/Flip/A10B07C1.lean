import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! One lever used on the 4-bit adder at rest with the input `10 + 7` and carry in `1`: the nine
levers (`flips_10_7_1`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

flip_row 10 7 1

end Redstone.Exhaustive.FourBitAdder
