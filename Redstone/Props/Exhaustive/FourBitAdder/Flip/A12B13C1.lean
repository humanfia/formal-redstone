import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! One lever used on the 4-bit adder at rest with the input `12 + 13` and carry in `1`: the nine
levers (`flips_12_13_1`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

flip_row 12 13 1

end Redstone.Exhaustive.FourBitAdder
