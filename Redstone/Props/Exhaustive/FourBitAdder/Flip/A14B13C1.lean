import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! One lever used on the 4-bit adder at rest with the input `14 + 13` and carry in `1`: the nine
levers (`flips_14_13_1`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

flip_row 14 13 1

end Redstone.Exhaustive.FourBitAdder
