import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! One lever used on the 4-bit adder at rest with the input `6 + 5` and carry in `0`: the nine
levers (`flips_6_5_0`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

flip_row 6 5 0

end Redstone.Exhaustive.FourBitAdder
