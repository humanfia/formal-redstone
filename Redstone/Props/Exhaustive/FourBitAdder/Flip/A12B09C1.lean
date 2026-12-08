import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! One lever used on the 4-bit adder at rest with the input `12 + 9` and carry in `1`: the nine
levers (`flips_12_9_1`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

flip_row 12 9 1

end Redstone.Exhaustive.FourBitAdder
