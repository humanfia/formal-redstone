import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! One lever used on the 4-bit adder at rest with the input `10 + 9` and carry in `0`: the nine
levers (`flips_10_9_0`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

flip_row 10 9 0

end Redstone.Exhaustive.FourBitAdder
