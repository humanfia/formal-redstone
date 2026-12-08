import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! The 4-bit adder from rest: the sixteen inputs with `a = 3` and carry in `0` (`row_3_0`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

adder_row 3 0

end Redstone.Exhaustive.FourBitAdder
