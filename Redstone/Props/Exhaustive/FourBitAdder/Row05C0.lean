import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! The 4-bit adder from rest: the sixteen inputs with `a = 5` and carry in `0` (`row_5_0`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

adder_row 5 0

end Redstone.Exhaustive.FourBitAdder
