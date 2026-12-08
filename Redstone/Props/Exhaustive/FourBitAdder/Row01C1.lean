import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! The 4-bit adder from rest: the sixteen inputs with `a = 1` and carry in `1` (`row_1_1`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

adder_row 1 1

end Redstone.Exhaustive.FourBitAdder
