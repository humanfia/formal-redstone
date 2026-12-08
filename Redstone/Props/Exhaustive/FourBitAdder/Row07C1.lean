import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! The 4-bit adder from rest: the sixteen inputs with `a = 7` and carry in `1` (`row_7_1`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

adder_row 7 1

end Redstone.Exhaustive.FourBitAdder
