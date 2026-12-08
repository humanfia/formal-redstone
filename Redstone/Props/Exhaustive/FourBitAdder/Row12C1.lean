import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! The 4-bit adder from rest: the sixteen inputs with `a = 12` and carry in `1` (`row_12_1`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

adder_row 12 1

end Redstone.Exhaustive.FourBitAdder
