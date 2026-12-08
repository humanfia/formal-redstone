import Redstone.Props.Exhaustive.FourBitAdder.Case

/-! The 4-bit adder from rest: the sixteen inputs with `a = 15` and carry in `0` (`row_15_0`). -/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

adder_row 15 0

end Redstone.Exhaustive.FourBitAdder
