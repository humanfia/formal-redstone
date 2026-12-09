module

public import Redstone.Component.Diode

/-!
# Comparators

**Not modelled yet** (wave 1, unit 3 of `formal/Redstone/DESIGN.md`): every reaction of these
blocks leaves the subset (`Behaviour.unmodelled`). The signatures below are fixed: `Dispatch`
and other components use them.
-/

@[expose] public section

namespace Redstone.Component.Comparator

/-- The behaviour of a comparator (`ComparatorBlock`). -/
def behaviour (s : Blocks.Comparator) : Behaviour := Behaviour.unmodelled (.comparator s)

end Redstone.Component.Comparator
