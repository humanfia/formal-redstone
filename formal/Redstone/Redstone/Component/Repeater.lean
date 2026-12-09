module

public import Redstone.Component.Diode

/-!
# Repeaters

**Not modelled yet** (wave 1, unit 3 of `formal/Redstone/DESIGN.md`): every reaction of these
blocks leaves the subset (`Behaviour.unmodelled`). The signatures below are fixed: `Dispatch`
and other components use them.
-/

@[expose] public section

namespace Redstone.Component.Repeater

/-- The behaviour of a repeater (`RepeaterBlock`). -/
def behaviour (s : Blocks.Repeater) : Behaviour := Behaviour.unmodelled (.repeater s)

end Redstone.Component.Repeater
