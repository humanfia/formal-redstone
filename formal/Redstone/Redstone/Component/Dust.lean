module

public import Redstone.Mechanics.Tick

/-!
# Redstone dust

**Not modelled yet** (wave 1, unit 1 of `formal/Redstone/DESIGN.md`): every reaction of these
blocks leaves the subset (`Behaviour.unmodelled`). The signatures below are fixed: `Dispatch`
and other components use them.
-/

@[expose] public section

namespace Redstone.Component.Dust

/-- The behaviour of redstone dust (`RedStoneWireBlock`). -/
def behaviour (s : Blocks.RedstoneWire) : Behaviour := Behaviour.unmodelled (.redstoneWire s)

end Redstone.Component.Dust
