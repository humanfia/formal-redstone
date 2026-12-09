module

public import Redstone.Mechanics.Tick

/-!
# Observers

**Not modelled yet** (wave 1, unit 4 of `formal/Redstone/DESIGN.md`): every reaction of these
blocks leaves the subset (`Behaviour.unmodelled`). The signatures below are fixed: `Dispatch`
and other components use them.
-/

@[expose] public section

namespace Redstone.Component.Observer

/-- The behaviour of an observer (`ObserverBlock`). -/
def behaviour (s : Blocks.Observer) : Behaviour := Behaviour.unmodelled (.observer s)

end Redstone.Component.Observer
