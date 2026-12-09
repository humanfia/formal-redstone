module

public import Redstone.Mechanics.Tick

/-!
# Redstone torches

**Not modelled yet** (wave 1, unit 2 of `formal/Redstone/DESIGN.md`): every reaction of these
blocks leaves the subset (`Behaviour.unmodelled`). The signatures below are fixed: `Dispatch`
and other components use them.
-/

@[expose] public section

namespace Redstone.Component.Torch

/-- The behaviour of `redstone_torch` (`RedstoneTorchBlock`) and `redstone_wall_torch`
(`RedstoneWallTorchBlock`). -/
def behaviour (self : Block) : Behaviour := Behaviour.unmodelled self

end Redstone.Component.Torch
