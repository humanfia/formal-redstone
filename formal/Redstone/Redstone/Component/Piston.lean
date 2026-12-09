module

public import Redstone.Mechanics.PistonMotion

/-!
# Pistons

**Not modelled yet** (wave 1, unit 5 of `formal/Redstone/DESIGN.md`): every reaction of these
blocks leaves the subset (`Behaviour.unmodelled`). The signatures below are fixed: `Dispatch`
and other components use them.
-/

@[expose] public section

namespace Redstone.Component.Piston

/-- `PistonBaseBlock.checkIfExtend`: the piston looks at the signal it receives and queues the
block event to extend or retract. `PistonBaseBlock.setPlacedBy` calls it when a player places a
piston (`Redstone.Component.Place`). -/
def checkIfExtend (_id : Blocks.PistonBase.Id) (_s : Blocks.PistonBase) (_p : Pos) : M Unit :=
  outOfSubset

/-- The behaviour of `piston`, `sticky_piston` (`PistonBaseBlock`), `piston_head`
(`PistonHeadBlock`) and `moving_piston` (`MovingPistonBlock`, with its block entity
`PistonMovingBlockEntity`). -/
def behaviour (self : Block) : Behaviour := Behaviour.unmodelled self

end Redstone.Component.Piston
