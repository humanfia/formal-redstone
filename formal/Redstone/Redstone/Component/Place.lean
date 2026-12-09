module

public import Redstone.Mechanics.PlaceAction
public import Redstone.Component.Piston

/-!
# Placing and breaking blocks as a survival player

**Not modelled yet** (wave 1, unit 6 of `formal/Redstone/DESIGN.md`): placing and breaking leave
the subset. The signatures below are fixed: `Redstone.Mechanics.Input` uses them.

To come: `BlockItem.useOn` / `BlockItem.place` with `BlockPlaceContext` (which cell is placed
into, `getStateForPlacement` of every block of the palette, `canSurvive`, `setBlock` with flags
11, `setPlacedBy`), and `ServerPlayerGameMode.destroyBlock` (`playerWillDestroy`, `removeBlock`,
`playerDestroy` with its drops, `destroy`).
-/

@[expose] public section

namespace Redstone.Component.Place

/-- A survival player places a block. Returns whether a block was placed. -/
def place (_a : PlaceAction) : M Bool := outOfSubset

/-- A survival player breaks the block at `p` (`ServerPlayerGameMode.destroyBlock`). Returns
whether a block was broken. -/
def playerBreak (_p : Pos) : M Bool := outOfSubset

end Redstone.Component.Place
