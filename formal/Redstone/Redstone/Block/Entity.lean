module

public import Redstone.Block.Attrs

/-!
# Block entities

The two block entities of the subset: that of a `moving_piston` (`PistonMovingBlockEntity`) and
that of a comparator (`ComparatorBlockEntity`).

The progress of a moving block is counted in halves: the game's `progress` is a float that a
piston only ever sets to 0, 0.5 and 1 (it adds 0.5 per tick), on which float arithmetic is
exact. `lastTicked` is not kept: `Level.tickedBlockEntities` stands for it.
-/

@[expose] public section

namespace Redstone

namespace BlockEntities

/-- The data of a `minecraft:piston` block entity (`PistonMovingBlockEntity`). -/
structure Piston where
  /-- `movedState`: the block being moved; for a source piston, the head (extending) or the
  base (retracting). -/
  movedState : Block := .AIR
  /-- `direction`: the facing of the piston that moves the block. -/
  direction : Direction := .down
  /-- `extending`. -/
  extending : Bool := false
  /-- `isSourcePiston`: this is the piston's own head or base. -/
  isSourcePiston : Bool := false
  /-- `progress`, in halves: 0, 1 or 2 for 0, 0.5 and 1. -/
  progress : Nat := 0
  /-- `progressO`, in halves: `progress` before the last tick. This is the value that is
  saved. -/
  progressO : Nat := 0
  deriving DecidableEq, Repr

/-- The data of a `minecraft:comparator` block entity (`ComparatorBlockEntity`). -/
structure Comparator where
  /-- `output`: the signal of the comparator (saved as `OutputSignal`). -/
  output : Nat := 0
  deriving DecidableEq, Repr

end BlockEntities

/-- A block entity of the subset. -/
inductive BlockEntity
  | piston (d : BlockEntities.Piston)
  | comparator (d : BlockEntities.Comparator)
  deriving DecidableEq, Repr

namespace BlockEntity

/-- `EntityBlock.newBlockEntity`: the block entity a block gets when it is placed. A
`moving_piston` gets none (`MovingPistonBlock.newBlockEntity` is null): a piston creates its
block entity itself. -/
def new? : BlockId → Option BlockEntity
  | .comparator => some (.comparator {})
  | _ => none

/-- `BlockEntityType.isValid(state)`: the block entity is of the type the block `id` has. -/
def validFor (be : BlockEntity) (id : BlockId) : Bool :=
  match be, id with
  | .piston _, .moving_piston => true
  | .comparator _, .comparator => true
  | _, _ => false

/-- The registry name of the type, as a trace writes it. -/
def typeName : BlockEntity → String
  | .piston _ => "minecraft:piston"
  | .comparator _ => "minecraft:comparator"

/-- The block entity as it is saved: what a trace shows. A moving block saves `progressO` as
its `progress`, and loading sets both to it. -/
def saved : BlockEntity → BlockEntity
  | .piston d => .piston { d with progress := d.progressO }
  | be => be

end BlockEntity

end Redstone
