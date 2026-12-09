module

public import Redstone.Mechanics.PlaceAction
public import Redstone.Mechanics.Power
public import Redstone.Component.Piston
public import Redstone.Component.Dust
public import Redstone.Component.Repeater
public import Redstone.Component.Comparator

/-!
# Placing and breaking blocks as a survival player

Java classes: `ServerPlayerGameMode` (`useItemOn`, `destroyBlock`), `BlockItem`,
`StandingAndWallBlockItem`, `BlockPlaceContext`, and the `getStateForPlacement` of every block
of the palette (`SlabBlock`, `GlazedTerracottaBlock`, `RedStoneWireBlock`, `WallTorchBlock`,
`RedstoneWallTorchBlock`, `DiodeBlock`, `RepeaterBlock`, `ObserverBlock`, `PistonBaseBlock`,
`FaceAttachedHorizontalDirectionalBlock`, `RedstoneLampBlock`).

## Placing

`place` follows `ServerPlayerGameMode.useItemOn` for a survival player who holds the item of
`PlaceAction.item` in the main hand:

1. Unless the player sneaks, the clicked block is used first (`useItemOn`, which no block of the
   palette overrides, then `useWithoutItem`): a lever is pulled, a button pressed, and so on. If
   the block reacts, nothing is placed.
2. `BlockItem.useOn` → `BlockItem.place` with a `BlockPlaceContext`: the block goes into the
   clicked cell if that can be replaced (`replaceClicked`: air, or a slab that a slab completes),
   and otherwise into the neighbour on the clicked face, which must be replaceable.
3. `getStateForPlacement` of the block, then `canSurvive` (`BlockItem.canPlace`). The redstone
   torch is a `StandingAndWallBlockItem`, which tries the directions the player looks in.
4. `level.setBlock(pos, state, 11)`.
5. If the block is still there: the block entity's `setChanged` (`updateBlockEntityComponents`,
   which tells comparators reading the block), then `setPlacedBy`: a piston checks whether to
   extend (`PistonBaseBlock.checkIfExtend`), and a repeater or comparator that should be on
   schedules a tick in one game tick (`DiodeBlock.setPlacedBy`).

## Breaking

`playerBreak` follows `ServerPlayerGameMode.destroyBlock` for a survival player:
`playerWillDestroy`, which does nothing in the subset for a survival player (a piston head only
breaks its base for a creative player; particles and game events are not modelled),
`level.removeBlock(pos, false)`, `Block.destroy` (nothing for the palette), and `playerDestroy`,
whose only effect in the subset is the drop (`Level.dropResources`, which honours `DropMode`).

## Assumptions about the action

These are part of what a `PlaceAction` or a break means; the model does not check them:

* the player is in survival, may build, is within reach, there is no spawn protection, and the
  hit location is on the clicked block (the checks of `ServerGamePacketListenerImpl`);
* the player holds the item in the main hand and nothing in the off hand, and the item is not on
  cooldown;
* the player does not stand in the cell the block goes into (`Level.isUnobstructed`; the player
  is the only entity in the subset);
* for breaking, the player's main hand item can destroy the block. Whether it is the right tool
  for drops is not looked at: a drop is assumed, which under `DropMode.forbid` leaves the subset
  and under `DropMode.ignore` changes nothing.

## What is left out (each of these leaves the subset)

* A look order that a player cannot have (`PlaceAction.Valid`): the game's
  `getNearestLookingDirections` assumes all six directions.
* A clicked block outside the build region.
* The items of `air`, `piston_head` and `moving_piston` (which have none: the hand would be
  empty), and `redstone_wall_torch` as an item: these are not the items of the palette.
* Breaking a block that cannot be broken (`moving_piston`).
-/

@[expose] public section

namespace Redstone.Component.Place

/-- A `BlockPlaceContext`: the action, whether the clicked block is replaced, and the cell the
block goes into (`getClickedPos`). -/
structure Context where
  action : PlaceAction
  /-- `replacingClickedOnBlock()`. -/
  replaceClicked : Bool
  /-- `getClickedPos()`: the clicked block if it is replaced, otherwise its neighbour on the
  clicked face. -/
  pos : Pos

namespace Context

/-- `BlockPlaceContext.getNearestLookingDirections()`: the directions the player looks in, with
the direction into the clicked face moved to the front unless the clicked block is replaced. -/
def lookingDirections (c : Context) : List Direction :=
  if c.replaceClicked then c.action.look
  else
    let f := c.action.face.opposite
    f :: c.action.look.erase f

/-- `getHorizontalDirection()`. -/
def horizontalDirection (c : Context) : HorizontalDirection := c.action.horizontalFacing

/-- `getNearestLookingDirection()`: the first of the directions the player looks in, *not*
reordered by the clicked face. -/
def nearestLookingDirection (c : Context) : Direction := c.action.nearestLookingDirection

end Context

/-- `BlockState.canBeReplaced(BlockPlaceContext)` of the state `b`, for a player holding the item
of `item`, with `replacing` the value of `replacingClickedOnBlock()` at the time of the call.

`BlockBehaviour.canBeReplaced` is `replaceable && !itemInHand.is(asItem())`; in the palette only
air is replaceable, and the item is never air. `SlabBlock.canBeReplaced` lets a slab be completed
by a slab: from any side when the slab is not the clicked block, and otherwise only from the
face that the missing half lies behind. -/
def canBeReplaced (item : BlockId) (a : PlaceAction) (replacing : Bool) : Block → Bool
  | .slab s =>
    item == .stone_slab && s.type != .double &&
      (!replacing ||
        match s.type with
        | .bottom => a.face == .up || (a.upperHalf && decide a.face.IsHorizontal)
        | _ => a.face == .down || (!a.upperHalf && decide a.face.IsHorizontal))
  | b => b.attrs.replaceable

/-- The `BlockPlaceContext` of an action, or `none` when the block cannot go anywhere
(`BlockPlaceContext.canPlace()` is false). The constructor sets `replaceClicked` to true before
it asks the clicked block, so the clicked block is asked with `replacing = true`. -/
def context (a : PlaceAction) : M (Option Context) := do
  let replaceClicked := canBeReplaced a.item a true (← Level.getBlock a.clicked)
  let pos := if replaceClicked then a.clicked else a.clicked.step a.face
  if !replaceClicked && !canBeReplaced a.item a false (← Level.getBlock pos) then return none
  return some ⟨a, replaceClicked, pos⟩

/-- The first of the states that can survive at `p`. -/
def firstSurviving (p : Pos) : List Block → M (Option Block)
  | [] => return none
  | s :: ss => do
    if ← Level.canSurvive s p then return some s
    firstSurviving p ss

/-! ### States for placement -/

/-- `shouldTurnOn` of a diode just placed (`DiodeBlock.setPlacedBy`): `DiodeBlock.shouldTurnOn`
for a repeater (a signal at its back) and `ComparatorBlock.shouldTurnOn` for a comparator. Other
blocks: `false`. -/
def diodeShouldTurnOn (p : Pos) : Block → M Bool
  | .repeater s => return (← Diode.getInputSignal s.facing.toDirection p) > 0
  | .comparator s => Comparator.shouldTurnOn s p
  | _ => return false

/-- `FaceAttachedHorizontalDirectionalBlock.getStateForPlacement` for a lever or a button, given
the state with a face and a facing: the first of the directions the player looks in for which
the block can hang there. -/
def attachedStateForPlacement (c : Context) (mk : AttachFace → HorizontalDirection → Block) :
    M (Option Block) :=
  firstSurviving c.pos <| c.lookingDirections.map fun d =>
    match d, HorizontalDirection.ofDirection? d with
    | .up, _ => mk .ceiling c.horizontalDirection
    | .down, _ => mk .floor c.horizontalDirection
    | _, some h => mk .wall h.opposite
    | _, none => mk .floor c.horizontalDirection -- not reached: `d` is horizontal

/-- `getStateForPlacement` of the block of `item` for a `BlockItem` (not for the torch). `none`
is Java's `null`. -/
def stateForPlacement (c : Context) : BlockId → M (Option Block)
  | .stone_slab => do
    let cur ← Level.getBlock c.pos
    if cur.is .stone_slab then return some (.slab ⟨.double⟩)
    -- `clickLocation.y - pos.getY() > 0.5`: for a horizontal face `pos` lies at the height of
    -- the clicked block, and for a vertical face the height is not looked at
    let top := c.action.face == .down || (c.action.face != .up && c.action.upperHalf)
    return some (.slab ⟨if top then .top else .bottom⟩)
  | .white_glazed_terracotta => return some (.glazedTerracotta ⟨c.horizontalDirection.opposite⟩)
  | .redstone_wire => return some (.redstoneWire (← Component.Dust.stateForPlacement c.pos))
  | .repeater => do
    let facing := c.horizontalDirection.opposite
    let s : Blocks.Repeater := ⟨0, facing, false, false⟩
    return some (.repeater { s with locked := ← Repeater.isLocked s c.pos })
  | .comparator => return some (.comparator ⟨c.horizontalDirection.opposite, .compare, false⟩)
  | .observer => return some (.observer ⟨c.nearestLookingDirection, false⟩)
  | .piston => return some (.pistonBase .piston ⟨false, c.nearestLookingDirection.opposite⟩)
  | .sticky_piston =>
    return some (.pistonBase .sticky_piston ⟨false, c.nearestLookingDirection.opposite⟩)
  | .lever => attachedStateForPlacement c fun face facing => .lever ⟨face, facing, false⟩
  | .stone_button =>
    attachedStateForPlacement c fun face facing => .button .stone_button ⟨face, facing, false⟩
  | .oak_button =>
    attachedStateForPlacement c fun face facing => .button .oak_button ⟨face, facing, false⟩
  | .redstone_lamp => return some (.redstoneLamp ⟨← Level.hasNeighborSignal c.pos⟩)
  | id => return some (Block.default id)

/-- `StandingAndWallBlockItem.getPlacementState` for the redstone torch: the wall torch's state
(`RedstoneWallTorchBlock.getStateForPlacement`, which takes the facing of
`WallTorchBlock.getStateForPlacement`: the first horizontal direction the player looks in, turned
around, at which a wall torch survives) is computed first; then the directions the player looks
in are tried in order, skipping `up`: `down` stands for the floor torch, the others for the wall
torch, and the first state that survives is placed. -/
def torchPlacementState (c : Context) : M (Option Block) := do
  let wall ← firstSurviving c.pos <| c.lookingDirections.filterMap fun d =>
    (HorizontalDirection.ofDirection? d).map fun h => .redstoneWallTorch ⟨h.opposite, true⟩
  firstSurviving c.pos <| c.lookingDirections.filterMap fun d =>
    match d with
    | .up => none
    | .down => some (.redstoneTorch ⟨true⟩)
    | _ => wall

/-- `BlockItem.getPlacementState`: the state for placement, if it can survive
(`BlockItem.canPlace`; there are no entities in the way). -/
def placementState (c : Context) (item : BlockId) : M (Option Block) := do
  if item == .redstone_torch then return ← torchPlacementState c
  let some s ← stateForPlacement c item | return none
  if ← Level.canSurvive s c.pos then return some s
  return none

/-- `BlockItem.place`, after `BlockItem.useOn`. Returns whether a block was placed. -/
def blockItemPlace (a : PlaceAction) : M Bool := do
  let some c ← context a | return false
  -- `Level.setBlock` refuses a cell outside the build height; nothing read before it changes
  -- the world
  if c.pos.y < minY || c.pos.y > maxY then return false
  let some state ← placementState c a.item | return false
  if !(← Level.setBlock c.pos state 11) then return false
  let placed ← Level.getBlock c.pos
  if placed.is state.id then
    -- `updateBlockEntityComponents`: `blockEntity.setChanged()`
    if (← Level.getBlockEntity c.pos).isSome && !placed.isAir then
      Level.updateNeighbourForOutputSignal c.pos placed.id
    -- `setPlacedBy`
    match placed with
    | .pistonBase id s => Piston.checkIfExtend id s c.pos
    | .repeater _ | .comparator _ =>
      if ← diodeShouldTurnOn c.pos placed then Level.scheduleTick c.pos placed.id 1
    | _ => pure ()
  return true

/-- A survival player places a block (`ServerPlayerGameMode.useItemOn` with the item in hand).
Returns whether a block was placed. -/
def place (a : PlaceAction) : M Bool := do
  if !decide a.Valid then outOfSubset
  if !inBuildRegion a.clicked then outOfSubset
  match a.item with
  | .air | .piston_head | .moving_piston | .redstone_wall_torch => outOfSubset
  | _ => pure ()
  -- `suppressUsingBlock` is `isSecondaryUseActive() && haveSomethingInOurHands`
  if !a.secondaryUse then
    if ← Level.useWithoutItem a.clicked a.face then return false
  blockItemPlace a

/-- A survival player breaks the block at `p` (`ServerPlayerGameMode.destroyBlock`). Returns
whether a block was broken. -/
def playerBreak (p : Pos) : M Bool := do
  let state ← Level.getBlock p
  if state.isAir then return false
  if state.attrs.unbreakable then outOfSubset
  -- `level.getBlockEntity(pos)`, which creates a missing block entity
  discard <| Level.getBlockEntity p
  -- `playerWillDestroy` does nothing in the subset for a survival player
  let changed ← Level.removeBlock p false
  -- `destroy` does nothing for the palette; `playerDestroy` drops the block's loot
  if changed then Level.dropResources state p
  return changed

end Redstone.Component.Place
