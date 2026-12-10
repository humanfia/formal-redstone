module

public import RedstoneCore.Mechanics.Tick

/-!
# Redstone torches

Java classes: `RedstoneTorchBlock`, `RedstoneWallTorchBlock` (with `BaseTorchBlock` and
`WallTorchBlock` for the rules of support).

A redstone torch stands on a block or hangs on the side of one. It is lit unless that block
gives it a signal, and it follows a change two game ticks later. While lit it gives a signal of
15 to its neighbours, except to the block it is attached to, and strong power to the block
above it.

The block of redstone (`PoweredBlock`) is in `RedstoneCore.Component.Simple`.

## Burn-out

The game keeps a list of recent toggles (`RECENT_TOGGLES`): every time a torch is switched off
by its tick, its position is added with the current game time. A torch burns out when, after
being switched off, the list holds eight toggles at its position that are at most 60 game ticks
old: it stays off, and a tick is scheduled for whatever block is at its position 160 game ticks
later. Until the toggles have aged, its ticks do not light it again.

The list is the field `Level.recentTorchToggles`, which stores the *age* of each toggle
(`gameTime - when`) instead of its game time. The game drops toggles older than 60 game ticks
from the front of the list at the start of every torch tick; the model drops them at the start of
every game tick (`Level.advanceClock`). Toggles are only added by torch ticks, in order of game
time, so the old toggles are always a prefix of the list, and the two agree on every list a
torch tick looks at. Counting the toggles (`isToggledTooFrequently`) is exact.

## What is left out (each of these leaves the subset)

* Burn-out itself: as soon as a torch has eight recent toggles at its position, when it would
  burn out or when a burnt-out torch would stay off, the model leaves the subset. Burn-out clocks
  are not part of the subset. Fewer than eight toggles are modelled exactly.
* Whether a torch survives on a moving block: the faces of a moving block are not modelled
  (`Level.supportAttrs?`).

Not reached by anything modelled, and so simply omitted: `levelEvent(1502)` on burn-out (sound
and smoke), `animateTick` (particles), and `getStateForPlacement`, `rotate` and `mirror`.
-/

@[expose] public section

namespace Redstone.Component.Torch

/-- `RECENT_TOGGLE_TIMER`: how long, in game ticks, a toggle stays on the burn-out list. -/
def recentToggleTimer : Nat := 60

/-- `MAX_RECENT_TOGGLES`: the number of toggles on the list at which a torch burns out. -/
def maxRecentToggles : Nat := 8

/-- `TOGGLE_DELAY`: the delay with which a torch follows its input. -/
def toggleDelay : Nat := 2

/-- The two kinds of redstone torch, with their state. The methods of `RedstoneTorchBlock`
are written once for both; the wall torch overrides some of them. -/
inductive Kind
  /-- `RedstoneTorchBlock`: the torch standing on a block. -/
  | floor (s : Blocks.RedstoneTorch)
  /-- `RedstoneWallTorchBlock`: the torch on the side of a block. -/
  | wall (s : Blocks.RedstoneWallTorch)
  deriving DecidableEq, Repr

namespace Kind

/-- The block state. -/
def toBlock : Kind → Block
  | floor s => .redstoneTorch s
  | wall s => .redstoneWallTorch s

/-- The block (`this` in the game's code). -/
def id (k : Kind) : BlockId := k.toBlock.id

/-- `state.getValue(LIT)`. -/
def lit : Kind → Bool
  | floor s => s.lit
  | wall s => s.lit

/-- `state.setValue(LIT, lit)`. -/
def setLit (lit : Bool) : Kind → Kind
  | floor s => floor { s with lit }
  | wall s => wall { s with lit }

/-- The direction from the torch to the block it is attached to: down for the floor torch,
`FACING.getOpposite()` for the wall torch. -/
def attachment : Kind → Direction
  | floor _ => .down
  | wall s => s.facing.toDirection.opposite

end Kind

/-- `canSurvive`. For the floor torch (`BaseTorchBlock`) the block below must support the
centre of its top face (`Block.canSupportCenter`); for the wall torch
(`WallTorchBlock.canSurvive`) the face it hangs on must be sturdy. No answer when the block it
is attached to is a moving block. -/
def canSurvive (k : Kind) (l : Level) (p : Pos) : Option Bool := do
  let d := k.attachment
  let a ← l.supportAttrs? (p.step d)
  return match k with
    | .floor _ => a.isFaceSturdyCenter d.opposite
    | .wall _ => a.isFaceSturdy d.opposite

/-- `updateShape` (`BaseTorchBlock` and `WallTorchBlock`): the torch breaks when the block it
is attached to no longer supports it. -/
def updateShape (k : Kind) (p : Pos) (d : Direction) : M Block := do
  if d = k.attachment then
    let some ok := canSurvive k (← get) p | outOfSubset
    if !ok then return .AIR
  return k.toBlock

/-- The signal of a lit torch, whatever the direction. -/
def ownSignal (k : Kind) : Nat := if k.lit then 15 else 0

/-- `getSignal`: the torch gives its signal to every neighbour but the block it is attached
to. `d` points from the neighbour to the torch. -/
def signal (k : Kind) (d : Direction) : Nat := if d ≠ k.attachment.opposite then ownSignal k else 0

/-- `getDirectSignal`: strong power for the block above only. -/
def directSignal (k : Kind) (d : Direction) : Nat := if d = .down then signal k d else 0

/-- `RedstoneTorchBlock.hasNeighborSignal(level, pos, state)` (overridden by the wall torch):
the block the torch is attached to gives it a signal. Unlike `Level.hasNeighborSignal`, the
other five neighbours do not count. -/
def hasNeighborSignal (k : Kind) (p : Pos) : M Bool :=
  Level.hasSignal (p.step k.attachment) k.attachment

/-- `notifyNeighbors`: neighbour updates around each of the six neighbours of the torch. -/
def notifyNeighbors (k : Kind) (p : Pos) : M Unit :=
  Direction.values.forM fun d => Level.updateNeighborsAt (p.step d) k.id

/-- The number of recent toggles at `p` (the loop of `isToggledTooFrequently`, without its early
exit at eight). -/
def recentToggleCount (l : Level) (p : Pos) : Nat :=
  (l.recentTorchToggles.filter (·.1 == p)).length

/-- `isToggledTooFrequently(level, pos, add)`: with `add`, puts a toggle of the torch at `p`
on the burn-out list, with age zero; then tells whether the list holds at least eight toggles at
`p`. -/
def isToggledTooFrequently (p : Pos) (add : Bool) : M Bool := do
  if add then
    modify fun l => { l with recentTorchToggles := l.recentTorchToggles ++ [(p, 0)] }
  return recentToggleCount (← get) p ≥ maxRecentToggles

/-- The loop at the start of `tick`: drops from the front of the burn-out list the toggles
older than 60 game ticks (`gameTime - when > 60`). It stops at the first one that is recent
enough. Since `Level.advanceClock` already forgets such toggles, this changes nothing on the
levels the model reaches; it is kept to follow the game. -/
def dropOldToggles : M Unit :=
  modify fun l => { l with
    recentTorchToggles := l.recentTorchToggles.dropWhile (·.2 > recentToggleTimer) }

/-- `tick`: the torch takes the state its input asks for. A torch switched off for the eighth
time within 60 game ticks would burn out (and schedule a tick 160 game ticks later); a
burnt-out torch would stay off. Both leave the subset. -/
def tick (k : Kind) (p : Pos) : M Unit := do
  let neighborSignal ← hasNeighborSignal k p
  dropOldToggles
  if k.lit then
    if neighborSignal then
      discard <| Level.setBlock p (k.setLit false).toBlock
      -- Burn-out: `levelEvent(1502)` and `scheduleTick(pos, ..., RESTART_DELAY)`.
      if ← isToggledTooFrequently p true then outOfSubset
  else if !neighborSignal then
    -- A burnt-out torch stays off.
    if ← isToggledTooFrequently p false then outOfSubset
    discard <| Level.setBlock p (k.setLit true).toBlock

/-- `neighborChanged`: when the state does not fit the input, a tick is scheduled, unless one
is about to run in this game tick. -/
def neighborChanged (k : Kind) (p : Pos) : M Unit := do
  if k.lit == (← hasNeighborSignal k p) && !(← get).willTickThisTick p k.id then
    Level.scheduleTick p k.id toggleDelay

/-- The behaviour of a redstone torch of either kind. -/
def torch (k : Kind) : Behaviour :=
  { Behaviour.inert k.toBlock with
    signal := fun _ _ d => signal k d
    ownSignal := fun _ _ => ownSignal k
    directSignal := fun _ _ d => directSignal k d
    canSurvive := canSurvive k
    onPlace := fun p _ _ => notifyNeighbors k p
    affectNeighborsAfterRemoval := fun p moved => do
      if !moved then notifyNeighbors k p
    updateShape := fun p d _ _ => updateShape k p d
    tick := tick k
    neighborChanged := fun p _ _ => neighborChanged k p }

/-- The behaviour of `redstone_torch` (`RedstoneTorchBlock`) and `redstone_wall_torch`
(`RedstoneWallTorchBlock`). -/
def behaviour (self : Block) : Behaviour :=
  match self with
  | .redstoneTorch s => torch (.floor s)
  | .redstoneWallTorch s => torch (.wall s)
  | _ => Behaviour.unmodelled self

end Redstone.Component.Torch
