module

public import RedstoneCore.Mechanics.Tick

/-!
# Diodes: what repeaters and comparators share

Java classes: `DiodeBlock` (the common superclass of `RepeaterBlock` and `ComparatorBlock`), and
`SignalGetter.getControlInputSignal`.

A diode lies flat on a block. Its `facing` property points towards its input: it reads the
signal of the block at `pos.relative(facing)` and gives its output to the block on the other
side, at `pos.relative(facing.getOpposite())`. A change of the input does not change the diode
at once: it schedules a tick, and the tick switches the diode.

`Diode` collects what `DiodeBlock` needs to know about one block state, including the methods
its subclasses override. The definitions of this file are the methods of `DiodeBlock` written
against that record; `RedstoneCore.Component.Repeater` and `RedstoneCore.Component.Comparator` build
the behaviours of the two blocks from them.

## What is left out (each of these leaves the subset)

* Whether a diode can lie on a block that a piston is moving (`canSurviveOn` for a
  `moving_piston` with its block entity): its faces depend on the progress of the move, which
  is not modelled (`Level.supportAttrs?`).

Not part of this file: `getStateForPlacement` and `setPlacedBy`, which run when a player places
the item (the model has no players: a build is written directly), and `animateTick` (particles, client only).
-/

@[expose] public section

namespace Redstone.Component

/-- A block state of a `DiodeBlock`, with the methods that the subclasses define. -/
structure Diode where
  /-- The block (`this`). -/
  id : BlockId
  /-- The state itself. -/
  self : Block
  /-- The property `FACING`: the direction from the diode towards its input. -/
  facing : Direction
  /-- The property `POWERED`. -/
  powered : Bool
  /-- `state.setValue(POWERED, value)`. -/
  setPowered : Bool → Block
  /-- `getDelay(state)`, in game ticks. -/
  delay : Nat
  /-- `isLocked(level, pos, state)`. -/
  isLocked : Pos → M Bool
  /-- `shouldTurnOn(level, pos, state)`. -/
  shouldTurnOn : Pos → M Bool
  /-- `getOutputSignal(level, pos, state)`. -/
  outputSignal : Level → Pos → Nat

namespace Diode

/-- The property `FACING` of a state of a `DiodeBlock`; `none` for every other block. -/
def facing? : Block → Option Direction
  | .repeater s => some s.facing.toDirection
  | .comparator s => some s.facing.toDirection
  | _ => none

/-- `DiodeBlock.isDiode(state)`: the block is a repeater or a comparator. -/
def isDiode (b : Block) : Bool := (facing? b).isSome

/-- `Direction.getClockWise()` of a horizontal direction; the vertical ones are left alone
(the game throws for them, and no diode faces up or down). -/
def clockWise (d : Direction) : Direction :=
  match HorizontalDirection.ofDirection? d with
  | some h => h.clockWise.toDirection
  | none => d

/-- `Direction.getCounterClockWise()` of a horizontal direction. -/
def counterClockWise (d : Direction) : Direction :=
  match HorizontalDirection.ofDirection? d with
  | some h => h.counterClockWise.toDirection
  | none => d

/-- `DiodeBlock.canSurviveOn(level, pos, state)`: the top face of the block `below`, which is
at `q`, is sturdy with `SupportType.RIGID`. `below` need not be the block at `q` now (a shape
update carries the state it was sent with), but the faces of a `moving_piston` are read from the
block entity at `q` (`MovingPistonBlock.getCollisionShape`): without a moving block entity
there is no face; with one the answer is not modelled. Every other block of the subset answers
from its state. -/
def canSurviveOn (l : Level) (q : Pos) (below : Block) : Option Bool :=
  match below, l.blockEntities q with
  | .movingPiston _, some (.piston _) => none
  | b, _ => some (b.attrs.isFaceSturdyRigid .up)

/-- `DiodeBlock.canSurvive`: the diode at `p` can lie on the block below it. -/
def canSurvive (l : Level) (p : Pos) : Option Bool :=
  canSurviveOn l (p.step .down) (l.blockAt (p.step .down))

/-- The value of `RedStoneWireBlock.POWER` if the block is redstone wire, else 0. -/
def wirePower : Block → Nat
  | .redstoneWire w => w.power.val
  | _ => 0

/-- `DiodeBlock.getInputSignal`: the signal the diode with the given `facing` at `p` receives at
its input. Redstone wire counts with its power even when it does not point at the diode. (A
block of redstone gives 15 through `getSignal` already.) -/
def getInputSignal (facing : Direction) (p : Pos) : M Nat := do
  let target := p.step facing
  let input ← Level.getSignal target facing
  if input ≥ 15 then return input
  return max input (wirePower (← Level.getBlock target))

/-- `SignalGetter.getControlInputSignal(pos, direction, onlyDiodes)`: the signal that the block
at `p` gives to the side of a diode. `direction` points from the diode to `p`. With
`onlyDiodes` (repeaters) only the direct signal of a repeater or comparator counts; otherwise
a block of redstone gives 15, redstone wire its power, and any other signal source its direct
signal. -/
def getControlInputSignal (p : Pos) (direction : Direction) (onlyDiodes : Bool) : M Nat := do
  let state ← Level.getBlock p
  if onlyDiodes then
    if isDiode state then Level.getDirectSignal p direction else return 0
  else if state.is .redstone_block then return 15
  else if state.is .redstone_wire then return wirePower state
  else if state.attrs.signalSource then Level.getDirectSignal p direction
  else return 0

/-- `DiodeBlock.getAlternateSignal`: the stronger of the signals at the two sides of the diode
with the given `facing` at `p` (`sideInputDiodesOnly` is true for a repeater). -/
def getAlternateSignal (facing : Direction) (p : Pos) (sideInputDiodesOnly : Bool) : M Nat := do
  let cw := clockWise facing
  let ccw := counterClockWise facing
  return max (← getControlInputSignal (p.step cw) cw sideInputDiodesOnly)
    (← getControlInputSignal (p.step ccw) ccw sideInputDiodesOnly)

/-- `DiodeBlock.shouldPrioritize`: the block at the output of the diode with the given `facing`
at `p` is a diode that does not point the same way. -/
def shouldPrioritize (facing : Direction) (p : Pos) : M Bool := do
  let direction := facing.opposite
  return (facing? (← Level.getBlock (p.step direction))).any (· != direction)

/-- `DiodeBlock.updateNeighborsInFront`: a neighbour update for the block at the output of the
diode `id` with the given `facing` at `p`, then for that block's neighbours except the diode
itself. -/
def updateNeighborsInFront (id : BlockId) (facing : Direction) (p : Pos) : M Unit := do
  let oppositePos := p.step facing.opposite
  Level.neighborChanged oppositePos id
  Level.updateNeighborsAtExceptFromFacing oppositePos id (some facing)

/-- The check with which `RepeaterBlock.updateShape` and `ComparatorBlock.updateShape` both
begin (`DiodeBlock` itself does not override `updateShape`): the diode breaks when the block
below it, now `neighbourState`, cannot carry it any more. -/
def breaksOnShape (p : Pos) (directionToNeighbour : Direction) (neighbourState : Block) :
    M Bool := do
  if directionToNeighbour = .down then
    let some ok := canSurviveOn (← get) (p.step .down) neighbourState | outOfSubset
    return !ok
  return false

variable (d : Diode)

/-- `DiodeBlock.ownSignal`: the output signal while the diode is powered. -/
def ownSignal (l : Level) (p : Pos) : Nat := if d.powered then d.outputSignal l p else 0

/-- `DiodeBlock.getSignal`: the diode gives its signal to the block at its output only, which
asks in the direction `FACING`. `getDirectSignal` is the same. -/
def signal (l : Level) (p : Pos) (direction : Direction) : Nat :=
  if d.facing = direction then d.ownSignal l p else 0

/-- `DiodeBlock.tick`: the scheduled tick. A powered diode whose input is gone turns off. An
unpowered diode turns on whatever the input is by now, and if the input is gone it schedules
the tick that turns it off again, so that a pulse lasts at least as long as the delay. A locked
diode does nothing. -/
def tick (p : Pos) : M Unit := do
  if !(← d.isLocked p) then
    let on := d.powered
    let shouldTurnOn ← d.shouldTurnOn p
    if on && !shouldTurnOn then
      discard <| Level.setBlock p (d.setPowered false) 2
    else if !on then
      discard <| Level.setBlock p (d.setPowered true) 2
      if !shouldTurnOn then Level.scheduleTick p d.id d.delay .veryHigh

/-- `DiodeBlock.checkTickOnNeighbor`: schedules a tick when the diode is not locked, does not
agree with its input and is not about to tick in this game tick. The priority is
`EXTREMELY_HIGH` if the diode points into the side or back of another diode
(`shouldPrioritize`), else `VERY_HIGH` to turn off and `HIGH` to turn on. -/
def checkTickOnNeighbor (p : Pos) : M Unit := do
  if !(← d.isLocked p) then
    let on := d.powered
    let shouldTurnOn ← d.shouldTurnOn p
    if on != shouldTurnOn && !(← get).willTickThisTick p d.id then
      let priority : TickPriority :=
        if ← shouldPrioritize d.facing p then .extremelyHigh
        else if on then .veryHigh
        else .high
      Level.scheduleTick p d.id d.delay priority

/-- `DiodeBlock.neighborChanged`, with the subclass's `checkTickOnNeighbor`: nothing if the
block at `p` is no longer this block; otherwise checks the input, or, when the block below
cannot carry the diode any more, drops it (`dropResources`, which honours `DropMode`), removes
it and updates the neighbours of its six neighbours. -/
def neighborChanged (checkTickOnNeighbor : Pos → M Unit) (p : Pos) : M Unit := do
  if (← Level.getBlock p).is d.id then
    if ← Level.canSurvive d.self p then checkTickOnNeighbor p
    else
      -- `state.hasBlockEntity() ? level.getBlockEntity(pos) : null`
      if d.self.hasBlockEntity then discard <| Level.getBlockEntity p
      Level.dropResources d.self p
      discard <| Level.removeBlock p false
      Direction.values.forM fun dir => Level.updateNeighborsAt (p.step dir) d.id

/-- The methods that `DiodeBlock` defines, for the diode `d`, with the subclass's
`checkTickOnNeighbor`: signals, survival, the scheduled tick, and the neighbour updates on
placement and removal; and the `updateShape` that `ComparatorBlock` defines (break when the
block below goes, `breaksOnShape`), which `RepeaterBlock` extends. -/
def behaviour (checkTickOnNeighbor : Pos → M Unit) : Behaviour :=
  { Behaviour.inert d.self with
    signal := d.signal
    ownSignal := d.ownSignal
    directSignal := d.signal
    canSurvive := canSurvive
    neighborChanged := fun p _ _ => d.neighborChanged checkTickOnNeighbor p
    onPlace := fun p _ _ => updateNeighborsInFront d.id d.facing p
    affectNeighborsAfterRemoval := fun p moved => do
      if !moved then updateNeighborsInFront d.id d.facing p
    updateShape := fun p dir _ neighbourState => do
      if ← breaksOnShape p dir neighbourState then return .AIR else return d.self
    tick := d.tick }

end Diode

end Redstone.Component
