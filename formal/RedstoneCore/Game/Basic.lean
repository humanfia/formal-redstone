import RedstoneCore.Mechanics.PistonMotion

/-!
# Interpretations of the game

What the propositions about circuits are stated about. An interpretation of the game (`Game`)
says which states can be built, how the input device of a build is set up and used, what a state
shows (`View`) and what one game tick does (`Tick`). It is fixed *before* quantifying over
builds: a record is a statement about an interpretation. The one the open problems are about is
`core` (`RedstoneCore/Game/Core.lean`), the sound but incomplete subset of the real game that the
model covers.

## No players

Nothing here is about players.

* **Building.** A build is any state the interpretation offers as buildable
  (`Game.buildable`); in `core` that is any world written directly, as `/setblock` would write it.
  How a player could have placed it is not asked.
* **Input.** A build has one input device (`InputDevice`), as the community rules allow it (§3,
  "valid input"): a lever, a stone button or a wooden button, on any face of a block of the build
  (the input block), which supports it. The device and the cells of the repeater input below
  belong to the experiment, not to the build.
* **Player and repeater input.** The rules ask that a build function both with *direct* input,
  the device used by a player, and with *repeater* input, the input block powered from the face
  the device is attached to (MC-172213: the two arrive at different points of a game tick).
  No player is in the world either way: the device is used between game ticks, as the game
  handles a player's click (`Game.tick` with `true`). With repeater input a device on a side of
  the input block is replaced by a repeater (one redstone tick) pointing into it, fed by the same
  device one cell further out, and a device on top of it by redstone dust, fed by the same device
  beside it (`InputDevice.feedDir`). A device under the input block cannot be connected this way
  (nothing that is not inverted or a pulse powers a block from below), so a build with one does
  not work with repeater input in `core`.
* **Entities.** The views have no entities: the interpretations the records are stated in
  (`core`) have none.
-/

namespace Redstone.Spec

/-- The input devices that the community rules allow (§3, "valid input"). -/
inductive InputKind
  | lever
  | stoneButton
  | woodenButton
  deriving DecidableEq, Repr

/-- The input device of a door: where it is, what it is, and the face of the input block it is
attached to. -/
structure InputDevice where
  /-- The cell of the device. -/
  pos : Pos
  kind : InputKind
  /-- The direction from the device to the input block: `down` for a device on top of the input
  block, `up` for one under it, horizontal for one on its side. -/
  face : Direction
  /-- For a device on top of the input block: the side of the dust from which repeater input
  feeds it. Unused otherwise. -/
  feed : HorizontalDirection := .north

/-- How an activation reaches the input block (`Built` asks both). -/
inductive InputMode
  /-- Direct input: the device is used. -/
  | player
  /-- Repeater input: the input block is powered from the face the device is attached to. -/
  | repeater
  deriving DecidableEq, Repr

namespace InputDevice

/-- The input block: the block of the door the device is attached to. -/
def inputBlock (i : InputDevice) : Pos := i.pos.step i.face

/-- With repeater input, the direction from the device's cell to the device that feeds it. -/
def feedDir (i : InputDevice) : Direction :=
  match i.face with
  | .down => i.feed.toDirection
  | f => f.opposite

/-- With repeater input, the cell of the device that feeds the repeater or the dust. -/
def feedPos (i : InputDevice) : Pos := i.pos.step i.feedDir

/-- With repeater input, the cell of the block that supports the feeding device. -/
def supportPos (i : InputDevice) : Pos := i.feedPos.step i.feedDir

/-- The cells of the experiment: the device's, and those of repeater input. -/
def Cell (i : InputDevice) (p : Pos) : Prop := p = i.pos ∨ p = i.feedPos ∨ p = i.supportPos

instance (i : InputDevice) (p : Pos) : Decidable (i.Cell p) := by unfold Cell; infer_instance

/-- The cells that the experiment occupies with the input mode `m`: the device's with player
input, and the three cells of repeater input with repeater input. Only these are exempt from
the box (`SemiSeamless3x3.Fits`): with player input the two cells of repeater input are cells
like any other. -/
def UsedCell (i : InputDevice) : InputMode → Pos → Prop
  | .player, p => p = i.pos
  | .repeater, p => i.Cell p

instance (i : InputDevice) (m : InputMode) (p : Pos) : Decidable (i.UsedCell m p) := by
  cases m <;> unfold UsedCell <;> infer_instance

/-- The game ticks between the activation and the moment the input block is powered, which the
community rules do not count ("the delay of the repeater itself is not counted"). With player
input the device powers the input block at once, between two game ticks. With repeater input on
a side, the device schedules the repeater's tick with a delay of 2 when it is used between game
ticks `T` and `T + 1` (`DiodeBlock.checkTickOnNeighbor`, due at `T + 2`), so the input block is
powered one game tick later than with player input: in the second game tick of the run. With
repeater input on top, the redstone dust is powered at once, like the device itself. -/
def lag (i : InputDevice) : InputMode → Nat
  | .player => 0
  | .repeater =>
    match i.face with
    | .down => 0
    | _ => 1

end InputDevice

structure Transport where
  src : Pos
  dir : Direction
  carried : Block

def Transport.dst (m : Transport) : Pos := m.src.step m.dir

/-- `PistonMovingBlockEntity.getMovementDirection()`: the direction in which the block moves,
towards the head when the piston extends and towards the base when it retracts. -/
def movementDirection (load : BlockEntities.Piston) : Direction :=
  if load.extending then load.direction else load.direction.opposite

/-- Decode a newly installed moving block entity at its destination. A piston head
or base sets the source-piston bit; it cannot certify transport of a door block. -/
def decodeMove (dst : Pos) (load : BlockEntities.Piston) : Option Transport :=
  if load.isSourcePiston then none
  else some ⟨dst.step (movementDirection load).opposite, movementDirection load, load.movedState⟩

/-- From the level at the resolver call (after any old head was cleared), the same
resolver and pre-write block states read by `PistonBaseBlock.moveBlocks`. A
retracting piston actually transports towards its base. The piston head is not a carried block.
Empty when the blocks cannot move, and when the resolver leaves the subset. -/
def resolvedTransport (l : Level) (base : Pos) (dir : Direction) (extending : Bool) :
    List Transport :=
  match PistonMotion.resolve l base dir extending with
  | some (true, result) =>
    result.toPush.map fun p => ⟨p, if extending then dir else dir.opposite, l.blockAt p⟩
  | _ => []

structure View where
  blockAt : Pos → Block
  /-- The cells of the installation: every cell that holds a part of the build, including moved
  blocks. Background (terrain that is not part of the build, such as the filled exterior) is
  excluded. The cells of the input device are cells of the installation too, and so is the
  fixed lining of a door: which cells they are depends on the layout, which a view does not
  know, and the specification exempts them (`SemiSeamless3x3.Fits`). A lining cell that holds anything but quartz (a block in motion, say) is
  circuitry. -/
  wiringCell : Pos → Prop
  /-- The block entity of each `moving_piston` cell: what moves there, in which direction, and
  whether it is a piston's own head or base. A cell whose block is not moving has none. Taken at
  the end of a game tick; the views between block events (`Tick.during`) take it from the end
  of their tick, restricted to the cells that hold a `moving_piston` at that moment (a block that
  arrives in the phase of block entities of that tick is then not seen as moving). -/
  moving : Pos → Option BlockEntities.Piston := fun _ => none

/-- Each tick includes all intermediate block-event observations and successful piston transfers,
including those created and completed between successive end-of-tick snapshots. -/
structure Tick (S : Type) where
  after : S
  during : List View
  /-- Successful registrations at their actual destinations, in event order. -/
  pistonLoads : List (Pos × BlockEntities.Piston)

def Tick.moves {S : Type} (t : Tick S) : List Transport :=
  t.pistonLoads.filterMap fun entry => decodeMove entry.1 entry.2

/-- An interpretation of the game: of Java Edition 26.3, default Overworld, or of a part of it.
The records are statements about an interpretation; `core` (`RedstoneCore/Game/Core.lean`) is the
one the open problems are about.

* `buildable`: the states a build may start from.
* `Choice`: what the environment may choose in a game tick; nothing may repair the door,
  replenish it or operate a second input.
* `enclose`: changes only the given exterior terrain, preserving the installation.
* `attach i m s`: the input device `i` set up on the build `s` for the input mode `m`.
* `view`: what a state shows.
* `tick i m act c s`: one game tick; with `act` the input device `i` is used first, with input
  mode `m`; with `false` only normal gameplay elapses. -/
structure Game where
  State : Type
  Choice : Type
  ordinaryChoice : Choice
  buildable : State → Prop
  enclose : State → (Pos → Option Block) → State
  attach : InputDevice → InputMode → State → State
  view : State → View
  tick : InputDevice → InputMode → Bool → Choice → State → Tick State

/-- A tick is observed at its intermediate events as well as its end. -/
def observations (g : Game) (t : Tick g.State) : List View := t.during ++ [g.view t.after]

structure Run (S : Type) where
  last : S
  seen : List View
  moved : List Transport

/-- Exactly one activation on the first tick; all later ticks in the operation are idle.
The caller supplies every environmental choice, not a preferred sample. -/
def operate (g : Game) (i : InputDevice) (m : InputMode) (s : g.State) (first : Bool) :
    List g.Choice → Run g.State
  | [] => ⟨s, [], []⟩
  | c :: cs =>
    let t := g.tick i m first c s
    let tail := operate g i m t.after false cs
    ⟨tail.last, observations g t ++ tail.seen, t.moves ++ tail.moved⟩

end Redstone.Spec
