import RedstoneProps.Spec.Mathlib
import Redstone.Mechanics.PistonMotion

/-!
# Regular semi-seamless 3×3 piston doors

The vertical quartz category of §§2.1, 3 and 4.2 of the community rules, in the lightest form
that keeps the records meaningful. The interpretation of the game (`Game`) is fixed *before*
quantifying over builds; every definition here is stated for an arbitrary interpretation `g`,
and `ExactMinimum g n` is the volume record in `g`. The interpretation the open problems are
about is `core` (`Spec/Core.lean`), the sound but incomplete subset of the real game that
`formal/Redstone` models; the statements are in `SmallestSemiSeamless3x3Door.lean` and
`FastestSemiSeamless3x3Door.lean`. A theorem about every `g` would be false, because an
interpretation in which nothing can be built has no admissible door. The speed category of §4.3
is in `Spec/SemiSeamless3x3Speed.lean`.

## No players

Nothing here is about players.

* **Building.** A build is any state the interpretation offers as buildable
  (`Game.buildable`); in `core` that is any world written directly, as `/setblock` would write it.
  How a player could have placed it is not asked.
* **Input.** A door has one input device (`Layout.input`, `InputDevice`), as the community rules
  allow it (§3, "valid input"): a lever, a stone button or a wooden button, on any face of a
  block inside the box (the input block, `Layout.inputBlock`), which supports it. The device and
  the cells of the repeater input below belong to the experiment, not to the door: they are not
  circuitry, and the filled exterior leaves them open.
* **Player and repeater input.** The rules ask that a door function both with *direct* input,
  the device used by a player, and with *repeater* input, the input block powered from the face
  the device is attached to (MC-172213: the two arrive at different points of a game tick).
  `Built` asks both (`InputMode`). No player is in the world either way: the device is used
  between game ticks, as the game handles a player's click (`Game.tick` with `true`). With
  repeater input a device on a side of the input block is replaced by a repeater (one redstone
  tick) pointing into it, fed by the same device one cell further out, and a device on top of it
  by redstone dust, fed by the same device beside it (`InputDevice.feedDir`). A device under the
  input block cannot be connected this way (nothing that is not inverted or a pulse powers a
  block from below), so a door with one does not work with repeater input in `core`.
* **Entities.** The views have no entities: the interpretations these records are stated in
  (`core`) have none, so every door counts as a door without entities.
-/

namespace Redstone.Spec.SemiSeamless3x3

structure Box where
  lo : Pos
  hi : Pos
  ordered : lo.x ≤ hi.x ∧ lo.y ≤ hi.y ∧ lo.z ≤ hi.z

def Box.Contains (b : Box) (p : Pos) : Prop :=
  b.lo.x ≤ p.x ∧ p.x ≤ b.hi.x ∧ b.lo.y ≤ p.y ∧ p.y ≤ b.hi.y ∧ b.lo.z ≤ p.z ∧ p.z ≤ b.hi.z

def Box.volume (b : Box) : ℕ :=
  (b.hi.x - b.lo.x + 1).toNat * (b.hi.y - b.lo.y + 1).toNat * (b.hi.z - b.lo.z + 1).toNat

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

end InputDevice

structure Layout where
  /-- Bottom corner with least lateral coordinate. Depth increases towards the front. -/
  origin : Pos
  front : HorizontalDirection
  /-- The input device. -/
  input : InputDevice

/-- The input block of the door. -/
def Layout.inputBlock (d : Layout) : Pos := d.input.inputBlock

def Layout.localPos (d : Layout) (p : Pos) : Pos :=
  let x := p.x - d.origin.x
  let y := p.y - d.origin.y
  let z := p.z - d.origin.z
  match d.front with
  | .north => ⟨x, y, -z⟩
  | .south => ⟨x, y, z⟩
  | .west => ⟨z, y, -x⟩
  | .east => ⟨z, y, x⟩

def span3 (i : ℤ) : Prop := 0 ≤ i ∧ i < 3

def Layout.passage (d : Layout) (p : Pos) : Prop :=
  span3 (d.localPos p).x ∧ span3 (d.localPos p).y

/-- Four face-adjacent strips per cross-section. Corners do not belong to the frame. -/
def Layout.wall (d : Layout) (p : Pos) : Prop :=
  let q := d.localPos p
  ((q.x = -1 ∨ q.x = 3) ∧ span3 q.y) ∨ (span3 q.x ∧ (q.y = -1 ∨ q.y = 3))

def Layout.panel (d : Layout) (p : Pos) : Prop := d.passage p ∧ (d.localPos p).z = 0

def Layout.inDepth (d : Layout) (b : Box) (p : Pos) : Prop :=
  let z := (d.localPos p).z
  let l := (d.localPos b.lo).z
  let h := (d.localPos b.hi).z
  min 0 (min l h) ≤ z ∧ z ≤ max 0 (max l h)

/-- The fixed lining of the hallway: the four wall strips within the measured depth. A cell of
it that holds quartz is lining, not circuitry (`Fits`). -/
def Layout.lining (d : Layout) (b : Box) (p : Pos) : Prop := d.wall p ∧ d.inDepth b p

instance (i : ℤ) : Decidable (span3 i) := by unfold span3; infer_instance
instance (b : Box) (p : Pos) : Decidable (b.Contains p) := by unfold Box.Contains; infer_instance
instance (d : Layout) (p : Pos) : Decidable (d.passage p) := by
  unfold Layout.passage
  infer_instance
instance (d : Layout) (p : Pos) : Decidable (d.wall p) := by
  unfold Layout.wall
  dsimp
  infer_instance
instance (d : Layout) (b : Box) (p : Pos) : Decidable (d.inDepth b p) := by
  unfold Layout.inDepth
  dsimp
  infer_instance
instance (d : Layout) (b : Box) (p : Pos) : Decidable (d.lining b p) := by
  unfold Layout.lining
  infer_instance

inductive Phase | opened | closed deriving DecidableEq

def Phase.other : Phase → Phase | .opened => .closed | .closed => .opened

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
  excluded. The fixed quartz lining of the hallway and the cells of the input device are cells
  of the installation too: which cells they are depends on the layout, which a view does not know, and
  `Fits` exempts them. A lining cell that holds anything but quartz (a block in motion, say) is
  circuitry. -/
  wiringCell : Pos → Prop

def quartz : Block := .plain .quartz_block

/-- Positive depths are the front approach. During a transition there is no appearance test. -/
def Appears (d : Layout) (b : Box) (s : Phase) (v : View) : Prop :=
  (∀ p, d.panel p → s = .closed → v.blockAt p = quartz) ∧
  ∀ p, d.inDepth b p → (s = .opened ∨ 0 < (d.localPos p).z) →
    (d.passage p → v.blockAt p = .AIR) ∧
    (d.wall p → v.blockAt p = quartz)

/-- The filled-cavity experiment inserts ordinary stone outside the box, with the two rooms
joined by the passage, the fixed quartz lining, and the cells of the input device left open. Only
default-Overworld build positions are affected. -/
def Exterior (d : Layout) (b : Box) (p : Pos) : Option Block := by
  exact if b.Contains p ∨ d.input.Cell p ∨ insideWorldBorder p = false ∨
      p.y < minY ∨ maxY < p.y then none
    else if d.passage p then some .AIR
    else if d.inDepth b p ∧ d.wall p then some quartz
    else some (.plain .stone)

inductive Installation | ordinary | contained deriving DecidableEq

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
The records are statements about an interpretation; `core` (`Spec/Core.lean`) is the one the
open problems are about.

* `buildable`: the states a build may start from.
* `Choice`: what the environment may choose in a game tick; nothing may repair the door,
  replenish it or operate a second input.
* `enclose`: changes only the given exterior terrain, preserving the installation.
* `attach d m s`: the input device of `d` set up on the build `s` for the input mode `m`.
* `view`: what a state shows.
* `tick d m act c s`: one game tick; with `act` the input device of `d` is used first, with
  input mode `m`; with `false` only normal gameplay elapses. -/
structure Game where
  State : Type
  Choice : Type
  ordinaryChoice : Choice
  buildable : State → Prop
  enclose : State → (Pos → Option Block) → State
  attach : Layout → InputMode → State → State
  view : State → View
  tick : Layout → InputMode → Bool → Choice → State → Tick State

/-- A cell of the box holds every part of the circuitry, except the cells of the input device
and the quartz of the fixed lining; §4.2 exempts the passage while the door is not settled open. In the
filled-cavity experiment the exterior must also stay as it was filled. -/
def Fits (d : Layout) (b : Box) (mode : Installation) (phase : Option Phase) (v : View) : Prop :=
  (mode = .contained →
    ∀ p block, Exterior d b p = some block →
      (phase = some .opened ∨ ¬ d.passage p) → v.blockAt p = block) ∧
  ∀ p, v.wiringCell p → ¬ d.input.Cell p → ¬ (d.lining b p ∧ v.blockAt p = quartz) →
    (phase = some .opened ∨ ¬ d.passage p) → b.Contains p

/-- A tick is observed at its intermediate events as well as its end. -/
def observations (g : Game) (t : Tick g.State) : List View := t.during ++ [g.view t.after]

structure Run (S : Type) where
  last : S
  seen : List View
  moved : List Transport

/-- Exactly one activation on the first tick; all later ticks in the operation are idle.
The caller supplies every environmental choice, not a preferred sample. -/
def operate (g : Game) (d : Layout) (m : InputMode) (s : g.State) (first : Bool) :
    List g.Choice → Run g.State
  | [] => ⟨s, [], []⟩
  | c :: cs =>
    let t := g.tick d m first c s
    let tail := operate g d m t.after false cs
    ⟨tail.last, observations g t ++ tail.seen, t.moves ++ tail.moved⟩

def CarriesPanel (d : Layout) (target : Phase) (moves : List Transport) : Prop :=
  ∀ p, d.panel p → ∃ m ∈ moves, m.carried = quartz ∧
    (match target with | .opened => m.src | .closed => m.dst) = p

/-- A stable invariant for each side, closed under every idle tick and re-entered by the
opposite operation. The same resulting state continues into the next operation, however many
times the door is operated. `bound` is uniform in history, dwell and legal environment. -/
structure Works (g : Game) (d : Layout) (m : InputMode) (b : Box) (mode : Installation)
    (bound : Phase → ℕ) (initial : Phase) (w : g.State) (ready : Phase → g.State → Prop) :
    Prop where
  start : ready initial w
  stable : ∀ s l, ready s l → Appears d b s (g.view l) ∧ Fits d b mode (some s) (g.view l)
  wait : ∀ s l c, ready s l →
    let t := g.tick d m false c l
    ready s t.after ∧ ∀ v ∈ observations g t, Appears d b s v ∧ Fits d b mode (some s) v
  toggle : ∀ s l (cs : List g.Choice), ready s l → cs.length = bound s.other + 1 →
    let r := operate g d m l true cs
    ready s.other r.last ∧ CarriesPanel d s.other r.moved ∧ ∀ v ∈ r.seen, Fits d b mode none v

/-- The installation of the build `w` for the experiment `mode`, with its input device set up
for the input mode `m`: as built, or with the exterior filled. -/
def installed (g : Game) (d : Layout) (b : Box) (w : g.State) (m : InputMode) :
    Installation → g.State
  | .ordinary => g.attach d m w
  | .contained => g.enclose (g.attach d m w) (Exterior d b)

/-- The build `w` is the door `d` in the box `b`, with the deadlines `bound`: it can be built,
and it works both as built and enclosed in the filled exterior, with player input and with
repeater input. This is the part of
`Admissible` that is about one build; the speed statements of `SemiSeamless3x3Speed.lean` time
the build that it names. -/
def Built (g : Game) (d : Layout) (b : Box) (w : g.State) (bound : Phase → ℕ) : Prop :=
  g.buildable w ∧ ∀ (m : InputMode) (mode : Installation), ∃ ready,
    Works g d m b mode bound .opened (installed g d b w m mode) ready

/-- A single cavity encloses all moves and waits. The input block is in it, so that the device
has "constant block support by any block inside the volume" (rules, §3). Fixed frame and exempt
hallway cells can lie outside it; the complete doorway plane is still checked. -/
def Admissible (g : Game) (d : Layout) (b : Box) : Prop :=
  (∀ p, b.Contains p → insideWorldBorder p = true ∧ minY ≤ p.y ∧ p.y ≤ maxY) ∧
  b.Contains d.inputBlock ∧
  ∃ (w : g.State) (bound : Phase → ℕ), Built g d b w bound

def Achievable (g : Game) (n : ℕ) : Prop :=
  ∃ d b, Admissible g d b ∧ b.volume = n

/-- Attainment and a universal lower bound in the same fixed game. In an interpretation of a
part of the game, such as `core`, the lower bound is about that part only: a smaller door may
exist in the real game outside it. -/
def ExactMinimum (g : Game) (n : ℕ) : Prop :=
  IsLeast {v | Achievable g v} n

end Redstone.Spec.SemiSeamless3x3
