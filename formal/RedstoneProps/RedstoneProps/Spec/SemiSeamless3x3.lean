import RedstoneProps.Spec.Mathlib
import Redstone.Mechanics.PistonMotion

/-!
# Regular semi-seamless 3×3 piston doors

The vertical quartz category of §§2.1, 3 and 4.2 of the community rules. The interpretation of
the game (`Game`) is fixed *before* quantifying over builds. Its boundary is specified in
`Game`: in particular a build cannot supply its own physics, survival steps, list of visible
parts or piston events. Every definition here is stated for an arbitrary interpretation `g`;
`ExactMinimum g std pol n` is the volume record in `g`. This file is a specification: it defines
what the records mean. The interpretation the open problems are about is `core`
(`Spec/Core.lean`), the sound but incomplete subset of the real game that `formal/Redstone`
models; the statement is in `formal/RedstoneProps/RedstoneProps/SmallestSemiSeamless3x3Door.lean`.
A theorem about every `g` would be false, because an interpretation in which nothing can be
built has no admissible door. The speed category of §4.3 is in `Spec/SemiSeamless3x3Speed.lean`.

**Harnesses.** A door is operated through a harness at its input (`Harness`). With `direct` the
player uses the input device of the layout (a lever or a button at `Layout.input`, hanging on
`Layout.support`). With `repeater` the device is replaced, for the whole run, by a repeater of
delay 1 at `Layout.input` whose output points into the support, driven by a redstone block that
is placed and removed behind it, at `Layout.driver` (`Game.equip`). So the cells of the input,
which the box need not contain and the filled exterior leaves open, depend on the harness
(`Layout.harnessCell`), and so does what is mounted at the input (`Mounted`).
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

structure Layout where
  /-- Bottom corner with least lateral coordinate. Depth increases towards the front. -/
  origin : Pos
  front : HorizontalDirection
  input : Pos
  support : Pos
  device : BlockId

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

/-- How the door is operated. `direct`: the player uses the input device. `repeater`: a repeater
of delay 1 at the input, pointing into the support, driven by a redstone block that is placed
behind it and removed again. A repeater only points sideways, so a layout whose support is
above or below the input cannot be driven by the repeater harness, and so cannot meet the
record standard. -/
inductive Harness | direct | repeater deriving DecidableEq

/-- The cell behind the input, on the side away from the support: where the redstone block that
drives the repeater harness is placed. -/
def Layout.driver (d : Layout) : Pos :=
  ⟨2 * d.input.x - d.support.x, 2 * d.input.y - d.support.y, 2 * d.input.z - d.support.z⟩

/-- The cells the harness occupies: the input, and for the repeater harness also its driver.
They belong to the experiment, not to the door: the box need not contain them, and the filled
exterior leaves them open. -/
def Layout.harnessCell (d : Layout) : Harness → Pos → Prop
  | .direct, p => p = d.input
  | .repeater, p => p = d.input ∨ p = d.driver

instance (d : Layout) (h : Harness) (p : Pos) : Decidable (d.harnessCell h p) := by
  cases h <;> unfold Layout.harnessCell <;> infer_instance

inductive Phase | opened | closed deriving DecidableEq

def Phase.other : Phase → Phase | .opened => .closed | .closed => .opened

inductive EntityPolicy | allowed | noEntities deriving DecidableEq

/-- Registry types of *used world entities*, including passengers. Block entities are stored
separately in Java, so containers and their contents need no exception here. -/
def EntityPolicy.admits : EntityPolicy → String → Prop
  | .allowed, _ => True
  | .noEntities, id => id = "minecraft:item" ∨ id = "minecraft:falling_block"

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

/-- Exact endpoints of the Java hitbox along each world axis. Finite binary floating-point
coordinates have exact rational representations. Boundary contact alone occupies no volume. -/
structure EntityShape where
  x : ℚ × ℚ
  y : ℚ × ℚ
  z : ℚ × ℚ
  visible : Bool
  impedesPlayer : Pos → Prop
  /-- A block really can be placed by hand in this intersected cell (the §4.2 float exception). -/
  floatSection : Pos → Prop

def EntityShape.occupies (e : EntityShape) (p : Pos) : Prop :=
  let overlaps := fun (v : ℚ × ℚ) (n : ℤ) => max v.1 (n : ℚ) < min v.2 ((n : ℚ) + 1)
  overlaps e.x p.x ∧ overlaps e.y p.y ∧ overlaps e.z p.z

/-- The cavity together with its one-block surrounding layer. -/
def Box.withLining (b : Box) (p : Pos) : Prop :=
  b.lo.x - 1 ≤ p.x ∧ p.x ≤ b.hi.x + 1 ∧ b.lo.y - 1 ≤ p.y ∧ p.y ≤ b.hi.y + 1 ∧
    b.lo.z - 1 ≤ p.z ∧ p.z ≤ b.hi.z + 1

structure View where
  blockAt : Pos → Block
  /-- All installed and transient mechanism entities, including all passengers. -/
  entities : List (String × EntityShape)
  /-- The cells of the installation: every cell that holds a part of the build, including
  supports and moved blocks. Background (terrain that is not part of the build, such as the
  filled exterior) is excluded. The fixed quartz lining of the hallway and the harness at the
  input are cells of the installation too: which cells they are depends on the layout and the
  harness, which a view does not know, and `Fits` exempts them. A lining cell that holds
  anything but quartz (a block in motion, say) is circuitry. -/
  wiringCell : Pos → Prop
  sturdy : Pos → Direction → Bool

def View.visibleOrImpedingEntity (v : View) (p : Pos) : Prop :=
  ∃ e ∈ v.entities, e.2.occupies p ∧ (e.2.visible = true ∨ e.2.impedesPlayer p)

/-- The direction from the support of a lever or button to the device. -/
def mountFace : Block → Option Direction
  | .lever s => some s.connectedDirection
  | .button _ s => some s.connectedDirection
  | _ => none

/-- The repeater of the repeater harness: delay 1, not locked, its back (`facing`, the side it
reads, `DiodeBlock`) towards the driver and its output into the support. -/
def RepeaterInto (d : Layout) : Block → Prop
  | .repeater s => s.delay = 0 ∧ s.locked = false ∧ d.input.step s.facing.toDirection = d.driver ∧
      d.input.step s.facing.toDirection.opposite = d.support
  | _ => False

instance (d : Layout) (b : Block) : Decidable (RepeaterInto d b) := by
  cases b <;> unfold RepeaterInto <;> infer_instance

/-- The input of the harness is in place. `direct`: the device of the layout at the input,
hanging on a sturdy face of the support. `repeater`: the repeater of the harness. -/
def Mounted (d : Layout) (h : Harness) (v : View) : Prop :=
  match h with
  | .direct =>
    (v.blockAt d.input).id = d.device ∧
    ∃ face, mountFace (v.blockAt d.input) = some face ∧ d.support.step face = d.input ∧
      v.sturdy d.support face = true
  | .repeater => RepeaterInto d (v.blockAt d.input)

/-- A surface input can sit in a recess connected by air to the exterior. The cells of the
harness (the driver of the repeater harness) count as open: they belong to the experiment. -/
def Exposed (d : Layout) (b : Box) (h : Harness) (v : View) : Prop :=
  let «open» := fun q => v.blockAt q = .AIR ∨ d.harnessCell h q
  ∃ first last, d.input.Adjacent first ∧ «open» first ∧ ¬ b.Contains last ∧
    Relation.ReflTransGen (fun p q => p.Adjacent q ∧ «open» q) first last

def quartz : Block := .plain .quartz_block

/-- Positive depths are the front approach. During a transition there is no appearance test. -/
def Appears (d : Layout) (b : Box) (s : Phase) (v : View) : Prop :=
  (∀ p, d.panel p → s = .closed → v.blockAt p = quartz) ∧
  (∀ p, d.passage p → (s = .opened ∨ 0 < (d.localPos p).z) → ¬ v.visibleOrImpedingEntity p) ∧
  ∀ p, d.inDepth b p → (s = .opened ∨ 0 < (d.localPos p).z) →
    (d.passage p → v.blockAt p = .AIR) ∧
    (d.wall p → v.blockAt p = quartz)

/-- The filled-cavity experiment inserts ordinary stone outside the box, with the two rooms
joined by the passage, the fixed quartz lining, and the cells of the harness (the input device,
or the repeater and its driver) left accessible. Only default-Overworld build positions are
affected. -/
def Exterior (d : Layout) (b : Box) (h : Harness) (p : Pos) : Option Block := by
  exact if b.Contains p ∨ d.harnessCell h p ∨ insideWorldBorder p = false ∨
      p.y < minY ∨ maxY < p.y then none
    else if d.passage p then some .AIR
    else if d.inDepth b p ∧ d.wall p then some quartz
    else some (.plain .stone)

inductive Installation | ordinary | contained deriving DecidableEq
inductive InputStandard | benchmark | record deriving DecidableEq

def InputStandard.requires (s : InputStandard) (h : Harness) : Prop := s = .record ∨ h = .direct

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
open problems are about. In an interpretation of the whole game `State` would include the
entire causal state (inventories, entities/passengers, clocks, scheduled events and RNG), and
`Choice` the legal environmental/timing choices, including ordinary player movement in the
passage and external activation of non-isolated components. No choice may repair the door,
replenish it or operate a second input. `survivalStep` is a legal build action or game tick.
`enclose` changes only the specified exterior terrain, preserving the installation's parts,
block entities and entities. `equip` installs a harness at the input of a layout: for `direct`
it is the device itself and changes nothing; for `repeater` the device is replaced by the
repeater and its driver. `tick` with `true` applies one physical activation of the chosen
harness. With `false` only normal gameplay elapses. -/
structure Game where
  State : Type
  Choice : Type
  ordinaryChoice : Choice
  survivalStart : State → Prop
  survivalStep : State → State → Prop
  enclose : State → (Pos → Option Block) → State
  equip : Layout → Harness → State → State
  view : State → View
  tick : Layout → Harness → Bool → Choice → State → Tick State

def Constructible (g : Game) (s : g.State) : Prop :=
  ∃ w, g.survivalStart w ∧ Relation.ReflTransGen g.survivalStep w s

/-- For a settled opening every entity contribution counts; §4.2 exempts the region inside
the passage during closing, opening and while closed. The stable quartz lining and the cells of
the harness never enlarge the box just by existing. -/
def Fits (d : Layout) (b : Box) (h : Harness) (pol : EntityPolicy) (mode : Installation)
    (phase : Option Phase) (v : View) : Prop :=
  Mounted d h v ∧ (∀ e ∈ v.entities, pol.admits e.1) ∧
  (mode = .contained →
    (∀ p block, Exterior d b h p = some block →
      (phase = some .opened ∨ ¬ d.passage p) → v.blockAt p = block) ∧
    (∀ e ∈ v.entities, ∀ p, e.2.occupies p → (phase = some .opened ∨ ¬ d.passage p) →
      b.withLining p ∨ e.2.floatSection p)) ∧
  ∀ p, v.wiringCell p → ¬ d.harnessCell h p → ¬ (d.lining b p ∧ v.blockAt p = quartz) →
    (phase = some .opened ∨ ¬ d.passage p) → b.Contains p

/-- A tick is observed at its intermediate events as well as its end. -/
def observations (g : Game) (t : Tick g.State) : List View := t.during ++ [g.view t.after]

structure Run (S : Type) where
  last : S
  seen : List View
  moved : List Transport

/-- Exactly one activation on the first tick; all later ticks in the operation are idle.
The caller supplies every environmental choice, not a preferred sample. -/
def operate (g : Game) (d : Layout) (h : Harness) (s : g.State)
    (first : Bool) : List g.Choice → Run g.State
  | [] => ⟨s, [], []⟩
  | c :: cs =>
    let t := g.tick d h first c s
    let tail := operate g d h t.after false cs
    ⟨tail.last, observations g t ++ tail.seen, t.moves ++ tail.moved⟩

def CarriesPanel (d : Layout) (target : Phase) (moves : List Transport) : Prop :=
  ∀ p, d.panel p → ∃ m ∈ moves, m.carried = quartz ∧
    (match target with | .opened => m.src | .closed => m.dst) = p

/-- A stable invariant for each side, closed under every idle tick and re-entered by the
opposite operation. The same resulting state continues into the next operation, however many
times the player interacts. `bound` is uniform in history, dwell and legal environment. -/
structure Works (g : Game) (d : Layout) (b : Box) (pol : EntityPolicy) (h : Harness)
    (mode : Installation) (bound : Phase → ℕ) (initial : Phase) (w : g.State)
    (ready : Phase → g.State → Prop) : Prop where
  start : ready initial w
  stable : ∀ s l, ready s l →
    Appears d b s (g.view l) ∧ Fits d b h pol mode (some s) (g.view l) ∧
    (mode = .ordinary → Exposed d b h (g.view l))
  wait : ∀ s l c, ready s l →
    let t := g.tick d h false c l
    ready s t.after ∧ ∀ v ∈ observations g t, Appears d b s v ∧ Fits d b h pol mode (some s) v
  toggle : ∀ s l (cs : List g.Choice), ready s l → cs.length = bound s.other + 1 →
    let r := operate g d h l true cs
    ready s.other r.last ∧ CarriesPanel d s.other r.moved ∧
      ∀ v ∈ r.seen, Fits d b h pol mode none v

/-- The installation of the build `w` for the harness `h` and the experiment `mode`: the harness
is equipped, and for the filled-cavity experiment the exterior is then filled. -/
def installed (g : Game) (d : Layout) (b : Box) (h : Harness) (w : g.State) :
    Installation → g.State
  | .ordinary => g.equip d h w
  | .contained => g.enclose (g.equip d h w) (Exterior d b h)

/-- The survival build `w` is the door `d` in the box `b`, with the deadlines `bound`. Both
experiments start with this same build: for every harness of the input standard it works as
built and enclosed in the filled exterior, with the harness equipped (`installed`). This is the
part of `Admissible` that is about one build; the speed statements of
`SemiSeamless3x3Speed.lean` time the build that it names. -/
def Built (g : Game) (std : InputStandard) (pol : EntityPolicy) (d : Layout) (b : Box)
    (w : g.State) (bound : Phase → ℕ) : Prop :=
  Constructible g w ∧
    ∀ h, std.requires h → ∀ mode : Installation,
      ∃ ready, Works g d b pol h mode bound .opened (installed g d b h w mode) ready

/-- Both experiments start with the same survival build. A single cavity encloses all moves
and waits. The enclosure is fitted while open. Fixed frame and exempt hallway cells can
lie outside it; the complete doorway plane is still checked. -/
def Admissible (g : Game) (std : InputStandard) (pol : EntityPolicy) (d : Layout)
    (b : Box) : Prop :=
  (∀ p, b.Contains p → insideWorldBorder p = true ∧ minY ≤ p.y ∧ p.y ≤ maxY) ∧
  b.Contains d.support ∧ d.input.Adjacent d.support ∧
  ∃ (w : g.State) (bound : Phase → ℕ), Built g std pol d b w bound

def Achievable (g : Game) (std : InputStandard) (pol : EntityPolicy) (n : ℕ) : Prop :=
  ∃ d b, Admissible g std pol d b ∧ b.volume = n

/-- Attainment and a universal lower bound in the same fixed game and record category. In an
interpretation of a part of the game, such as `core`, the lower bound is about that part only:
a smaller door may exist in the real game outside it. -/
def ExactMinimum (g : Game) (std : InputStandard) (pol : EntityPolicy) (n : ℕ) : Prop :=
  IsLeast {v | Achievable g std pol v} n

end Redstone.Spec.SemiSeamless3x3
