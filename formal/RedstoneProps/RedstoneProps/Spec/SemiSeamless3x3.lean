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
* **Input.** A door has one input cell (`Layout.input`). An activation is a signal that arrives
  there from a mechanism far away (`Game.tick` with `true`): in `core` a block of redstone appears
  in the input cell, or disappears from it. The input cell belongs to the experiment, not to the
  door: the box need not contain it, the filled exterior leaves it open, and it is not circuitry.
  It must touch the box. There is no device to mount, no reach, and no record input standard.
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

structure Layout where
  /-- Bottom corner with least lateral coordinate. Depth increases towards the front. -/
  origin : Pos
  front : HorizontalDirection
  /-- The cell at which the signal of an activation arrives. -/
  input : Pos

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
  excluded. The fixed quartz lining of the hallway and the input cell are cells of the
  installation too: which cells they are depends on the layout, which a view does not know, and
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
joined by the passage, the fixed quartz lining, and the input cell left open. Only
default-Overworld build positions are affected. -/
def Exterior (d : Layout) (b : Box) (p : Pos) : Option Block := by
  exact if b.Contains p ∨ p = d.input ∨ insideWorldBorder p = false ∨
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
* `view`: what a state shows.
* `tick d act c s`: one game tick; with `act` the signal of an activation first arrives at the
  input of `d`, with `false` only normal gameplay elapses. -/
structure Game where
  State : Type
  Choice : Type
  ordinaryChoice : Choice
  buildable : State → Prop
  enclose : State → (Pos → Option Block) → State
  view : State → View
  tick : Layout → Bool → Choice → State → Tick State

/-- A cell of the box holds every part of the circuitry, except the input cell and the quartz
of the fixed lining; §4.2 exempts the passage while the door is not settled open. In the
filled-cavity experiment the exterior must also stay as it was filled. -/
def Fits (d : Layout) (b : Box) (mode : Installation) (phase : Option Phase) (v : View) : Prop :=
  (mode = .contained →
    ∀ p block, Exterior d b p = some block →
      (phase = some .opened ∨ ¬ d.passage p) → v.blockAt p = block) ∧
  ∀ p, v.wiringCell p → p ≠ d.input → ¬ (d.lining b p ∧ v.blockAt p = quartz) →
    (phase = some .opened ∨ ¬ d.passage p) → b.Contains p

/-- A tick is observed at its intermediate events as well as its end. -/
def observations (g : Game) (t : Tick g.State) : List View := t.during ++ [g.view t.after]

structure Run (S : Type) where
  last : S
  seen : List View
  moved : List Transport

/-- Exactly one activation on the first tick; all later ticks in the operation are idle.
The caller supplies every environmental choice, not a preferred sample. -/
def operate (g : Game) (d : Layout) (s : g.State) (first : Bool) : List g.Choice → Run g.State
  | [] => ⟨s, [], []⟩
  | c :: cs =>
    let t := g.tick d first c s
    let tail := operate g d t.after false cs
    ⟨tail.last, observations g t ++ tail.seen, t.moves ++ tail.moved⟩

def CarriesPanel (d : Layout) (target : Phase) (moves : List Transport) : Prop :=
  ∀ p, d.panel p → ∃ m ∈ moves, m.carried = quartz ∧
    (match target with | .opened => m.src | .closed => m.dst) = p

/-- A stable invariant for each side, closed under every idle tick and re-entered by the
opposite operation. The same resulting state continues into the next operation, however many
times the door is operated. `bound` is uniform in history, dwell and legal environment. -/
structure Works (g : Game) (d : Layout) (b : Box) (mode : Installation) (bound : Phase → ℕ)
    (initial : Phase) (w : g.State) (ready : Phase → g.State → Prop) : Prop where
  start : ready initial w
  stable : ∀ s l, ready s l → Appears d b s (g.view l) ∧ Fits d b mode (some s) (g.view l)
  wait : ∀ s l c, ready s l →
    let t := g.tick d false c l
    ready s t.after ∧ ∀ v ∈ observations g t, Appears d b s v ∧ Fits d b mode (some s) v
  toggle : ∀ s l (cs : List g.Choice), ready s l → cs.length = bound s.other + 1 →
    let r := operate g d l true cs
    ready s.other r.last ∧ CarriesPanel d s.other r.moved ∧ ∀ v ∈ r.seen, Fits d b mode none v

/-- The installation of the build `w` for the experiment `mode`: as built, or with the exterior
filled. -/
def installed (g : Game) (d : Layout) (b : Box) (w : g.State) : Installation → g.State
  | .ordinary => w
  | .contained => g.enclose w (Exterior d b)

/-- The build `w` is the door `d` in the box `b`, with the deadlines `bound`: it can be built,
and it works both as built and enclosed in the filled exterior. This is the part of
`Admissible` that is about one build; the speed statements of `SemiSeamless3x3Speed.lean` time
the build that it names. -/
def Built (g : Game) (d : Layout) (b : Box) (w : g.State) (bound : Phase → ℕ) : Prop :=
  g.buildable w ∧ ∀ mode : Installation, ∃ ready, Works g d b mode bound .opened (installed g d b w mode) ready

/-- A single cavity encloses all moves and waits. The input cell touches it. Fixed frame and
exempt hallway cells can lie outside it; the complete doorway plane is still checked. -/
def Admissible (g : Game) (d : Layout) (b : Box) : Prop :=
  (∀ p, b.Contains p → insideWorldBorder p = true ∧ minY ≤ p.y ∧ p.y ≤ maxY) ∧
  (∃ q, b.Contains q ∧ d.input.Adjacent q) ∧
  ∃ (w : g.State) (bound : Phase → ℕ), Built g d b w bound

def Achievable (g : Game) (n : ℕ) : Prop :=
  ∃ d b, Admissible g d b ∧ b.volume = n

/-- Attainment and a universal lower bound in the same fixed game. In an interpretation of a
part of the game, such as `core`, the lower bound is about that part only: a smaller door may
exist in the real game outside it. -/
def ExactMinimum (g : Game) (n : ℕ) : Prop :=
  IsLeast {v | Achievable g v} n

end Redstone.Spec.SemiSeamless3x3
