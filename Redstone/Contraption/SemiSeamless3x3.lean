import Redstone.Contraption.PistonDoor

/-!
# Regular semi-seamless 3×3 piston doors

The vertical quartz category of §§2.1, 3 and 4.2 of the community rules. The game interpretation
is fixed *before* quantifying over builds. Its boundary is specified in `Java26_3`: in particular
a build cannot supply its own physics, survival steps, list of visible parts or piston events.
The same predicates can be applied to certified vanilla traces and to a proved implementation.
See `docs/semi-seamless-3x3.md` for the interpretation and the two record statements.

`ExactMinimum g std pol n` is the statement for an arbitrary interpretation `g`. The two records
are theorems about `vanilla`, the interpretation of the real game, with the record input
standard: `allowed55` and `noEntities56`. **Neither is proved, and `vanilla` is not constructed
yet**: the two proofs and the definition are missing, and Lean puts `sorryAx` in their place. A
theorem about every `g` would be false, because an interpretation in which nothing can be built
has no admissible door. The speed category of §4.3 is in `Contraption/SemiSeamless3x3Speed.lean`.
-/

namespace Redstone.Contraption.SemiSeamless3x3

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

/-- Decode a newly installed vanilla moving block entity at its destination. A piston head
or base sets the source-piston bit; it cannot certify transport of a door block. -/
def decodeMove (dst : Pos) (load : BlockEntities.Piston) : Option Transport :=
  if load.isSourcePiston then none
  else some ⟨dst.step load.movementDirection.opposite, load.movementDirection, load.movedState⟩

/-- From the level at the resolver call (after any old head was cleared), the same
resolver and pre-write block states read by `PistonBaseBlock.moveBlocks`. A
retracting piston actually transports towards its base. The piston head is not a carried block. -/
def resolvedTransport (l : Level) (base : Pos) (dir : Direction) (extending : Bool) :
    List Transport :=
  let (ok, result) := PistonMotion.resolve l base dir extending
  if ok then result.toPush.map fun p => ⟨p, if extending then dir else dir.opposite, l.blockAt p⟩
  else []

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
  /-- Circuitry cells, including their supports and moved blocks. Background and fixed quartz
  lining are excluded. A frame cell used by the mechanism counts while used as circuitry. -/
  wiringCell : Pos → Prop
  sturdy : Pos → Direction → Bool

def View.visibleOrImpedingEntity (v : View) (p : Pos) : Prop :=
  ∃ e ∈ v.entities, e.2.occupies p ∧ (e.2.visible = true ∨ e.2.impedesPlayer p)

/-- Projection of an isolated level in the executable subset. The full Java projection must
also include nested passengers, which the subset does not represent. -/
def View.ofLevel (l : Level) (shape : Entity → EntityShape) (circuitry : Pos → Prop) : View where
  blockAt := l.blockAt
  entities := l.entities.map fun e => (e.data.typeName, shape e)
  wiringCell := circuitry
  sturdy := fun p dir => (l.supportAttrs p).isFaceSturdy dir

def mountFace : Block → Option Direction
  | .lever s => some (Component.Lever.connectedDirection s)
  | .button id s =>
    if id = .polished_blackstone_button then none else some (Component.Button.connectedDirection s)
  | _ => none

def Mounted (d : Layout) (v : View) : Prop :=
  (v.blockAt d.input).id = d.device ∧
  ∃ face, mountFace (v.blockAt d.input) = some face ∧ d.support.step face = d.input ∧
    v.sturdy d.support face = true

/-- A surface input can sit in a recess connected by air to the exterior. -/
def Exposed (d : Layout) (b : Box) (v : View) : Prop :=
  ∃ first last, d.input.Adjacent first ∧ v.blockAt first = .AIR ∧ ¬ b.Contains last ∧
    Relation.ReflTransGen (fun p q => p.Adjacent q ∧ v.blockAt q = .AIR) first last

def quartz : Block := .plain .quartz_block

/-- Positive depths are the front approach. During a transition there is no appearance test. -/
def Appears (d : Layout) (b : Box) (s : Phase) (v : View) : Prop :=
  (∀ p, d.panel p → s = .closed → v.blockAt p = quartz) ∧
  (∀ p, d.passage p → (s = .opened ∨ 0 < (d.localPos p).z) → ¬ v.visibleOrImpedingEntity p) ∧
  ∀ p, d.inDepth b p → (s = .opened ∨ 0 < (d.localPos p).z) →
    (d.passage p → v.blockAt p = .AIR) ∧
    (d.wall p → v.blockAt p = quartz)

/-- The filled-cavity experiment inserts ordinary stone outside the box, with the two rooms
joined by the passage, the fixed quartz lining, and the single input device left accessible.
Only default-Overworld build positions are affected. -/
def Exterior (d : Layout) (b : Box) (p : Pos) : Option Block := by
  exact if b.Contains p ∨ p = d.input ∨ PistonMotion.insideWorldBorder p = false ∨
      p.y < PistonMotion.minY ∨ PistonMotion.maxY < p.y then none
    else if d.passage p then some .AIR
    else if d.inDepth b p ∧ d.wall p then some quartz
    else some (.plain .stone)

inductive Installation | ordinary | contained deriving DecidableEq
inductive Harness | direct | repeater deriving DecidableEq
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

/-- The fixed interpretation of unmodified Java Edition 26.3, default Overworld. `State`
includes the entire causal state (inventories, entities/passengers, clocks, scheduled events
and RNG). `Choice` supplies legal environmental/timing choices, including ordinary player
movement in the passage and external activation of non-isolated components. No choice may
repair the door, replenish it or operate a second input. `survivalStep` is a legal build action
or game tick in this release. `enclose` changes only the specified exterior terrain, preserving
the installation's parts, block entities and entities. `tick` with `true` applies one physical
activation of the chosen harness. With `false` only normal gameplay elapses. -/
structure Java26_3 where
  State : Type
  Choice : Type
  ordinaryChoice : Choice
  survivalStart : State → Prop
  survivalStep : State → State → Prop
  enclose : State → (Pos → Option Block) → State
  view : State → View
  tick : Layout → Harness → Bool → Choice → State → Tick State

def Constructible (g : Java26_3) (s : g.State) : Prop :=
  ∃ w, g.survivalStart w ∧ Relation.ReflTransGen g.survivalStep w s

/-- For a settled opening every entity contribution counts; §4.2 exempts the region inside
the passage during closing, opening and while closed. Stable quartz lining and the external
input device never enlarge the box just by existing. -/
def Fits (d : Layout) (b : Box) (pol : EntityPolicy) (mode : Installation)
    (phase : Option Phase) (v : View) : Prop :=
  Mounted d v ∧ (∀ e ∈ v.entities, pol.admits e.1) ∧
  (mode = .contained →
    (∀ p block, Exterior d b p = some block →
      (phase = some .opened ∨ ¬ d.passage p) → v.blockAt p = block) ∧
    (∀ e ∈ v.entities, ∀ p, e.2.occupies p → (phase = some .opened ∨ ¬ d.passage p) →
      b.withLining p ∨ e.2.floatSection p)) ∧
  ∀ p, v.wiringCell p → p ≠ d.input → (phase = some .opened ∨ ¬ d.passage p) → b.Contains p

/-- A tick is observed at its intermediate events as well as its end. -/
def observations (g : Java26_3) (t : Tick g.State) : List View := t.during ++ [g.view t.after]

structure Run (S : Type) where
  last : S
  seen : List View
  moved : List Transport

/-- Exactly one activation on the first tick; all later ticks in the operation are idle.
The caller supplies every environmental choice, not a preferred sample. -/
def operate (g : Java26_3) (d : Layout) (h : Harness) (s : g.State)
    (first : Bool) : List g.Choice → Run g.State
  | [] => ⟨s, [], []⟩
  | c :: cs =>
    let t := g.tick d h first c s
    let tail := operate g d h t.after false cs
    ⟨tail.last, observations g t ++ tail.seen, t.moves ++ tail.moved⟩

/-- The concrete direct-input schedule in the existing engine. -/
def directSchedule (d : Layout) (face : Direction) (press : Bool) (n : ℕ) : Schedule :=
  if press then .first [.use d.input face] n else .idle n

/-- Lift a one-tick simulation on the supported fragment to an actual complete direct-input
run of the repository engine. The relation includes the complete Level needed for a following
input; every related step must stay within the engine's execution bounds. -/
theorem direct_run_of_simulation (g : Java26_3) (d : Layout) (face : Direction)
    (related : g.State → Level → Prop)
    (step : ∀ s l, related s l → ∀ press : Bool,
      let next := rules.stepWith (if press then [.use d.input face] else []) l
      next.overflow = false ∧ related (g.tick d .direct press g.ordinaryChoice s).after next)
    (n : ℕ) (s : g.State) (l : Level) (press : Bool) (h : related s l) :
    related (operate g d .direct s press (List.replicate n g.ordinaryChoice)).last
      (rules.runSchedule (directSchedule d face press n) l) := by
  induction n generalizing s l press with
  | zero => cases press <;> exact h
  | succ n ih =>
    have head : directSchedule d face press (n + 1) =
        (if press then [.use d.input face] else []) :: directSchedule d face false n := by
      cases press <;> rfl
    simp only [head, List.replicate_succ, operate, Rules.runSchedule_cons]
    exact ih (g.tick d .direct press g.ordinaryChoice s).after
      (rules.stepWith (if press then [.use d.input face] else []) l) false (step s l h press).2

assert_standard_axioms direct_run_of_simulation

def CarriesPanel (d : Layout) (target : Phase) (moves : List Transport) : Prop :=
  ∀ p, d.panel p → ∃ m ∈ moves, m.carried = quartz ∧
    (match target with | .opened => m.src | .closed => m.dst) = p

/-- A stable invariant for each side, closed under every idle tick and re-entered by the
opposite operation. The same resulting state continues into the next operation, however many
times the player interacts. `bound` is uniform in history, dwell and legal environment. -/
structure Works (g : Java26_3) (d : Layout) (b : Box) (pol : EntityPolicy) (h : Harness)
    (mode : Installation) (bound : Phase → ℕ) (initial : Phase) (w : g.State)
    (ready : Phase → g.State → Prop) : Prop where
  start : ready initial w
  stable : ∀ s l, ready s l → Appears d b s (g.view l) ∧ Fits d b pol mode (some s) (g.view l) ∧
    (mode = .ordinary → Exposed d b (g.view l))
  wait : ∀ s l c, ready s l →
    let t := g.tick d h false c l
    ready s t.after ∧ ∀ v ∈ observations g t, Appears d b s v ∧ Fits d b pol mode (some s) v
  toggle : ∀ s l (cs : List g.Choice), ready s l → cs.length = bound s.other + 1 →
    let r := operate g d h l true cs
    ready s.other r.last ∧ CarriesPanel d s.other r.moved ∧ ∀ v ∈ r.seen, Fits d b pol mode none v

/-- The survival build `w` is the door `d` in the box `b`, with the deadlines `bound`. Both
experiments start with this same build: for every harness of the input standard it works as
built and enclosed in the filled exterior. This is the part of `Admissible` that is about one
build; the speed statements of `SemiSeamless3x3Speed.lean` time the build that it names. -/
def Built (g : Java26_3) (std : InputStandard) (pol : EntityPolicy) (d : Layout) (b : Box)
    (w : g.State) (bound : Phase → ℕ) : Prop :=
  Constructible g w ∧
    ∀ h, std.requires h → ∀ mode : Installation,
      let installed := match mode with
        | .ordinary => w
        | .contained => g.enclose w (Exterior d b)
      ∃ ready, Works g d b pol h mode bound .opened installed ready

/-- Both experiments start with the same survival build. A single cavity encloses all moves
and waits. The enclosure is fitted while open. Fixed frame and exempt hallway cells can
lie outside it; the complete doorway plane is still checked. -/
def Admissible (g : Java26_3) (std : InputStandard) (pol : EntityPolicy) (d : Layout)
    (b : Box) : Prop :=
  (∀ p, b.Contains p → PistonMotion.insideWorldBorder p = true ∧
    PistonMotion.minY ≤ p.y ∧ p.y ≤ PistonMotion.maxY) ∧
  b.Contains d.support ∧ d.input.Adjacent d.support ∧
  ∃ (w : g.State) (bound : Phase → ℕ), Built g std pol d b w bound

def Achievable (g : Java26_3) (std : InputStandard) (pol : EntityPolicy) (n : ℕ) : Prop :=
  ∃ d b, Admissible g std pol d b ∧ b.volume = n

/-- Attainment and a universal lower bound in the same fixed game and record category. -/
def ExactMinimum (g : Java26_3) (std : InputStandard) (pol : EntityPolicy) (n : ℕ) : Prop :=
  IsLeast {v | Achievable g std pol v} n

/-- The interpretation of unmodified Java Edition 26.3 that the record statements are about:
the states, legal choices, survival steps, enclosure, projection and game tick of the real game,
as the docstring of `Java26_3` describes them. **Not constructed yet.** It is a placeholder
that stands on `sorryAx`: Lean knows nothing about it, so before it is defined only what holds
in every interpretation can be proved about it, and every declaration that mentions it depends
on `sorryAx`. The executable model of this repository covers a part of the game only
(`docs/semi-seamless-3x3.md`, "Proof boundary"). -/
noncomputable def vanilla : Java26_3 := sorry

/-- **With entities allowed, the least contained volume of a regular semi-seamless 3×3 piston
door in the real game is 55 blocks**, for the record input standard. Stated, not proved: a
proof needs `vanilla`, a 55-block door with its survival construction, and the exclusion of
every smaller box (`minimum_iff`). -/
theorem allowed55 : ExactMinimum vanilla .record .allowed 55 := sorry

/-- **Without entities, the least contained volume of a regular semi-seamless 3×3 piston door
in the real game is 56 blocks**, for the record input standard: the smallest no-entity door.
Stated, not proved: a proof needs `vanilla`, a 56-block door with its survival construction,
and the exclusion of every smaller box (`minimum_iff`). -/
theorem noEntities56 : ExactMinimum vanilla .record .noEntities 56 := sorry

end Redstone.Contraption.SemiSeamless3x3
