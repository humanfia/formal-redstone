import RedstoneSpecs.Mathlib
import RedstoneCore.Game.Basic

/-!
# Regular semi-seamless 3×3 piston doors

The vertical quartz category of §§2.1, 3 and 4.2 of the community rules, in the lightest form that
keeps the records meaningful. The interpretation of the game (`Game`,
`RedstoneCore/Game/Basic.lean`) is fixed *before* quantifying over builds; every definition here is
stated for an arbitrary interpretation `g`, and `ExactMinimum g n` is the volume record in `g`. The
interpretation the open problems are about is `core` (`RedstoneCore/Game/Core.lean`), the sound but
incomplete subset of the real game that the model covers; the statements are in
`RedstoneTheorems/SemiSeamlessPistonDoor3x3InLessThan56BlocksExists.lean` and
`RedstoneTheorems/SemiSeamlessPistonDoor3x3FasterThanRecordExists.lean`. A theorem about
every `g` would be false, because an interpretation in which nothing can be built has no admissible
door. The speed category of §4.3 is in `Speed.lean`.

## Input and entities

The input device of a door is `Layout.input` (`InputDevice`, `RedstoneCore/Game/Basic.lean`), on an
input block that lies in the box (`Admissible`); `Built` asks that the door work with player and
with repeater input. The cells that the device occupies in each input mode are not circuitry
(`Fits`, `InputDevice.UsedCell`), and the filled exterior leaves all of them open. The views have no entities (`core` has none), so every
door counts as a door without entities.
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

/-- A cell of the box holds every part of the circuitry, except the cells that the input device
occupies with the input mode `m` (`InputDevice.UsedCell`) and the quartz of the fixed lining. In
the filled-cavity experiment the exterior must also stay as it was filled.

The passage outside the box is not exempt, in any phase: a door that puts a block or a piston
head into the hallway outside its box, even while it is closed, does not fit. The community
rules (§4.2) exempt the hallway for entities outside the stable open state; whether they do so
for blocks is not settled here, and the stricter reading only removes doors, so the existence
statements stay sound. -/
def Fits (d : Layout) (b : Box) (mode : Installation) (m : InputMode) (v : View) : Prop :=
  (mode = .contained → ∀ p block, Exterior d b p = some block → v.blockAt p = block) ∧
  ∀ p, v.wiringCell p → ¬ d.input.UsedCell m p → ¬ (d.lining b p ∧ v.blockAt p = quartz) →
    b.Contains p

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
  stable : ∀ s l, ready s l → Appears d b s (g.view l) ∧ Fits d b mode m (g.view l)
  wait : ∀ s l c, ready s l →
    let t := g.tick d.input m false c l
    ready s t.after ∧ ∀ v ∈ observations g t, Appears d b s v ∧ Fits d b mode m v
  toggle : ∀ s l (cs : List g.Choice), ready s l → cs.length = bound s.other + 1 →
    let r := operate g d.input m l true cs
    ready s.other r.last ∧ CarriesPanel d s.other r.moved ∧ ∀ v ∈ r.seen, Fits d b mode m v

/-- The installation of the build `w` for the experiment `mode`, with its input device set up
for the input mode `m`: as built, or with the exterior filled. -/
def installed (g : Game) (d : Layout) (b : Box) (w : g.State) (m : InputMode) :
    Installation → g.State
  | .ordinary => g.attach d.input m w
  | .contained => g.enclose (g.attach d.input m w) (Exterior d b)

/-- The build `w` is the door `d` in the box `b`, with the deadlines `bound`: it can be built,
and it works both as built and enclosed in the filled exterior, with player input and with
repeater input. This is the part of
`Admissible` that is about one build; the speed statements of `Speed.lean` time
the build that it names. -/
def Built (g : Game) (d : Layout) (b : Box) (w : g.State) (bound : Phase → ℕ) : Prop :=
  g.buildable w ∧ ∀ (m : InputMode) (mode : Installation), ∃ ready,
    Works g d m b mode bound .opened (installed g d b w m mode) ready

/-- A single cavity encloses all moves and waits. The input block is in it, so that the device
has "constant block support by any block inside the volume" (rules, §3). The fixed frame can
lie outside it; the complete doorway plane is still checked. -/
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
