import RedstoneProps.Spec.Core

/-!
# Sanity checks of `core`

Small facts about the interpretation `core`, checked by evaluation (`decide`, `rfl`) or by a
short proof: what the view of a state outside the subset shows, what the enclosure keeps and
replaces, and how the repeater harness is equipped.
-/

namespace Redstone.Spec.SemiSeamless3x3.Test

open Redstone.Spec.SemiSeamless3x3

/-! ### Outside the subset nothing holds -/

example (d : Layout) (h : Harness) : ¬ Mounted d h (core.view none) := by
  cases h <;> simp [Mounted, core, Core.view, Core.outside, RepeaterInto, mountFace]

example (d : Layout) (b : Box) (h : Harness) (pol : EntityPolicy) (mode : Installation)
    (phase : Option Phase) : ¬ Fits d b h pol mode phase (core.view none) := by
  intro hf
  cases h <;> simp [Fits, Mounted, core, Core.view, Core.outside, RepeaterInto, mountFace] at hf

example (d : Layout) (b : Box) (s : Phase) : ¬ Appears d b s (core.view none) := by
  intro ⟨hpanel, _, hdepth⟩
  -- the origin is a cell of the panel, at depth 0, so in the measured depth
  let p : Pos := d.origin
  have hp : d.panel p ∧ d.inDepth b p := by
    simp only [p, Layout.panel, Layout.passage, Layout.inDepth, Layout.localPos, span3]
    cases d.front <;> simp
  cases s with
  | closed =>
    have := hpanel p hp.1 rfl
    simp [core, Core.view, Core.outside, quartz] at this
  | opened =>
    have := (hdepth p hp.2 (Or.inl rfl)).1 hp.1.1
    simp [core, Core.view, Core.outside, Block.AIR] at this

/-! ### The empty overworld -/

example : core.survivalStart (some Core.start) := rfl

example : (core.view (some Core.start)).blockAt ⟨3, 0, 7⟩ = .AIR := by decide

-- the ground is stone, and background: not part of any build
example : (core.view (some Core.start)).blockAt ⟨3, -1, 7⟩ = .plain .stone := by decide

example : ¬ (core.view (some Core.start)).wiringCell ⟨3, -1, 7⟩ :=
  fun ⟨h, _⟩ => absurd h (by decide)

example : ¬ (core.view (some Core.start)).wiringCell ⟨3, 0, 7⟩ :=
  fun ⟨_, h⟩ => h (by decide)

/-- Nothing comes after a state outside the subset. -/
example (d : Layout) (h : Harness) (act : Bool) : (core.tick d h act () none).after = none := rfl

/-! ### The enclosure replaces the exterior and keeps everything else -/

/-- In general: every cell reads the block of `ext` where it gives one, and the block of the
level elsewhere. -/
example (l : Level) (ext : Pos → Option Block) (p : Pos) :
    (core.view (core.enclose (some l) ext)).blockAt p = (ext p).getD (l.blockAt p) := by
  simp only [core, Core.enclose, Core.view, Core.viewOf, Option.map_some, Level.blockAt]
  cases ext p <;> simp

/-- A cell that the exterior gives leaves the region, so that no reaction can change it, and
it is not circuitry. -/
example (l : Level) (ext : Pos → Option Block) (p : Pos) (b : Block) (h : ext p = some b) :
    ¬ (core.view (core.enclose (some l) ext)).wiringCell p := by
  simp [core, Core.enclose, Core.view, Core.viewOf, h]

/-- A concrete door: hallway facing south at the origin, lever at `(5, 1, 1)` on the east face
of its support at `(4, 1, 1)`, in the box from `(-1, -1, 0)` to `(4, 3, 2)`. -/
def layout : Layout := ⟨⟨0, 0, 0⟩, .south, ⟨5, 1, 1⟩, ⟨4, 1, 1⟩, .lever⟩

def box : Box := ⟨⟨-1, -1, 0⟩, ⟨4, 3, 2⟩, by decide⟩

/-- The lever of the layout, on the east face of its support, switched off. -/
def lever : Block := .lever ⟨.wall, .east, false⟩

/-- The build: a quartz block in the box, the support, and the lever. -/
def build : Level :=
  { Core.start with
    world := World.ofList [(⟨-1, 1, 1⟩, quartz), (⟨4, 1, 1⟩, quartz), (⟨5, 1, 1⟩, lever)] }

def enclosed (h : Harness) : Option Level :=
  core.enclose (core.equip layout h (some build)) (Exterior layout box h)

-- the cavity keeps the installation
example : (core.view (enclosed .direct)).blockAt ⟨-1, 1, 1⟩ = quartz := by decide
example : (core.view (enclosed .direct)).blockAt ⟨4, 1, 1⟩ = quartz := by decide
-- the input device stays, and in the region
example : (core.view (enclosed .direct)).blockAt ⟨5, 1, 1⟩ = lever := by decide
-- outside the box: stone, the passage of the hallway is air, its walls are quartz
example : (core.view (enclosed .direct)).blockAt ⟨6, 1, 1⟩ = .plain .stone := by decide
example : (core.view (enclosed .direct)).blockAt ⟨1, 1, 5⟩ = .AIR := by decide
example : (core.view (enclosed .direct)).blockAt ⟨-1, 1, 3⟩ = .plain .stone := by decide
example : (core.view (enclosed .direct)).blockAt ⟨-1, 1, -1⟩ = .plain .stone := by decide
example : (core.view (enclosed .direct)).blockAt ⟨3, 1, 1⟩ = .AIR := by decide

-- the direct harness: the lever is mounted on a sturdy face of its support
example : Mounted layout .direct (core.view (enclosed .direct)) :=
  ⟨by decide, .east, by decide, by decide, by decide⟩

/-! ### The repeater harness -/

example : layout.driver = ⟨6, 1, 1⟩ := rfl

example : Core.repeaterFacing layout = some .east := rfl

-- the lever is replaced by a repeater that reads from the driver and outputs into the support
example : (core.view (core.equip layout .repeater (some build))).blockAt ⟨5, 1, 1⟩ =
    .repeater ⟨0, .east, false, false⟩ := by decide
example : Mounted layout .repeater (core.view (enclosed .repeater)) :=
  (by decide : RepeaterInto layout ((core.view (enclosed .repeater)).blockAt layout.input))
-- the driver cell stays open in the filled exterior
example : Exterior layout box .repeater ⟨6, 1, 1⟩ = none := by decide
example : Exterior layout box .direct ⟨6, 1, 1⟩ = some (.plain .stone) := by decide

/-- A switched-on lever becomes a powered repeater with its redstone block behind it. -/
example : (core.view (core.equip layout .repeater
    (some { build with world := build.world.set ⟨5, 1, 1⟩ (.lever ⟨.wall, .east, true⟩) }))).blockAt
      ⟨6, 1, 1⟩ = .plain .redstone_block := by decide

end Redstone.Spec.SemiSeamless3x3.Test
