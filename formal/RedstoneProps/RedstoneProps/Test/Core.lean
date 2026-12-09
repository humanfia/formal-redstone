import RedstoneProps.Spec.Core

/-!
# Sanity checks of `core`

Small facts about the interpretation `core`, checked by evaluation (`decide`, `rfl`) or by a
short proof: what the view of a state outside the subset shows, what a build written directly
is, what the enclosure keeps and replaces, and how an activation sets the input.
-/

namespace Redstone.Spec.SemiSeamless3x3.Test

open Redstone.Spec.SemiSeamless3x3

/-! ### Outside the subset nothing holds -/

/-- No box holds the circuitry of the view of a state outside the subset. -/
example (d : Layout) (b : Box) (mode : Installation) (phase : Option Phase) :
    ¬ Fits d b mode phase (core.view none) := by
  intro ⟨_, hbox⟩
  -- a cell east of the box and of the input, below the passage
  let p : Pos := ⟨|b.hi.x| + |d.input.x| + 1, d.origin.y - 5, 0⟩
  have hp : ¬ b.Contains p := by
    simp only [p, Box.Contains]
    intro h
    have := abs_nonneg d.input.x
    have := le_abs_self b.hi.x
    omega
  have hne : p ≠ d.input := by
    intro h
    have hx := congrArg Pos.x h
    simp only [p] at hx
    have := abs_nonneg b.hi.x
    have := le_abs_self d.input.x
    omega
  have hpass : ¬ d.passage p := by
    simp only [Layout.passage, Layout.localPos, span3, p]
    cases d.front <;> simp <;> omega
  exact hp (hbox p trivial hne (by simp [core, Core.view, Core.outside, quartz]) (Or.inr hpass))

example (d : Layout) (b : Box) (s : Phase) : ¬ Appears d b s (core.view none) := by
  intro ⟨hpanel, hdepth⟩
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

/-- Nothing comes after a state outside the subset. -/
example (d : Layout) (act : Bool) : (core.tick d act () none).after = none := rfl

/-! ### A build written directly -/

/-- A concrete door frame: hallway facing south at the origin, input at `(5, 1, 1)`, in the box
from `(-1, -1, 0)` to `(4, 3, 2)`. -/
def layout : Layout := ⟨⟨0, 0, 0⟩, .south, ⟨5, 1, 1⟩⟩

def box : Box := ⟨⟨-1, -1, 0⟩, ⟨4, 3, 2⟩, by decide⟩

/-- The build: two quartz blocks, written directly. -/
def world : World := World.ofList [(⟨-1, 1, 1⟩, quartz), (⟨4, 1, 1⟩, quartz)]

example : core.buildable (some (Core.build world)) := ⟨world, rfl⟩

example : (core.view (some (Core.build world))).blockAt ⟨4, 1, 1⟩ = quartz := by decide
example : (core.view (some (Core.build world))).blockAt ⟨5, 1, 1⟩ = .AIR := by decide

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

def enclosed : Option Level :=
  core.enclose (some (Core.build world)) (Exterior layout box)

-- the cavity keeps the installation
example : (core.view enclosed).blockAt ⟨-1, 1, 1⟩ = quartz := by decide
example : (core.view enclosed).blockAt ⟨4, 1, 1⟩ = quartz := by decide
-- the input cell stays open, in the region
example : (core.view enclosed).blockAt ⟨5, 1, 1⟩ = .AIR := by decide
-- outside the box: stone, the passage of the hallway is air, its walls are quartz
example : (core.view enclosed).blockAt ⟨6, 1, 1⟩ = .plain .stone := by decide
example : (core.view enclosed).blockAt ⟨1, 1, 5⟩ = .AIR := by decide
example : (core.view enclosed).blockAt ⟨-1, 1, -1⟩ = .plain .stone := by decide

/-! ### An activation sets and clears the signal at the input -/

example : ((Core.activate layout (Core.build world)).map (·.blockAt ⟨5, 1, 1⟩)) =
    some Core.signal := by decide

example : (((Core.activate layout (Core.build world)).bind (Core.activate layout)).map
    (·.blockAt ⟨5, 1, 1⟩)) = some .AIR := by decide

end Redstone.Spec.SemiSeamless3x3.Test
