import RedstoneProps.Spec.SemiSeamless3x3
import Redstone.Mechanics.Input

/-!
# The subset of the game that the model covers

`core` is the interpretation of the game (`Game`) that the open problems are about. It is
built from the model of `formal/Redstone`, which covers a part of Java Edition 26.3 exactly and
leaves the rest out: a state is a level of the model, or `none` once something happened that the
model does not reproduce (`formal/Redstone/DESIGN.md`, §1). `core` is a definition, computable
and without `sorry`.

**What carries over to the real game.** Under the trust assumption of the subset
(`formal/Redstone/TRUST.md`: when the model answers, its answer is the game's), a run of `core`
that stays in the subset is a run of the real game. So statements that some door exists
(`Achievable`, `Attains`, the two open problems) carry over from `core` to the real game: the
witness is a door of the real game. Lower bounds (`ExactMinimum`, `ExactFastest`) do not: they
range over the doors of the subset only, and a door outside it may be smaller or faster.

**A state outside the subset fails everything.** The view of `none` (`Core.outside`) is solid
stone, every cell of which is circuitry: no cell is air or quartz, and every cell lies outside
any box. So no predicate that the specification asks of a working door holds of it, and a door
that leaves the subset at any moment of its operation is not a door of `core`. Nothing is
guessed.

## The fields

* `State := Option Level`, `Choice := Unit`: the palette of the model has no block that reacts to
  entities, so the environment has nothing to choose (`formal/Redstone/DESIGN.md`, §5.3).
* `buildable`: any world written directly, as `/setblock` writes it (`Core.build`): the blocks of
  the world in the build space, air around them, nothing pending. Drops are forbidden from the
  start (`DropMode.forbid`): an item in the hallway would be an entity the model does not have.
* `enclose s ext`: the cells where `ext` gives a block leave the region and read that block as
  background, which no reaction can change; every other cell is unchanged (`Core.enclose`).
* `view`: the blocks of the level, and as circuitry every cell of the region that is not air
  (`Core.viewOf`). The fixed quartz lining and the input cell are cells of the installation too;
  `Fits` exempts them, since which cells they are depends on the layout.
* `tick`: the observations left from earlier are dropped, the signal of an activation arrives if
  asked (`Core.activate`: a block of redstone appears in the input cell, or disappears from it,
  as a mechanism far away would set it), and one game tick runs. The views of `during` are the
  blocks after each block event; the moving blocks the pistons installed are `pistonLoads`; the
  level after the tick has its observations taken, so that a circuit at rest is a fixed point
  (`Core.tick`).
-/

namespace Redstone.Spec.SemiSeamless3x3

namespace Core

/-- The view of a level of the subset: its blocks, and as circuitry every cell of the region
that is not air. Cells outside the region are background: the filled exterior of the contained
experiment, or the air around a build. -/
def viewOf (l : Level) : View where
  blockAt := l.blockAt
  wiringCell := fun p => l.region p = true ∧ l.world.blockAt p ≠ .AIR

/-- The view of a state outside the subset: solid stone, every cell of which is circuitry. No
cell is air or quartz, so it satisfies none of `Fits`, `Appears`, `Clear` and `Shut`. -/
def outside : View where
  blockAt := fun _ => .plain .stone
  wiringCell := fun _ => True

/-- The view of a state. -/
def view : Option Level → View
  | none => outside
  | some l => viewOf l

/-- The level of a build written directly: the blocks of `w` in the build space, air around
them, nothing pending, drops forbidden. -/
def build (w : World) : Level := { Level.ofWorld w with drops := .forbid }

/-- The states a build may start from: a world written directly. -/
def buildable (s : Option Level) : Prop := ∃ w, s = some (build w)

/-- The cells where `ext` gives a block leave the region and read that block as background;
every other cell, and everything else of the level, is unchanged. -/
def enclose (s : Option Level) (ext : Pos → Option Block) : Option Level :=
  s.map fun l => { l with
    region := fun p => (ext p).isNone && l.region p
    background := fun p => (ext p).getD (l.background p) }

/-- The block that carries the signal of the input. -/
def signal : Block := .plain .redstone_block

/-- The signal of an activation arrives at the input of `d`: a block of redstone is set in the
input cell if it is empty, and removed if it is there (`Level.setBlock` with the usual flags).
Anything else in the input cell leaves the subset. -/
def activate (d : Layout) (l : Level) : Option Level :=
  if l.blockAt d.input = signal then l.input (.set d.input .AIR)
  else if l.blockAt d.input = .AIR then l.input (.set d.input signal)
  else none

/-- One game tick of a door at work, with an activation first if `act`. -/
def tick (d : Layout) (act : Bool) : Option Level → Tick (Option Level)
  | none => ⟨none, [], []⟩
  | some l =>
    let l := l.takeObservations.1
    match (if act then activate d l else some l).bind Level.step with
    | none => ⟨none, [], []⟩
    | some l' =>
      let (rest, obs) := l'.takeObservations
      ⟨some rest, obs.observed.map fun w => viewOf { rest with world := w }, obs.pistonLoads⟩

end Core

/-- The sound but incomplete subset of Java Edition 26.3 that `formal/Redstone` models, as an
interpretation of the game. See the module docstring for each field, and for what carries over
to the real game: statements that a door exists do, lower bounds do not. -/
def core : Game where
  State := Option Level
  Choice := Unit
  ordinaryChoice := ()
  buildable := Core.buildable
  enclose := Core.enclose
  view := Core.view
  tick d act _ s := Core.tick d act s

end Redstone.Spec.SemiSeamless3x3
