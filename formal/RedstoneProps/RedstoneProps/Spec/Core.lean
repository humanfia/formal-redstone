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

**A state outside the subset fails everything.** The view of `none` (`Core.view`) is solid
stone, every cell of which is circuitry: no device is mounted, no cell is air or quartz. So no
predicate that the specification asks of a working door holds of it, and a door that leaves the
subset at any moment of its operation is not a door of `core`. Nothing is guessed.

## The fields

* `State := Option Level`, `Choice := Unit`: the palette of the model has no block that reacts to
  entities, so the environment has nothing to choose (`formal/Redstone/DESIGN.md`, §5.3).
* `survivalStart`: an empty overworld on flat stone ground (`Core.start`): air from `y = 0` up to
  the top of the build space, nothing pending, and stone below. A survival player can clear a
  space to air and lay stone ground under it, so this is a legal start, and a door built there
  does not depend on what was there before. The ground is there so that the first block has
  something to be placed against. It is background: it lies outside the region, no reaction
  changes it, and a door that would change it (dig into it, push into it) leaves the subset.
  So the bedrock layers at the bottom of the world are never involved. Drops are not tracked
  (`DropMode.ignore`): during construction a dropped item is collected or despawns, and no block
  of the palette reacts to it.
* `survivalStep`: a survival player places a block (`PlaceAction.Valid`), breaks one, or a game
  tick passes (`Core.SurvivalStep`). The rules do not ask for survival; they forbid a build that
  needs cheats (§3.5), so a construction is a history of a player's actions, not states written
  directly. A creative player places the same states; the one creative move left out (breaking a
  piston head with its base) only makes the construction stricter.
* `enclose s ext`: the cells where `ext` gives a block leave the region and read that block as
  background, which no reaction can change; every other cell is unchanged (`Core.enclose`).
* `equip`: the direct harness is the device itself. The repeater harness replaces the device by
  a repeater of delay 1 pointing into the support, powered as the device was, and puts a
  redstone block behind it when it is powered (`Core.equipRepeater`).
* `view`: the blocks of the level, no entities, sturdiness from `Level.supportAttrs?`, and as
  circuitry every cell of the region that is not air (`Core.viewOf`). The fixed quartz lining
  and the harness are cells of the installation too; `Fits` exempts them, since which cells they
  are depends on the layout and the harness, which a view does not know.
* `tick`: drops are forbidden from now on (`DropMode.forbid`): the door is at work, and an item in
  the hallway would be an entity the model does not have. Then the observations left from
  earlier are dropped, the harness is activated if asked, and one game tick runs. The views of
  `during` are the blocks after each block event (the block entities of the middle of a tick
  are not recorded, so these views read sturdiness from the block states alone, under which a
  `moving_piston` supports nothing); the moving blocks the pistons installed are
  `pistonLoads`; the level after the tick has its observations taken, so that a circuit at rest
  is a fixed point (`Core.tick`).
-/

namespace Redstone.Spec.SemiSeamless3x3

namespace Core

/-- The view of a level of the subset: its blocks, no entities, the faces that are sturdy
(none where the model has no answer, a `moving_piston` with its block entity), and as circuitry
every cell of the region that is not air. Cells outside the region are background: the filled
exterior of the contained experiment, or the air around an ordinary build. -/
def viewOf (l : Level) : View where
  blockAt := l.blockAt
  entities := []
  wiringCell := fun p => l.region p = true ∧ l.world.blockAt p ≠ .AIR
  sturdy := fun p dir =>
    match l.supportAttrs? p with
    | some a => a.isFaceSturdy dir
    | none => false

/-- The view of a state outside the subset: solid stone, every cell of which is circuitry. No
device or repeater is mounted, no cell is air or quartz, so it satisfies none of `Mounted`,
`Fits`, `Appears`, `Clear` and `Shut`. -/
def outside : View where
  blockAt := fun _ => .plain .stone
  entities := []
  wiringCell := fun _ => True
  sturdy := fun _ _ => false

/-- The view of a state. -/
def view : Option Level → View
  | none => outside
  | some l => viewOf l

/-- The top of the ground of the start: the cells below `y = 0` are stone. -/
def groundY : Int := 0

/-- The start of a survival construction: an empty overworld on flat stone ground. The region
is the build space from `groundY` up; below it the background is stone, above it air. Drops are
not tracked. -/
def start : Level :=
  { Level.empty with
    region := fun p => inBuildRegion p && decide (groundY ≤ p.y)
    background := fun p => if p.y < groundY then .plain .stone else .AIR
    drops := .ignore }

/-- One step of a survival construction from the level `l`. Each step may leave the subset
(`none`); nothing can be built from there. -/
inductive SurvivalStep (l : Level) : Option Level → Prop
  /-- A survival player places a block. -/
  | place (a : PlaceAction) : a.Valid → SurvivalStep l (l.input (.place a))
  /-- A survival player breaks a block. -/
  | «break» (p : Pos) : SurvivalStep l (l.input (.break p))
  /-- A game tick passes. -/
  | tick : SurvivalStep l l.step

/-- One step of a survival construction. -/
def survivalStep : Option Level → Option Level → Prop
  | some l, s' => SurvivalStep l s'
  | none, _ => False

/-- The cells where `ext` gives a block leave the region and read that block as background;
every other cell, and everything else of the level, is unchanged. -/
def enclose (s : Option Level) (ext : Pos → Option Block) : Option Level :=
  s.map fun l => { l with
    region := fun p => (ext p).isNone && l.region p
    background := fun p => (ext p).getD (l.background p) }

/-- The facing of the repeater of the harness: the horizontal direction from the support to the
input, so that the repeater reads from the driver and outputs into the support. None when the
support is not beside the input. -/
def repeaterFacing (d : Layout) : Option HorizontalDirection :=
  HorizontalDirection.all.find? fun f => decide (d.support.step f.toDirection = d.input)

/-- Whether the lever or button at the input is powered. -/
def devicePowered : Block → Option Bool
  | .lever s => some s.powered
  | .button _ s => some s.powered
  | _ => none

/-- Replaces the device at the input by the repeater of the harness, as a command would (no
updates): a repeater of delay 1, unlocked, powered as the device was, pointing into the
support; when it is powered, a redstone block is put behind it at `Layout.driver`, which must
be air. Leaves the subset when there is no device at the input, the support is not beside the
input, or the driver cell is taken or outside the region. -/
def equipRepeater (d : Layout) (l : Level) : Option Level := do
  let facing ← repeaterFacing d
  let powered ← devicePowered (l.blockAt d.input)
  if l.blockAt d.driver ≠ .AIR then none
  let l ← l.setBlockRaw? d.input (.repeater ⟨0, facing, false, powered⟩)
  if powered then l.setBlockRaw? d.driver (.plain .redstone_block) else
    if l.region d.driver then some l else none

/-- Installs the harness. -/
def equip (d : Layout) : Harness → Option Level → Option Level
  | .direct, s => s
  | .repeater, s => s.bind (equipRepeater d)

/-- One physical activation of the harness. `direct`: the player uses the device (a lever
toggles, a button is pressed; the face clicked does not matter for either). `repeater`: the
redstone block behind the repeater is placed if the cell is air and removed if it is there,
as the harness sets blocks (`Level.setBlock` with the usual flags, which drops nothing). -/
def activate (d : Layout) : Harness → Level → Option Level
  | .direct, l => l.input (.use d.input .up)
  | .repeater, l =>
    if l.blockAt d.driver = .plain .redstone_block then l.input (.set d.driver .AIR)
    else if l.blockAt d.driver = .AIR then l.input (.set d.driver (.plain .redstone_block))
    else none

/-- One game tick of a door at work, with an activation of the harness first if `act`. -/
def tick (d : Layout) (h : Harness) (act : Bool) : Option Level → Tick (Option Level)
  | none => ⟨none, [], []⟩
  | some l =>
    let l := ({ l with drops := .forbid } : Level).takeObservations.1
    match (if act then activate d h l else some l).bind Level.step with
    | none => ⟨none, [], []⟩
    | some l' =>
      let (rest, obs) := l'.takeObservations
      -- The block entities of the middle of the tick are not recorded: these views read
      -- sturdiness from the block states alone, under which a `moving_piston` supports nothing.
      ⟨some rest,
        obs.observed.map fun w => viewOf { rest with world := w, blockEntities := .empty },
        obs.pistonLoads⟩

end Core

/-- The sound but incomplete subset of Java Edition 26.3 that `formal/Redstone` models, as an
interpretation of the game. See the module docstring for each field, and for what carries over
to the real game: statements that a door exists do, lower bounds do not. -/
def core : Game where
  State := Option Level
  Choice := Unit
  ordinaryChoice := ()
  survivalStart s := s = some Core.start
  survivalStep := Core.survivalStep
  enclose := Core.enclose
  equip := Core.equip
  view := Core.view
  tick d h act _ s := Core.tick d h act s

end Redstone.Spec.SemiSeamless3x3
