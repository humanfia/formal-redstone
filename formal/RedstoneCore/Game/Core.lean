import RedstoneCore.Game.Basic
import RedstoneCore.Mechanics.Input

/-!
# The subset of the game that the model covers

`core` is the interpretation of the game (`Game`) that the open problems are about. It is
built from the model (the rest of `RedstoneCore`), which covers a part of Java Edition 26.3
exactly and leaves the rest out: a state is a level of the model, or `none` once something happened that the
model does not reproduce (`formal/DESIGN.md`, §1). `core` is a definition, computable
and without `sorry`.

**What carries over to the real game.** Under the trust assumption of the subset
(`formal/TRUST.md`: when the model answers, its answer is the game's), a run of `core`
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
  entities, so the environment has nothing to choose (`formal/DESIGN.md`, §5.3).
* `buildable`: any world written directly, as `/setblock` writes it (`Core.build`): the blocks of
  the world in the build space, air around them, nothing pending. Drops are forbidden from the
  start (`DropMode.forbid`): an item in the hallway would be an entity the model does not have.
* `enclose s ext`: the cells where `ext` gives a block leave the region and read that block as
  background, which no reaction can change; every other cell is unchanged (`Core.enclose`).
* `attach i m s`: the input device `i` written into the level directly, as `/setblock` writes
  it (`Core.attach`). With player input it is the device itself, attached to the input block.
  With repeater input it is a repeater of one redstone tick pointing into the input block (a
  device on its side) or redstone dust on it (a device on top), with the same kind of device
  beside, on a block of stone, to feed it; a device under the input block has no repeater input
  and leaves the subset.
* `view`: the blocks of the level, as circuitry every cell of the region that is not air, and
  the block entity of every `moving_piston` cell (`Core.viewOf`). The fixed quartz lining and the cells of the input device are cells of the
  installation too; `SemiSeamless3x3.Fits` exempts them, since which cells they are depends on
  the layout.
* `tick`: the observations left from earlier are dropped, the device is used if asked
  (`Core.activate`: with player input the device, with repeater input the device that feeds the
  repeater; `Input.use`, between two game ticks, as the game handles a click), and one game
  tick runs. The views of `during` are the
  blocks after each block event; the moving blocks the pistons installed are `pistonLoads`; the
  level after the tick has its observations taken, so that a circuit at rest is a fixed point
  (`Core.tick`).
-/

namespace Redstone.Spec

namespace Core

/-- The view of a level of the subset: its blocks, and as circuitry every cell of the region
that is not air. Cells outside the region are background: the filled exterior of the contained
experiment, or the air around a build. -/
def viewOf (l : Level) : View where
  blockAt := l.blockAt
  wiringCell := fun p => l.region p = true ∧ l.world.blockAt p ≠ .AIR
  moving := fun p =>
    if (l.blockAt p).is .moving_piston then
      match l.blockEntities p with
      | some (.piston d) => some d
      | _ => none
    else none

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

/-- An input device of kind `k` attached in the direction `f` (from the device to the block that
supports it): on the floor (`down`), the ceiling (`up`) or a wall. -/
def device (k : InputKind) (f : Direction) : Block :=
  let (face, facing) : AttachFace × HorizontalDirection :=
    match f with
    | .down => (.floor, .north)
    | .up => (.ceiling, .north)
    | .north => (.wall, .south)
    | .south => (.wall, .north)
    | .west => (.wall, .east)
    | .east => (.wall, .west)
  match k with
  | .lever => .lever ⟨face, facing, false⟩
  | .stoneButton => .button .stone_button ⟨face, facing, false⟩
  | .woodenButton => .button .oak_button ⟨face, facing, false⟩

/-- The blocks of the input device `i` for the input mode `m`, as they are written; `none`
for repeater input to a device under the input block. -/
def inputBlocks (i : InputDevice) : InputMode → Option (List (Pos × Block))
  | .player => some [(i.pos, device i.kind i.face)]
  | .repeater =>
    let feed := [(i.feedPos, device i.kind i.feedDir), (i.supportPos, .plain .stone)]
    match i.face, HorizontalDirection.ofDirection? i.feedDir with
    | .up, _ | _, none => none
    | .down, some h =>
      -- dust on the input block, in a line towards the feeding device
      let side (e : HorizontalDirection) : RedstoneSide :=
        if e = h || e = h.opposite then .side else .none
      some ((i.pos, .redstoneWire ⟨side .east, side .north, 0, side .south, side .west⟩) :: feed)
    | _, some h =>
      -- a repeater pointing into the input block: its `facing` is towards its input
      some ((i.pos, .repeater ⟨0, h, false, false⟩) :: feed)

/-- The input device `i` set up on a level for the input mode `m`, written directly. -/
def attach (i : InputDevice) (m : InputMode) : Option Level → Option Level
  | none => none
  | some l => do
    let bs ← inputBlocks i m
    bs.foldlM (fun l (p, b) => l.setBlockRaw? p b) l

/-- The cell of the device that an activation uses. -/
def usedCell (i : InputDevice) : InputMode → Pos
  | .player => i.pos
  | .repeater => i.feedPos

/-- An activation: the device is used (`Input.use`), between two game ticks. Anything but a
lever or button there leaves the subset. -/
def activate (i : InputDevice) (m : InputMode) (l : Level) : Option Level :=
  let p := usedCell i m
  match l.blockAt p with
  | .lever _ | .button _ _ => l.input (.use p .up)
  | _ => none

/-- One game tick of a build at work, with an activation of its input device `i` first if
`act`. -/
def tick (i : InputDevice) (m : InputMode) (act : Bool) : Option Level → Tick (Option Level)
  | none => ⟨none, [], []⟩
  | some l =>
    let l := l.takeObservations.1
    match (if act then activate i m l else some l).bind Level.step with
    | none => ⟨none, [], []⟩
    | some l' =>
      let (rest, obs) := l'.takeObservations
      ⟨some rest, obs.observed.map fun w => viewOf { rest with world := w }, obs.pistonLoads⟩

end Core

/-- The sound but incomplete subset of Java Edition 26.3 that the model covers, as an
interpretation of the game. See the module docstring for each field, and for what carries over
to the real game: statements that a door exists do, lower bounds do not. -/
def core : Game where
  State := Option Level
  Choice := Unit
  ordinaryChoice := ()
  buildable := Core.buildable
  enclose := Core.enclose
  attach := Core.attach
  view := Core.view
  tick i m act _ s := Core.tick i m act s

end Redstone.Spec
