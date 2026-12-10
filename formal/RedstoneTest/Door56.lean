import RedstoneCore.Game.Core
import RedstoneSpecs.PistonDoor.SemiSeamless3x3.Basic

/-!
# The 56-block record door in the model

SacredRedstone's regular semi-seamless 3×3 piston door without entities (2017), the record of
`RedstoneTheorems/SemiSeamlessPistonDoor3x3InLessThan56BlocksExists.lean`: a slice one block deep,
7 wide and 8 high. The blocks are
those of the schematic of the Minecraft Wiki ("Tutorial:Piston door", "3×3 (56 blocks)
seamless"), a front view. Seen from the front (south), the columns run west to east (`x` 0..6),
the rows top to bottom (`y` 7..0), `z = 0`. Stationary blocks of the frame ring are quartz,
other stationary blocks stone, movable blocks quartz; the dropper is empty.

**One correction.** The schematic puts the lever in the top row at `x = 4`. The tutorial it comes
from (Commander Jendo, "Minecraft's Smallest 3x3 Piston Door", `hCJV7_vifkQ`) shows an ordinary
block there with the lever on top of it, outside the box, which the lever strongly powers. Built
as the schematic says, the door closes once and then fails to open; corrected, it opens and
closes for good. Both agree with the server on every tick (recorded on 26.3, not part of the
suite: complex contraptions are not in CI, `formal/DESIGN.md`, §7).

**In `core`.** Its input device is the lever on top of the top block (`layout`). The checks below
run it in `core` by evaluation (`#guard`), with player input and with repeater input (redstone
dust on the top block, fed by a lever beside it to the east, as the tutorial says), as built and enclosed in
the filled exterior: each activation, then until rest, the doorway is shut and clear in turn, and
every view seen satisfies `Fits`. As drawn, the door fails. A block of redstone appearing above
the top block, the input of an earlier version of the specification, moves nothing: it gives no
strong power.
-/

namespace RedstoneTest.Door56

open Redstone hiding Box
open Redstone.Spec Redstone.Spec.SemiSeamless3x3

def q : Block := quartz
def st : Block := .plain .stone
def sp (f : Direction) : Block := .pistonBase .sticky_piston ⟨false, f⟩
/-- An observer that looks towards `f` (and outputs towards `f.opposite`). -/
def obs (f : Direction) : Block := .observer ⟨f, false⟩
/-- A repeater whose output goes towards `out`, with `d + 1` redstone ticks. -/
def rr (out : HorizontalDirection) (d : Fin 4) : Block := .repeater ⟨d, out.opposite, false, false⟩
def lamp : Block := .redstoneLamp ⟨false⟩

/-- The blocks of the door, open, without the block that carries the input. -/
def cells : List (Pos × Block) :=
  -- row 1 (y = 7): rr-$w1 rr-$w2 obs-$w sp-s [top] rd-$ew rc-$e
  [ (⟨0,7,0⟩, rr .west 0), (⟨1,7,0⟩, rr .west 1), (⟨2,7,0⟩, obs .east), (⟨3,7,0⟩, sp .down),
    (⟨5,7,0⟩, .redstoneWire ⟨.side, .none, 0, .none, .side⟩),
    (⟨6,7,0⟩, .comparator ⟨.west, .compare, false⟩),
  -- row 2 (y = 6): obs-s SB rr-$e2 sp-s sp-s obs-$u obs-$d
    (⟨0,6,0⟩, obs .up), (⟨1,6,0⟩, st), (⟨2,6,0⟩, rr .east 1), (⟨3,6,0⟩, sp .down),
    (⟨4,6,0⟩, sp .down), (⟨5,6,0⟩, obs .down), (⟨6,6,0⟩, obs .up),
  -- row 3 (y = 5): SB obs-n SB MB MB rr-$w4 Dr-n
    (⟨0,5,0⟩, st), (⟨1,5,0⟩, obs .down), (⟨2,5,0⟩, q), (⟨3,5,0⟩, q), (⟨4,5,0⟩, q),
    (⟨5,5,0⟩, rr .west 3), (⟨6,5,0⟩, .dropper ⟨.up, false⟩),
  -- row 4 (y = 4): sp-e MB _ _ _ SB obs-$d
    (⟨0,4,0⟩, sp .east), (⟨1,4,0⟩, q), (⟨5,4,0⟩, q), (⟨6,4,0⟩, obs .up),
  -- row 5 (y = 3): sp-e MB _ _ _ MB sp-w
    (⟨0,3,0⟩, sp .east), (⟨1,3,0⟩, q), (⟨5,3,0⟩, q), (⟨6,3,0⟩, sp .west),
  -- row 6 (y = 2): sp-e MB _ _ _ MB sp-w
    (⟨0,2,0⟩, sp .east), (⟨1,2,0⟩, q), (⟨5,2,0⟩, q), (⟨6,2,0⟩, sp .west),
  -- row 7 (y = 1): obs-$u sp-e MB MB SB obsidian obs-$d
    (⟨0,1,0⟩, obs .down), (⟨1,1,0⟩, sp .east), (⟨2,1,0⟩, q), (⟨3,1,0⟩, q), (⟨4,1,0⟩, q),
    (⟨5,1,0⟩, .plain .obsidian), (⟨6,1,0⟩, obs .up),
  -- row 8 (y = 0): RL SB obs-$w sp-n obs-$w obs-$w RL
    (⟨0,0,0⟩, lamp), (⟨1,0,0⟩, st), (⟨2,0,0⟩, obs .east), (⟨3,0,0⟩, sp .up),
    (⟨4,0,0⟩, obs .east), (⟨5,0,0⟩, obs .east), (⟨6,0,0⟩, lamp) ]

/-- The block in the top row that supports the input device. -/
def top : Pos := ⟨4, 7, 0⟩
/-- The cell above it, outside the box: the lever. -/
def above : Pos := ⟨4, 8, 0⟩

/-- The door: the blocks of the schematic, with a block of stone at `top`. -/
def world : World := World.ofList (cells ++ [(top, st)])

/-- The hallway faces south; the lever is on top of the top block. With repeater input the
dust there is fed from the east. Fed from the north, the south or the west, the door works as
built but not enclosed in the filled exterior: the top-row dust then stays unpowered and the
door does not close (the same on the server, recorded). -/
def layout : Layout := ⟨⟨2, 2, 0⟩, .south, ⟨above, .lever, .down, .east⟩⟩

def box : SemiSeamless3x3.Box := ⟨⟨0, 0, 0⟩, ⟨6, 7, 0⟩, by decide⟩
example : box.volume = 56 := by decide
example : box.Contains layout.inputBlock := by decide

/-- The nine cells of the doorway. -/
def hole : List Pos := (List.range 3).flatMap fun x => (List.range 3).map fun y =>
  ⟨2 + (x : Int), 2 + (y : Int), 0⟩

/-- `Fits`, on the cells of the level that are not air (the only wiring cells). -/
def fitsB (phase : Option Phase) : Option Level → Bool
  | none => false
  | some l => l.world.toList.all fun (p, b) =>
    b == .AIR || !(l.region p) || decide (layout.input.Cell p) ||
      (decide (layout.lining box p) && b == quartz) ||
      !(phase == some .opened || !(decide (layout.passage p))) || decide (box.Contains p)

/-- Nothing is pending: no scheduled tick, block event or moving block. -/
def atRest (l : Level) : Bool :=
  l.ticks.isEmpty && l.blockEvents.isEmpty && l.blockEntityTickers.isEmpty

/-- Activate, then run until rest (at most 200 game ticks): the state reached, and whether every
view seen on the way satisfied `Fits` during the operation. -/
def operateToRest (m : InputMode) (s : Option Level) : Option Level × Bool := Id.run do
  let mut s := s
  let mut act := true
  let mut fits := true
  for _ in [0:200] do
    let t := core.tick layout.input m act () s
    act := false
    s := t.after
    fits := fits && fitsB none s
    match s with
    | none => return (none, false)
    | some l => if atRest l then return (s, fits)
  return (none, false)

/-- After switch `i` (from 0), the doorway is shut (even `i`) or clear (odd `i`), and the box
holds the circuitry. -/
def settled (i : Nat) : Option Level → Bool
  | none => false
  | some l =>
    let shut := i % 2 == 0
    hole.all (fun p => if shut then l.blockAt p == quartz else l.blockAt p == .AIR) &&
      fitsB (some (if shut then .closed else .opened)) (some l)

/-- Switch `k` times from the build `w` installed for `m` and `inst`: for each switch, whether
it settled and fitted throughout. -/
def run (w : World) (m : InputMode) (inst : Installation) (k : Nat) : List Bool := Id.run do
  let mut s := installed core layout box (some (Core.build w)) m inst
  let mut out := []
  for i in [0:k] do
    let (s', fits) := operateToRest m s
    s := s'
    out := out ++ [fits && settled i s]
  return out

set_option linter.hashCommand false

-- The door at rest, as built: open, and a fixed point of the game tick.
#guard (installed core layout box (some (Core.build world)) .player .ordinary).all fun l =>
  atRest l && hole.all (l.blockAt · == .AIR)

-- Closes and opens three times over, with player and with repeater input, as built and
-- enclosed.
#guard run world .player .ordinary 6 == List.replicate 6 true
#guard run world .player .contained 6 == List.replicate 6 true
#guard run world .repeater .ordinary 6 == List.replicate 6 true
#guard run world .repeater .contained 6 == List.replicate 6 true

-- As drawn (the lever in the top row, on a block behind it): it closes once, then fails.
def asDrawn : Layout := ⟨⟨2, 2, 0⟩, .south, ⟨top, .lever, .north, .north⟩⟩
#guard Id.run do
  let mut s := installed core asDrawn box (some (Core.build (World.ofList cells))) .player .ordinary
  let mut out := []
  for i in [0:4] do
    for _ in [0:100] do
      s := (core.tick asDrawn.input .player (out.length == i && true) () s).after
      out := if out.length == i then out ++ [false] else out
    out := out.set i (s.any fun l => hole.all fun p =>
      if i % 2 == 0 then l.blockAt p == quartz else l.blockAt p == .AIR)
  return out == [true, false, false, false]

-- A block of redstone appearing above the top block moves nothing.
#guard ((some (Core.build world)).bind fun l =>
    (l.input (.set above (.plain .redstone_block))).bind (Level.steps 60)).any fun l =>
  hole.all (l.blockAt · == .AIR)

end RedstoneTest.Door56
