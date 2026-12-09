import Redstone.Mechanics.Input

/-!
# Tests of survival placement and breaking

Small levels on which a player places or breaks a block, checked by evaluation (`#guard`).

The components of dust, torches, diodes, observers and pistons are written separately; where
they are not modelled yet their reactions leave the subset. So that these tests check placement
alone, they run under `testRules`: the rules of the model, with the blocks of those components
replaced by blocks that do nothing but answer `canSurvive` as the game does. Blocks whose
components are modelled (levers, buttons, lamps, targets, plain blocks, slabs) keep their
behaviour.
-/

namespace Redstone.Component.Place.Tests

/-- A behaviour that does nothing and survives where `ok` says. -/
def stub (b : Block) (ok : Level → Pos → Option Bool) : Behaviour :=
  { Behaviour.inert b with canSurvive := ok }

/-- The face of the block at `p.step d` towards `p`, by support type. -/
def supportFull (l : Level) (p : Pos) (d : Direction) : Option Bool :=
  return (← l.supportAttrs? (p.step d)).isFaceSturdy d.opposite

/-- `DiodeBlock.canSurvive`. -/
def rigid (l : Level) (p : Pos) : Option Bool :=
  return (← l.supportAttrs? (p.step .down)).isFaceSturdyRigid .up

/-- The rules of the model, with stubs for the components written elsewhere. A powered stub repeater gives
15 out of its front, so that it can lock another. -/
def testBehaviour (b : Block) : Behaviour :=
  match b with
  | .redstoneWire _ => stub b fun l p => supportFull l p .down
  | .redstoneTorch _ => stub b fun l p => do
      return (← l.supportAttrs? (p.step .down)).isFaceSturdyCenter .up
  | .redstoneWallTorch s => stub b fun l p => supportFull l p s.facing.opposite.toDirection
  | .repeater s =>
    { stub b rigid with
      directSignal := fun _ _ d => if s.powered && d = s.facing.toDirection then 15 else 0 }
  | .comparator _ => stub b rigid
  | .observer _ | .pistonBase _ _ | .pistonHead _ | .movingPiston _ => stub b fun _ _ => some true
  | _ => blockBehaviour b

def testRules : Rules := ⟨testBehaviour⟩

def o : Pos := ⟨0, 0, 0⟩

/-- A level with stone at the origin. -/
def stoneAt (cells : List (Pos × Block) := []) : Level :=
  .ofWorld (.ofList ((o, .plain .stone) :: cells))

/-- The result of an action: what it returned and the block at `q` afterwards. -/
def result (rules : Rules) (x : M Bool) (l : Level) (q : Pos) : Option (Bool × Block) :=
  (rules.run x l).map fun (b, l') => (b, l'.blockAt q)

/-- Places, under `testRules`, and looks at `q`. -/
def placeAt (a : PlaceAction) (l : Level) (q : Pos) : Option (Bool × Block) :=
  result testRules (place a) l q

/-- A player looking north and somewhat down. -/
def lookNorthDown : List Direction := lookOrder .north .down .east
/-- A player looking mostly down, facing east. -/
def lookDownEast : List Direction := lookOrder .down .east .south
/-- A player looking mostly up, facing west. -/
def lookUpWest : List Direction := lookOrder .up .west .north
/-- A player looking east, slightly up. -/
def lookEastUp : List Direction := lookOrder .east .up .north

def above : Pos := o.step .up
def eastOf : Pos := o.step .east

/-- Clicks the top of the stone at the origin. -/
def onTop (item : BlockId) (look : List Direction := lookNorthDown) : PlaceAction :=
  { item, clicked := o, face := .up, look }

/-- Clicks the east face of the stone at the origin. -/
def onEast (item : BlockId) (look : List Direction := lookNorthDown) (upperHalf := false) :
    PlaceAction :=
  { item, clicked := o, face := .east, look, upperHalf }

/-! ### The look orders of the tests are valid -/

#guard [lookNorthDown, lookDownEast, lookUpWest, lookEastUp].all (lookOrders.contains ·)
#guard lookOrders.length == 48

/-! ### Every item on top of stone -/

#guard placeAt (onTop .stone) (stoneAt) above == some (true, .plain .stone)
#guard placeAt (onTop .quartz_block) (stoneAt) above == some (true, .plain .quartz_block)
#guard placeAt (onTop .glass) (stoneAt) above == some (true, .plain .glass)
#guard placeAt (onTop .obsidian) (stoneAt) above == some (true, .plain .obsidian)
#guard placeAt (onTop .redstone_block) (stoneAt) above == some (true, .plain .redstone_block)
#guard placeAt (onTop .slime_block) (stoneAt) above == some (true, .plain .slime_block)
#guard placeAt (onTop .honey_block) (stoneAt) above == some (true, .plain .honey_block)
#guard placeAt (onTop .stone_slab) (stoneAt) above == some (true, .slab ⟨.bottom⟩)
-- glazed terracotta faces the player
#guard placeAt (onTop .white_glazed_terracotta) (stoneAt) above ==
  some (true, .glazedTerracotta ⟨.south⟩)
-- lone dust is a cross
#guard placeAt (onTop .redstone_wire) (stoneAt) above ==
  some (true, .redstoneWire ⟨.side, .side, 0, .side, .side⟩)
#guard placeAt (onTop .redstone_torch) (stoneAt) above == some (true, .redstoneTorch ⟨true⟩)
#guard placeAt (onTop .repeater) (stoneAt) above ==
  some (true, .repeater ⟨0, .south, false, false⟩)
#guard placeAt (onTop .comparator) (stoneAt) above ==
  some (true, .comparator ⟨.south, .compare, false⟩)
#guard placeAt (onTop .observer) (stoneAt) above == some (true, .observer ⟨.north, false⟩)
#guard placeAt (onTop .lever) (stoneAt) above == some (true, .lever ⟨.floor, .north, false⟩)
#guard placeAt (onTop .stone_button) (stoneAt) above ==
  some (true, .button .stone_button ⟨.floor, .north, false⟩)
#guard placeAt (onTop .oak_button) (stoneAt) above ==
  some (true, .button .oak_button ⟨.floor, .north, false⟩)
#guard placeAt (onTop .target) (stoneAt) above == some (true, .target ⟨0⟩)
#guard placeAt (onTop .redstone_lamp) (stoneAt) above == some (true, .redstoneLamp ⟨false⟩)

/-! ### Every item on the east face of stone -/

#guard placeAt (onEast .stone) (stoneAt) eastOf == some (true, .plain .stone)
#guard placeAt (onEast .glass) (stoneAt) eastOf == some (true, .plain .glass)
#guard placeAt (onEast .obsidian) (stoneAt) eastOf == some (true, .plain .obsidian)
#guard placeAt (onEast .stone_slab) (stoneAt) eastOf == some (true, .slab ⟨.bottom⟩)
#guard placeAt (onEast .stone_slab (upperHalf := true)) (stoneAt) eastOf ==
  some (true, .slab ⟨.top⟩)
#guard placeAt (onEast .white_glazed_terracotta lookEastUp) (stoneAt) eastOf ==
  some (true, .glazedTerracotta ⟨.west⟩)
-- dust needs a floor: there is none east of the stone
#guard placeAt (onEast .redstone_wire) (stoneAt) eastOf == some (false, .AIR)
-- the torch goes on the wall it was clicked against
#guard placeAt (onEast .redstone_torch) (stoneAt) eastOf ==
  some (true, .redstoneWallTorch ⟨.east, true⟩)
#guard placeAt (onEast .repeater) (stoneAt) eastOf == some (false, .AIR)
#guard placeAt (onEast .comparator) (stoneAt) eastOf == some (false, .AIR)
#guard placeAt (onEast .observer lookEastUp) (stoneAt) eastOf == some (true, .observer ⟨.east, false⟩)
#guard placeAt (onEast .lever) (stoneAt) eastOf == some (true, .lever ⟨.wall, .east, false⟩)
#guard placeAt (onEast .stone_button) (stoneAt) eastOf ==
  some (true, .button .stone_button ⟨.wall, .east, false⟩)
#guard placeAt (onEast .oak_button) (stoneAt) eastOf ==
  some (true, .button .oak_button ⟨.wall, .east, false⟩)
#guard placeAt (onEast .target) (stoneAt) eastOf == some (true, .target ⟨0⟩)
#guard placeAt (onEast .redstone_lamp) (stoneAt) eastOf == some (true, .redstoneLamp ⟨false⟩)

/-! ### Torches and levers on walls and ceilings -/

-- below the stone a torch has nothing: looking up skips the ceiling, and no wall is there
#guard placeAt { item := .redstone_torch, clicked := o, face := .down, look := lookUpWest }
  (stoneAt) (o.step .down) == some (false, .AIR)
-- a lever hangs from the ceiling, facing the way the player faces
#guard placeAt { item := .lever, clicked := o, face := .down, look := lookUpWest }
  (stoneAt) (o.step .down) == some (true, .lever ⟨.ceiling, .west, false⟩)
-- on the top of stone, looking up: the clicked face comes first, so the lever is on the floor
#guard placeAt (onTop .lever lookUpWest) (stoneAt) above == some (true, .lever ⟨.floor, .west, false⟩)
-- the torch on the top face of glass: the centre of glass's top is sturdy
#guard placeAt { (onTop .redstone_torch) with clicked := o } (.ofWorld (.ofList [(o, .plain .glass)]))
  above == some (true, .redstoneTorch ⟨true⟩)
-- the side of a bottom slab holds no wall torch nor lever, and the torch has no floor either
#guard placeAt (onEast .redstone_torch) (.ofWorld (.ofList [(o, .slab ⟨.bottom⟩)])) eastOf ==
  some (false, .AIR)
#guard placeAt (onEast .lever) (.ofWorld (.ofList [(o, .slab ⟨.bottom⟩)])) eastOf ==
  some (false, .AIR)
-- clicking the east face of stone with a lever while stone lies below the target cell: the wall
-- comes first anyway
#guard placeAt (onEast .lever lookDownEast)
  (stoneAt [(eastOf.step .down, .plain .stone)]) eastOf ==
  some (true, .lever ⟨.wall, .east, false⟩)
-- clicking air in the middle of nowhere (replaceClicked): looking down, the lever goes on the
-- floor if there is one
#guard placeAt { item := .lever, clicked := above, face := .north, look := lookDownEast }
  (stoneAt) above == some (true, .lever ⟨.floor, .east, false⟩)

/-! ### Slabs -/

-- a slab clicked on its top completes into a double slab
#guard placeAt { item := .stone_slab, clicked := above, face := .up, look := lookDownEast }
  (stoneAt [(above, .slab ⟨.bottom⟩)]) above == some (true, .slab ⟨.double⟩)
-- a top slab clicked on its bottom face
#guard placeAt { item := .stone_slab, clicked := above, face := .down, look := lookUpWest }
  (.ofWorld (.ofList [(above, .slab ⟨.top⟩)])) above == some (true, .slab ⟨.double⟩)
-- a bottom slab clicked on the upper half of its side completes too
#guard placeAt
  { item := .stone_slab, clicked := above, face := .east, upperHalf := true, look := lookNorthDown }
  (stoneAt [(above, .slab ⟨.bottom⟩)]) above ==
  some (true, .slab ⟨.double⟩)
-- ... but on the lower half a new slab goes next to it
#guard placeAt { item := .stone_slab, clicked := above, face := .east, look := lookNorthDown }
  (stoneAt [(above, .slab ⟨.bottom⟩)]) (above.step .east) == some (true, .slab ⟨.bottom⟩)
-- clicking stone next to a slab fills the slab's cell
#guard placeAt (onEast .stone_slab) (stoneAt [(eastOf, .slab ⟨.top⟩)]) eastOf ==
  some (true, .slab ⟨.double⟩)
-- a double slab is not replaced, and other items do not complete a slab
#guard placeAt { item := .stone_slab, clicked := above, face := .up, look := lookDownEast }
  (stoneAt [(above, .slab ⟨.double⟩)]) (above.step .up) == some (true, .slab ⟨.bottom⟩)
#guard placeAt (onEast .stone) (stoneAt [(eastOf, .slab ⟨.top⟩)]) eastOf ==
  some (false, .slab ⟨.top⟩)

/-! ### Pistons and observers face by the look -/

/-- The state a piston would be placed in, on top of stone. -/
def pistonState (look : List Direction) : Option (Option Block) :=
  (testRules.run (do
    let some c ← context (onTop .piston look) | return none
    placementState c .piston) stoneAt).map (·.1)

#guard pistonState lookNorthDown == some (some (.pistonBase .piston ⟨false, .south⟩))
#guard pistonState lookDownEast == some (some (.pistonBase .piston ⟨false, .up⟩))
#guard pistonState lookUpWest == some (some (.pistonBase .piston ⟨false, .down⟩))
#guard pistonState lookEastUp == some (some (.pistonBase .piston ⟨false, .west⟩))
#guard placeAt (onTop .observer lookDownEast) (stoneAt) above == some (true, .observer ⟨.down, false⟩)
-- the piston's `setPlacedBy` (`checkIfExtend`) is not modelled yet: under the stub it leaves
-- the subset, and the placement with it
#guard (placeAt (onTop .piston) (stoneAt) above).isNone ||
  placeAt (onTop .piston) (stoneAt) above == some (true, .pistonBase .piston ⟨false, .south⟩)

/-! ### Diodes, dust and lamps read the world -/

-- a repeater placed beside a powered repeater that points into its side is locked
#guard placeAt (onTop .repeater lookEastUp)
  (stoneAt [(above.step .north, .repeater ⟨0, .north, false, true⟩)]) above ==
  some (true, .repeater ⟨0, .west, true, false⟩)
#guard placeAt (onTop .repeater lookEastUp)
  (stoneAt [(above.step .south, .repeater ⟨0, .south, false, true⟩)]) above ==
  some (true, .repeater ⟨0, .west, true, false⟩)
-- ... but not by one that points away, is off, or is in front of it
#guard placeAt (onTop .repeater lookEastUp)
  (stoneAt [(above.step .north, .repeater ⟨0, .south, false, true⟩)]) above ==
  some (true, .repeater ⟨0, .west, false, false⟩)
#guard placeAt (onTop .repeater lookEastUp)
  (stoneAt [(above.step .north, .repeater ⟨0, .north, false, false⟩)]) above ==
  some (true, .repeater ⟨0, .west, false, false⟩)
#guard placeAt (onTop .repeater lookEastUp)
  (stoneAt [(above.step .west, .repeater ⟨0, .east, false, true⟩)]) above ==
  some (true, .repeater ⟨0, .west, false, false⟩)

/-- The scheduled ticks after placing under `testRules`. -/
def ticksAfter (a : PlaceAction) (l : Level) : Option (List (Pos × BlockId × Int)) :=
  (testRules.run (place a) l).map fun (_, l) => l.ticks.map fun t => (t.pos, t.block, t.due)

-- a diode with a signal at its back schedules a tick to turn on (`DiodeBlock.setPlacedBy`)
#guard ticksAfter (onTop .repeater lookEastUp) (stoneAt [(above.step .west, .plain .redstone_block)])
  == some [(above, .repeater, 1)]
#guard ticksAfter (onTop .repeater lookEastUp) (stoneAt [(above.step .east, .plain .redstone_block)])
  == some []
#guard ticksAfter (onTop .comparator lookEastUp)
  (stoneAt [(above.step .west, .plain .redstone_block)]) == some [(above, .comparator, 1)]
-- a comparator (placed in compare mode) turns on when its side is as strong as its back
#guard ticksAfter (onTop .comparator lookEastUp)
  (stoneAt [(above.step .west, .plain .redstone_block), (above.step .north, .plain .redstone_block)])
  == some [(above, .comparator, 1)]
#guard ticksAfter (onTop .comparator lookEastUp)
  (stoneAt [(above.step .north, .plain .redstone_block)]) == some []

-- dust next to dust connects towards it, and extends the line to the other side
#guard placeAt (onTop .redstone_wire)
  (stoneAt [(eastOf, .plain .stone), (eastOf.step .up, .redstoneWire ⟨.side, .side, 0, .side, .side⟩)])
  above == some (true, .redstoneWire ⟨.side, .none, 0, .none, .side⟩)
-- dust below a raised block of dust on its east climbs up to it
#guard placeAt (onTop .redstone_wire)
  (stoneAt [(eastOf.step .up, .plain .stone),
    ((eastOf.step .up).step .up, .redstoneWire ⟨.side, .side, 0, .side, .side⟩)])
  above == some (true, .redstoneWire ⟨.up, .none, 0, .none, .side⟩)
-- dust connects to a lever next to it
#guard placeAt (onTop .redstone_wire)
  (stoneAt [(o.step .north, .plain .stone), ((o.step .north).step .up, .lever ⟨.floor, .north, false⟩)])
  above == some (true, .redstoneWire ⟨.none, .side, 0, .side, .none⟩)
-- a lamp placed next to a redstone block is lit
#guard placeAt (onTop .redstone_lamp) (stoneAt [(above.step .west, .plain .redstone_block)]) above ==
  some (true, .redstoneLamp ⟨true⟩)
-- a lamp placed next to a lever that is on is lit (under the real rules)
#guard result rules (place (onTop .redstone_lamp))
  (stoneAt [(above.step .west, .lever ⟨.floor, .north, true⟩)]) above ==
  some (true, .redstoneLamp ⟨true⟩)

/-! ### Sneaking, and using the clicked block -/

def leverWorld : Level := stoneAt [(above, .lever ⟨.floor, .north, false⟩)]
def onLever (secondaryUse : Bool) : PlaceAction :=
  { item := .stone, clicked := above, face := .up, look := lookDownEast, secondaryUse }

-- not sneaking: the lever is pulled and nothing is placed
#guard result rules (place (onLever false)) leverWorld above ==
  some (false, .lever ⟨.floor, .north, true⟩)
#guard result rules (place (onLever false)) leverWorld (above.step .up) ==
  some (false, .AIR)
-- sneaking: the stone goes on top of the lever's cell
#guard result rules (place (onLever true)) leverWorld above ==
  some (true, .lever ⟨.floor, .north, false⟩)
#guard result rules (place (onLever true)) leverWorld (above.step .up) ==
  some (true, .plain .stone)
-- a pressed button is used again (and does nothing): nothing is placed
#guard result rules (place { (onLever false) with item := .glass })
  (stoneAt [(above, .button .stone_button ⟨.floor, .north, true⟩)]) (above.step .up) ==
  some (false, .AIR)

/-! ### Under the real rules -/

-- stone, slabs, levers, buttons, targets and lamps are modelled
#guard result rules (place (onTop .stone)) stoneAt above == some (true, .plain .stone)
#guard result rules (place (onEast .stone_slab (upperHalf := true))) stoneAt eastOf ==
  some (true, .slab ⟨.top⟩)
#guard result rules (place (onEast .stone_button)) stoneAt eastOf ==
  some (true, .button .stone_button ⟨.wall, .east, false⟩)
#guard result rules (place (onTop .target)) stoneAt above == some (true, .target ⟨0⟩)

/-! ### What leaves the subset -/

-- an order of looking that no player has
#guard (result rules (place { (onTop .stone) with look := [.up, .up, .up, .up, .up, .up] })
  stoneAt above).isNone
#guard (result rules (place (onTop .piston_head)) stoneAt above).isNone
#guard (result rules (place (onTop .redstone_wall_torch)) stoneAt above).isNone
#guard (result rules (place (onTop .air)) stoneAt above).isNone
-- a level whose region stops below the placed block
#guard (result rules (place (onTop .stone)) { stoneAt with region := fun p => p.y ≤ 0 } above).isNone

-- above the build height the game places nothing (`Level.setBlock` refuses)
#guard result rules (place { (onTop .stone) with clicked := ⟨0, maxY, 0⟩ })
  (.ofWorld (.ofList [(⟨0, maxY, 0⟩, .plain .stone)])) ⟨0, maxY, 0⟩ == some (false, .plain .stone)

/-! ### Breaking -/

#guard result rules (playerBreak o) stoneAt o == some (true, .AIR)
#guard result rules (playerBreak above) stoneAt above == some (false, .AIR)
-- drops are ignored while building, and leave the subset while a door is at work
#guard (result rules (playerBreak o) { stoneAt with drops := .forbid } o).isNone
-- a lever that is on, broken, updates its neighbours; a lamp next to it stays lit until its tick
#guard result rules (playerBreak above)
  (stoneAt [(above, .lever ⟨.floor, .north, true⟩), (above.step .east, .redstoneLamp ⟨true⟩)])
  above == some (true, .AIR)
#guard ((rules.run (playerBreak above)
  (stoneAt [(above, .lever ⟨.floor, .north, true⟩), (above.step .east, .redstoneLamp ⟨true⟩)])).map
    fun (_, l) => l.ticks.map (·.pos)) == some [above.step .east]
-- breaking the stone under a lever breaks the lever (it loses its support)
#guard result rules (playerBreak o) leverWorld above == some (true, .AIR)
-- a moving piston cannot be broken
#guard (result rules (playerBreak o) (.ofWorld (.ofList [(o, .movingPiston ⟨.north, .normal⟩)]))
  o).isNone

end Redstone.Component.Place.Tests
