module

public import RedstoneCore.Basic.Direction

/-!
# Block state properties

The values of the block state properties that the blocks of the subset use (`BlockStateProperties`),
with their names as they are written in a block state string, and the few directions helpers
that block states need: the names of `Direction`, its index in the 3D data value
(`Direction.get3DDataValue`), and the horizontal directions.
-/

@[expose] public section

namespace Redstone

namespace Direction

/-- `Direction.getName()`. -/
def name : Direction → String
  | .down => "down"
  | .up => "up"
  | .north => "north"
  | .south => "south"
  | .west => "west"
  | .east => "east"

/-- The direction with the given name. -/
def ofName? : String → Option Direction
  | "down" => some .down
  | "up" => some .up
  | "north" => some .north
  | "south" => some .south
  | "west" => some .west
  | "east" => some .east
  | _ => none

/-- `Direction.get3DDataValue()`: down 0, up 1, north 2, south 3, west 4, east 5. It is also
the bit of the direction in the face masks of `Attrs`. -/
def bit : Direction → Nat
  | .down => 0
  | .up => 1
  | .north => 2
  | .south => 3
  | .west => 4
  | .east => 5

/-- `Direction.from3DDataValue(data)`: the direction with the given 3D data value, taken modulo
6 (as `Math.abs(data % 6)`). -/
def from3DDataValue (data : Int) : Direction :=
  match (data % 6).natAbs with
  | 0 => .down
  | 1 => .up
  | 2 => .north
  | 3 => .south
  | 4 => .west
  | _ => .east

end Direction

/-- A horizontal direction: the values `north`, `south`, `west`, `east` of the property
`facing` of the blocks that turn in the horizontal plane. -/
inductive HorizontalDirection
  | north
  | south
  | west
  | east
  deriving DecidableEq, Repr

namespace HorizontalDirection

/-- The direction. -/
def toDirection : HorizontalDirection → Direction
  | .north => .north
  | .south => .south
  | .west => .west
  | .east => .east

/-- The horizontal direction of a direction, if it is horizontal. -/
def ofDirection? : Direction → Option HorizontalDirection
  | .north => some .north
  | .south => some .south
  | .west => some .west
  | .east => some .east
  | _ => none

/-- The direction pointing the other way. -/
def opposite : HorizontalDirection → HorizontalDirection
  | .north => .south
  | .south => .north
  | .west => .east
  | .east => .west

/-- `Direction.getClockWise()`. -/
def clockWise : HorizontalDirection → HorizontalDirection
  | .north => .east
  | .east => .south
  | .south => .west
  | .west => .north

/-- `Direction.getCounterClockWise()`. -/
def counterClockWise : HorizontalDirection → HorizontalDirection
  | .north => .west
  | .west => .south
  | .south => .east
  | .east => .north

def name (d : HorizontalDirection) : String := d.toDirection.name

def ofName? (s : String) : Option HorizontalDirection := (Direction.ofName? s).bind ofDirection?

/-- All four, in the order of `Direction.Plane.HORIZONTAL`. -/
def all : List HorizontalDirection := [north, east, south, west]

end HorizontalDirection

/-- The property `type` of a piston head and a moving piston: `normal`, `sticky`. -/
inductive PistonType
  | normal
  | sticky
  deriving DecidableEq, Repr

/-- The property `type` of a slab: `top`, `bottom`, `double`. -/
inductive SlabType
  | top
  | bottom
  | double
  deriving DecidableEq, Repr

/-- The properties `north`, `east`, `south`, `west` of redstone dust: `up`, `side`, `none`. -/
inductive RedstoneSide
  | up
  | side
  | none
  deriving DecidableEq, Repr

namespace RedstoneSide

/-- `RedstoneSide.isConnected()`. -/
def isConnected (s : RedstoneSide) : Bool := s != .none

end RedstoneSide

/-- The property `face` of levers and buttons: `floor`, `wall`, `ceiling`. -/
inductive AttachFace
  | floor
  | wall
  | ceiling
  deriving DecidableEq, Repr

/-- The property `mode` of a comparator: `compare`, `subtract`. -/
inductive ComparatorMode
  | compare
  | subtract
  deriving DecidableEq, Repr

/-! ### Names -/

def PistonType.name : PistonType → String
  | .normal => "normal"
  | .sticky => "sticky"

def PistonType.ofName? : String → Option PistonType
  | "normal" => some .normal
  | "sticky" => some .sticky
  | _ => none

def SlabType.name : SlabType → String
  | .top => "top"
  | .bottom => "bottom"
  | .double => "double"

def SlabType.ofName? : String → Option SlabType
  | "top" => some .top
  | "bottom" => some .bottom
  | "double" => some .double
  | _ => none

def RedstoneSide.name : RedstoneSide → String
  | .up => "up"
  | .side => "side"
  | .none => "none"

def RedstoneSide.ofName? : String → Option RedstoneSide
  | "up" => some .up
  | "side" => some .side
  | "none" => some .none
  | _ => none

def AttachFace.name : AttachFace → String
  | .floor => "floor"
  | .wall => "wall"
  | .ceiling => "ceiling"

def AttachFace.ofName? : String → Option AttachFace
  | "floor" => some .floor
  | "wall" => some .wall
  | "ceiling" => some .ceiling
  | _ => none

def ComparatorMode.name : ComparatorMode → String
  | .compare => "compare"
  | .subtract => "subtract"

def ComparatorMode.ofName? : String → Option ComparatorMode
  | "compare" => some .compare
  | "subtract" => some .subtract
  | _ => none

/-- The name of a boolean property value. -/
def boolName (b : Bool) : String := if b then "true" else "false"

/-- A boolean property value. -/
def boolOfName? : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

end Redstone
