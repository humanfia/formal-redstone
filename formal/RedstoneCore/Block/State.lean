module

public import RedstoneCore.Block.Props

/-!
# The blocks of the subset and their states

The model covers a fixed palette of blocks, chosen for entity-free piston doors
(`formal/DESIGN.md`, §2). `BlockId` lists them; `Block` is a block state of one of
them, with its properties. A state that the palette does not contain cannot be written: a
waterlogged slab, for instance, is not a `Block`, and `Block.parse?` refuses it.

A block state is written as the game writes it, `minecraft:id[prop=value,...]`, with every
property listed and the properties sorted by name (`Block.toString`, `Block.parse?`).

The state structures and the constructors of `Block` keep the names of the full model this
one replaced (`git show b8c92ea5~1:formal/Redstone/Redstone/Block/Generated/State.lean`), so that its
components can be read side by side with these.
-/

@[expose] public section

namespace Redstone

/-- The blocks of the subset (`BuiltInRegistries.BLOCK`, restricted to the palette). -/
inductive BlockId
  | air
  | stone
  | quartz_block
  | glass
  | obsidian
  | redstone_block
  | slime_block
  | honey_block
  | stone_slab
  | white_glazed_terracotta
  | redstone_wire
  | redstone_torch
  | redstone_wall_torch
  | repeater
  | comparator
  | observer
  | piston
  | sticky_piston
  | piston_head
  | moving_piston
  | lever
  | stone_button
  | oak_button
  | target
  | redstone_lamp
  | dropper
  deriving DecidableEq, Repr

namespace BlockId

/-- Every block of the subset. -/
def all : List BlockId :=
  [air, stone, quartz_block, glass, obsidian, redstone_block, slime_block, honey_block,
    stone_slab, white_glazed_terracotta, redstone_wire, redstone_torch, redstone_wall_torch,
    repeater, comparator, observer, piston, sticky_piston, piston_head, moving_piston, lever,
    stone_button, oak_button, target, redstone_lamp, dropper]

/-- The registry name, `minecraft:...`. -/
def name : BlockId → String
  | air => "minecraft:air"
  | stone => "minecraft:stone"
  | quartz_block => "minecraft:quartz_block"
  | glass => "minecraft:glass"
  | obsidian => "minecraft:obsidian"
  | redstone_block => "minecraft:redstone_block"
  | slime_block => "minecraft:slime_block"
  | honey_block => "minecraft:honey_block"
  | stone_slab => "minecraft:stone_slab"
  | white_glazed_terracotta => "minecraft:white_glazed_terracotta"
  | redstone_wire => "minecraft:redstone_wire"
  | redstone_torch => "minecraft:redstone_torch"
  | redstone_wall_torch => "minecraft:redstone_wall_torch"
  | repeater => "minecraft:repeater"
  | comparator => "minecraft:comparator"
  | observer => "minecraft:observer"
  | piston => "minecraft:piston"
  | sticky_piston => "minecraft:sticky_piston"
  | piston_head => "minecraft:piston_head"
  | moving_piston => "minecraft:moving_piston"
  | lever => "minecraft:lever"
  | stone_button => "minecraft:stone_button"
  | oak_button => "minecraft:oak_button"
  | target => "minecraft:target"
  | redstone_lamp => "minecraft:redstone_lamp"
  | dropper => "minecraft:dropper"

/-- The block with the given registry name, if it is in the subset. -/
def ofName? (s : String) : Option BlockId := all.find? (·.name == s)

end BlockId

namespace Blocks

namespace Plain

/-- The blocks of the subset without properties. -/
inductive Id
  | air
  | stone
  | quartz_block
  | glass
  | obsidian
  | redstone_block
  | slime_block
  | honey_block
  deriving DecidableEq, Repr

def Id.toBlockId : Id → BlockId
  | .air => .air
  | .stone => .stone
  | .quartz_block => .quartz_block
  | .glass => .glass
  | .obsidian => .obsidian
  | .redstone_block => .redstone_block
  | .slime_block => .slime_block
  | .honey_block => .honey_block

def Id.ofBlockId? : BlockId → Option Id
  | .air => some .air
  | .stone => some .stone
  | .quartz_block => some .quartz_block
  | .glass => some .glass
  | .obsidian => some .obsidian
  | .redstone_block => some .redstone_block
  | .slime_block => some .slime_block
  | .honey_block => some .honey_block
  | _ => none

end Plain

/-- `minecraft:stone_slab`. Only states that are not waterlogged are in the subset. -/
structure Slab where
  «type» : SlabType
  deriving DecidableEq, Repr

/-- `minecraft:white_glazed_terracotta`. -/
structure GlazedTerracotta where
  facing : HorizontalDirection
  deriving DecidableEq, Repr

/-- `minecraft:redstone_wire`. -/
structure RedstoneWire where
  east : RedstoneSide
  north : RedstoneSide
  power : Fin 16
  south : RedstoneSide
  west : RedstoneSide
  deriving DecidableEq, Repr

/-- `minecraft:redstone_torch`. -/
structure RedstoneTorch where
  lit : Bool
  deriving DecidableEq, Repr

/-- `minecraft:redstone_wall_torch`. -/
structure RedstoneWallTorch where
  facing : HorizontalDirection
  lit : Bool
  deriving DecidableEq, Repr

/-- `minecraft:repeater`. The game's property `delay` runs from 1 to 4; here it is stored as
`delay.val + 1` (`Repeater.ticks`). -/
structure Repeater where
  delay : Fin 4
  facing : HorizontalDirection
  locked : Bool
  powered : Bool
  deriving DecidableEq, Repr

/-- The value of the property `delay` of a repeater, from 1 to 4. -/
def Repeater.delayValue (s : Repeater) : Nat := s.delay.val + 1

/-- `minecraft:comparator`. -/
structure Comparator where
  facing : HorizontalDirection
  mode : ComparatorMode
  powered : Bool
  deriving DecidableEq, Repr

/-- `minecraft:observer`. -/
structure Observer where
  facing : Direction
  powered : Bool
  deriving DecidableEq, Repr

namespace PistonBase

/-- `minecraft:piston` and `minecraft:sticky_piston`. -/
inductive Id
  | piston
  | sticky_piston
  deriving DecidableEq, Repr

def Id.toBlockId : Id → BlockId
  | .piston => .piston
  | .sticky_piston => .sticky_piston

end PistonBase

/-- `minecraft:piston`, `minecraft:sticky_piston`. -/
structure PistonBase where
  extended : Bool
  facing : Direction
  deriving DecidableEq, Repr

/-- `minecraft:piston_head`. -/
structure PistonHead where
  facing : Direction
  short : Bool
  «type» : PistonType
  deriving DecidableEq, Repr

/-- `minecraft:moving_piston`. -/
structure MovingPiston where
  facing : Direction
  «type» : PistonType
  deriving DecidableEq, Repr

/-- `minecraft:lever`. -/
structure Lever where
  face : AttachFace
  facing : HorizontalDirection
  powered : Bool
  deriving DecidableEq, Repr

namespace Button

/-- The buttons of the subset. -/
inductive Id
  | stone_button
  | oak_button
  deriving DecidableEq, Repr

def Id.toBlockId : Id → BlockId
  | .stone_button => .stone_button
  | .oak_button => .oak_button

end Button

/-- `minecraft:stone_button`, `minecraft:oak_button`. -/
structure Button where
  face : AttachFace
  facing : HorizontalDirection
  powered : Bool
  deriving DecidableEq, Repr

/-- `minecraft:target`. -/
structure Target where
  power : Fin 16
  deriving DecidableEq, Repr

/-- `minecraft:redstone_lamp`. -/
structure RedstoneLamp where
  lit : Bool
  deriving DecidableEq, Repr

/-- `minecraft:dropper`. Only an empty dropper is in the subset: its inventory is not
modelled. -/
structure Dropper where
  facing : Direction
  triggered : Bool
  deriving DecidableEq, Repr

/-- `FaceAttachedHorizontalDirectionalBlock.getConnectedDirection(state)`: the direction from
a lever or button to the block it hangs on, reversed: `up` for a lever on the floor, `down` for
one on the ceiling, its facing on a wall. The supporting block is at
`pos.relative(getConnectedDirection(state).getOpposite())`. -/
def connectedDirection (face : AttachFace) (facing : HorizontalDirection) : Direction :=
  match face with
  | .ceiling => .down
  | .floor => .up
  | .wall => facing.toDirection

def Lever.connectedDirection (s : Lever) : Direction := Blocks.connectedDirection s.face s.facing

def Button.connectedDirection (s : Button) : Direction :=
  Blocks.connectedDirection s.face s.facing

end Blocks

/-- A block state of the subset. -/
inductive Block
  | plain (id : Blocks.Plain.Id)
  | slab (s : Blocks.Slab)
  | glazedTerracotta (s : Blocks.GlazedTerracotta)
  | redstoneWire (s : Blocks.RedstoneWire)
  | redstoneTorch (s : Blocks.RedstoneTorch)
  | redstoneWallTorch (s : Blocks.RedstoneWallTorch)
  | repeater (s : Blocks.Repeater)
  | comparator (s : Blocks.Comparator)
  | observer (s : Blocks.Observer)
  | pistonBase (id : Blocks.PistonBase.Id) (s : Blocks.PistonBase)
  | pistonHead (s : Blocks.PistonHead)
  | movingPiston (s : Blocks.MovingPiston)
  | lever (s : Blocks.Lever)
  | button (id : Blocks.Button.Id) (s : Blocks.Button)
  | target (s : Blocks.Target)
  | redstoneLamp (s : Blocks.RedstoneLamp)
  | dropper (s : Blocks.Dropper)
  deriving DecidableEq, Repr

namespace Block

/-- Air. -/
def AIR : Block := .plain .air

instance : Inhabited Block := ⟨AIR⟩

/-- The block of a block state. -/
def id : Block → BlockId
  | .plain i => i.toBlockId
  | .slab _ => .stone_slab
  | .glazedTerracotta _ => .white_glazed_terracotta
  | .redstoneWire _ => .redstone_wire
  | .redstoneTorch _ => .redstone_torch
  | .redstoneWallTorch _ => .redstone_wall_torch
  | .repeater _ => .repeater
  | .comparator _ => .comparator
  | .observer _ => .observer
  | .pistonBase i _ => i.toBlockId
  | .pistonHead _ => .piston_head
  | .movingPiston _ => .moving_piston
  | .lever _ => .lever
  | .button i _ => i.toBlockId
  | .target _ => .target
  | .redstoneLamp _ => .redstone_lamp
  | .dropper _ => .dropper

/-- `state.is(block)`. -/
def is (b : Block) (i : BlockId) : Bool := b.id == i

/-- `f b`, with `b` evaluated first when it has no properties or is redstone dust, so that `f`
is applied to the block written out. This changes nothing (`pinned_eq`); it is for the Lean
kernel, which evaluates lazily and remembers results by the term they came from: a table of
behaviours applied to the written-out block is evaluated once for air, once for stone, and so
on, and not once for every expression that stands for one. -/
def pinned.{u} {α : Sort u} (b : Block) (f : Block → α) : α :=
  match b with
  | .plain i => f (.plain i)
  | .redstoneWire s => f (.redstoneWire s)
  | _ => f b

theorem pinned_eq.{u} {α : Sort u} (b : Block) (f : Block → α) : b.pinned f = f b := by
  cases b <;> rfl

/-- `Block.defaultBlockState()`: the state a block is registered with. A saved block state
that names the block without properties is this one. -/
def default : BlockId → Block
  | .stone_slab => .slab ⟨.bottom⟩
  | .white_glazed_terracotta => .glazedTerracotta ⟨.north⟩
  | .redstone_wire => .redstoneWire ⟨.none, .none, 0, .none, .none⟩
  | .redstone_torch => .redstoneTorch ⟨true⟩
  | .redstone_wall_torch => .redstoneWallTorch ⟨.north, true⟩
  | .repeater => .repeater ⟨0, .north, false, false⟩
  | .comparator => .comparator ⟨.north, .compare, false⟩
  | .observer => .observer ⟨.south, false⟩
  | .piston => .pistonBase .piston ⟨false, .north⟩
  | .sticky_piston => .pistonBase .sticky_piston ⟨false, .north⟩
  | .piston_head => .pistonHead ⟨.north, false, .normal⟩
  | .moving_piston => .movingPiston ⟨.north, .normal⟩
  | .lever => .lever ⟨.wall, .north, false⟩
  | .stone_button => .button .stone_button ⟨.wall, .north, false⟩
  | .oak_button => .button .oak_button ⟨.wall, .north, false⟩
  | .target => .target ⟨0⟩
  | .redstone_lamp => .redstoneLamp ⟨false⟩
  | .dropper => .dropper ⟨.north, false⟩
  | .air => .plain .air
  | .stone => .plain .stone
  | .quartz_block => .plain .quartz_block
  | .glass => .plain .glass
  | .obsidian => .plain .obsidian
  | .redstone_block => .plain .redstone_block
  | .slime_block => .plain .slime_block
  | .honey_block => .plain .honey_block

/-- The properties of the state, sorted by name, as they are written in a block state string. -/
def props : Block → List (String × String)
  | .plain _ => []
  | .slab s => [("type", s.type.name), ("waterlogged", "false")]
  | .glazedTerracotta s => [("facing", s.facing.name)]
  | .redstoneWire s =>
    [("east", s.east.name), ("north", s.north.name), ("power", toString s.power.val),
      ("south", s.south.name), ("west", s.west.name)]
  | .redstoneTorch s => [("lit", boolName s.lit)]
  | .redstoneWallTorch s => [("facing", s.facing.name), ("lit", boolName s.lit)]
  | .repeater s =>
    [("delay", toString s.delayValue), ("facing", s.facing.name), ("locked", boolName s.locked),
      ("powered", boolName s.powered)]
  | .comparator s =>
    [("facing", s.facing.name), ("mode", s.mode.name), ("powered", boolName s.powered)]
  | .observer s => [("facing", s.facing.name), ("powered", boolName s.powered)]
  | .pistonBase _ s => [("extended", boolName s.extended), ("facing", s.facing.name)]
  | .pistonHead s => [("facing", s.facing.name), ("short", boolName s.short), ("type", s.type.name)]
  | .movingPiston s => [("facing", s.facing.name), ("type", s.type.name)]
  | .lever s => [("face", s.face.name), ("facing", s.facing.name), ("powered", boolName s.powered)]
  | .button _ s =>
    [("face", s.face.name), ("facing", s.facing.name), ("powered", boolName s.powered)]
  | .target s => [("power", toString s.power.val)]
  | .redstoneLamp s => [("lit", boolName s.lit)]
  | .dropper s => [("facing", s.facing.name), ("triggered", boolName s.triggered)]

/-- The block state string, `minecraft:id[prop=value,...]`. -/
def toString (b : Block) : String :=
  match b.props with
  | [] => b.id.name
  | ps => b.id.name ++ "[" ++ ",".intercalate (ps.map fun (k, v) => k ++ "=" ++ v) ++ "]"

instance : ToString Block := ⟨toString⟩

/-- A number from 0 to 15. -/
def fin16? (s : String) : Option (Fin 16) := do
  let n ← s.toNat?
  if h : n < 16 then some ⟨n, h⟩ else none

/-- The state of the block `id` with the properties `ps` (all of them, in any order). -/
def ofProps? (id : BlockId) (ps : List (String × String)) : Option Block := do
  let get (k : String) : Option String := (ps.find? (·.1 == k)).map (·.2)
  let hor (k : String) : Option HorizontalDirection := get k >>= HorizontalDirection.ofName?
  let dir (k : String) : Option Direction := get k >>= Direction.ofName?
  let bool (k : String) : Option Bool := get k >>= boolOfName?
  let b : Block ← match id with
    | .stone_slab => do
      if get "waterlogged" != some "false" then none
      pure (.slab ⟨← get "type" >>= SlabType.ofName?⟩)
    | .white_glazed_terracotta => pure (.glazedTerracotta ⟨← hor "facing"⟩)
    | .redstone_wire =>
      let side (k : String) := get k >>= RedstoneSide.ofName?
      pure (.redstoneWire ⟨← side "east", ← side "north", ← get "power" >>= fin16?,
        ← side "south", ← side "west"⟩)
    | .redstone_torch => pure (.redstoneTorch ⟨← bool "lit"⟩)
    | .redstone_wall_torch => pure (.redstoneWallTorch ⟨← hor "facing", ← bool "lit"⟩)
    | .repeater => do
      let d ← get "delay" >>= String.toNat?
      let delay ← if h : 1 ≤ d ∧ d ≤ 4 then some (⟨d - 1, by omega⟩ : Fin 4) else none
      pure (.repeater ⟨delay, ← hor "facing", ← bool "locked", ← bool "powered"⟩)
    | .comparator =>
      pure (.comparator ⟨← hor "facing", ← get "mode" >>= ComparatorMode.ofName?, ← bool "powered"⟩)
    | .observer => pure (.observer ⟨← dir "facing", ← bool "powered"⟩)
    | .piston => pure (.pistonBase .piston ⟨← bool "extended", ← dir "facing"⟩)
    | .sticky_piston => pure (.pistonBase .sticky_piston ⟨← bool "extended", ← dir "facing"⟩)
    | .piston_head =>
      pure (.pistonHead ⟨← dir "facing", ← bool "short", ← get "type" >>= PistonType.ofName?⟩)
    | .moving_piston => pure (.movingPiston ⟨← dir "facing", ← get "type" >>= PistonType.ofName?⟩)
    | .lever => pure (.lever ⟨← get "face" >>= AttachFace.ofName?, ← hor "facing", ← bool "powered"⟩)
    | .stone_button =>
      pure (.button .stone_button ⟨← get "face" >>= AttachFace.ofName?, ← hor "facing",
        ← bool "powered"⟩)
    | .oak_button =>
      pure (.button .oak_button ⟨← get "face" >>= AttachFace.ofName?, ← hor "facing",
        ← bool "powered"⟩)
    | .target => pure (.target ⟨← get "power" >>= fin16?⟩)
    | .redstone_lamp => pure (.redstoneLamp ⟨← bool "lit"⟩)
    | .dropper => pure (.dropper ⟨← dir "facing", ← bool "triggered"⟩)
    | i => pure (.plain (← Blocks.Plain.Id.ofBlockId? i))
  -- every property is one of the state's, and no property is missing or repeated
  if (b.props.map (·.1)).length == ps.length && ps.all (fun (k, _) => b.props.any (·.1 == k)) then
    some b
  else none

/-- Reads a block state string, `minecraft:id` or `minecraft:id[prop=value,...]`. -/
def parse? (s : String) : Option Block := do
  let (name, rest) ← match s.splitOn "[" with
    | [name] => some (name, "")
    | [name, rest] => if rest.endsWith "]" then some (name, rest.replace "]" "") else none
    | _ => none
  let ps ← if rest.isEmpty then some [] else
    (rest.splitOn ",").mapM fun (kv : String) =>
      match kv.splitOn "=" with
      | [k, v] => some (k, v)
      | _ => none
  ofProps? (← BlockId.ofName? name) ps

end Block

end Redstone
