module

public import RedstoneCore.Block.State

/-!
# The attributes of block states

The attributes of a block state that do not depend on its surroundings: whether it is air or a
conductor, how a piston reacts to it, which of its faces are sturdy. The table `Block.attrs`
was read off the full model this one replaced, whose tables were generated from the server
(`git show b8c92ea5~1:formal/Redstone/Redstone/Block/Generated/Attrs.lean`), for every one of the
1563 states of the palette it had then; the 12 states of the dropper, added later, were read off
`DispenserBlock` and `BlockBehaviour` of the decompiled server. In particular no state of the
palette is randomly ticking (`BlockState.isRandomlyTicking`), so random ticks do not arise in the
subset. Only the dropper has an analog output (`hasAnalogOutputSignal`); a comparator that reads
it leaves the subset (`Component.Comparator.getInputSignal`).

The faces of a `moving_piston` depend on its block entity, not on its state; its attributes
here say that it supports nothing, and `Level.supportAttrs?` refuses to answer for one.
-/

@[expose] public section

namespace Redstone

/-- `PushReaction`: how a block reacts to a piston. -/
inductive PushReaction
  /-- `NORMAL`: can be pushed and pulled. -/
  | push_pull
  /-- `PUSH_ONLY`: can be pushed but not pulled. -/
  | push
  /-- `DESTROY`: is broken when a piston pushes it. -/
  | popped
  /-- `BLOCK`: cannot be moved. -/
  | immoveable
  deriving DecidableEq, Repr

/-- The attributes of a block state. -/
structure Attrs where
  /-- `BlockState.isAir`. -/
  air : Bool := false
  /-- `BlockState.isRedstoneConductor`. -/
  conductor : Bool := false
  /-- `BlockState.isSolid`. -/
  solid : Bool := true
  /-- `BlockState.isSolidRender`. -/
  solidRender : Bool := false
  /-- `BlockState.canBeReplaced`. -/
  replaceable : Bool := false
  /-- `BlockState.isSignalSource`. -/
  signalSource : Bool := false
  /-- `BlockState.hasBlockEntity`. -/
  hasBlockEntity : Bool := false
  /-- `BlockState.hasAnalogOutputSignal`. -/
  analogOutput : Bool := false
  /-- `BlockState.getPistonPushReaction`. -/
  push : PushReaction := .push_pull
  /-- Faces sturdy with `SupportType.FULL`, as a mask of `Direction.bit`. -/
  sturdyFull : Nat := 0
  /-- Faces sturdy with `SupportType.CENTER`. -/
  sturdyCenter : Nat := 0
  /-- Faces sturdy with `SupportType.RIGID`. -/
  sturdyRigid : Nat := 0
  /-- The destroy speed is `-1.0`: the block cannot be broken, which also stops pistons. -/
  unbreakable : Bool := false
  deriving DecidableEq, Repr

namespace Attrs

/-- `BlockState.isFaceSturdy(level, pos, d)`. -/
def isFaceSturdy (a : Attrs) (d : Direction) : Bool := a.sturdyFull.testBit d.bit

/-- `isFaceSturdy` with `SupportType.CENTER`. -/
def isFaceSturdyCenter (a : Attrs) (d : Direction) : Bool := a.sturdyCenter.testBit d.bit

/-- `isFaceSturdy` with `SupportType.RIGID`. -/
def isFaceSturdyRigid (a : Attrs) (d : Direction) : Bool := a.sturdyRigid.testBit d.bit

/-- A full cube: solid, every face sturdy. -/
def cube (conductor : Bool) (solidRender : Bool := true) : Attrs :=
  { conductor, solidRender, sturdyFull := 63, sturdyCenter := 63, sturdyRigid := 63 }

/-- A thin component on the ground or on a face: not solid, broken by pistons. -/
def component (sturdy : Nat := 0) (hasBlockEntity : Bool := false) : Attrs :=
  { solid := false, signalSource := true, push := .popped, hasBlockEntity,
    sturdyFull := sturdy, sturdyCenter := sturdy, sturdyRigid := sturdy }

end Attrs

namespace Block

/-- The faces of an extended piston base, `(full, center, rigid)`, by facing. -/
def extendedBaseMasks : Direction → Nat × Nat × Nat
  | .down => (2, 2, 2)
  | .up => (1, 61, 1)
  | .north => (8, 59, 8)
  | .south => (4, 55, 4)
  | .west => (32, 47, 32)
  | .east => (16, 31, 16)

/-- The attributes of the block state. -/
def attrs : Block → Attrs
  | .plain .air => { air := true, solid := false, replaceable := true }
  | .plain .stone | .plain .quartz_block => .cube true
  | .plain .obsidian => { Attrs.cube true with push := .immoveable }
  | .plain .glass => .cube false (solidRender := false)
  | .plain .redstone_block => { Attrs.cube false with signalSource := true }
  | .plain .slime_block => .cube true (solidRender := false)
  | .plain .honey_block => { sturdyCenter := 1 }
  | .slab ⟨.top⟩ => { sturdyFull := 2, sturdyCenter := 2, sturdyRigid := 2 }
  | .slab ⟨.bottom⟩ => { sturdyFull := 1, sturdyCenter := 1, sturdyRigid := 1 }
  | .slab ⟨.double⟩ => .cube true
  | .glazedTerracotta _ => { Attrs.cube true with push := .push }
  | .redstoneWire _ | .redstoneTorch _ | .redstoneWallTorch _ | .lever _ | .button _ _ =>
    .component
  | .repeater _ => .component (sturdy := 1)
  | .comparator _ => .component (sturdy := 1) (hasBlockEntity := true)
  | .observer _ => { Attrs.cube false with signalSource := true }
  | .pistonBase _ s =>
    if s.extended then
      match extendedBaseMasks s.facing with
      | (f, c, r) => { push := .immoveable, sturdyFull := f, sturdyCenter := c, sturdyRigid := r }
    else { Attrs.cube false with push := .immoveable }
  | .pistonHead s =>
    let m := 2 ^ s.facing.bit
    let c := match s.facing with
      | .down | .up => 3
      | _ => m
    { push := .immoveable, sturdyFull := m, sturdyCenter := c, sturdyRigid := m }
  | .movingPiston _ => { push := .immoveable, hasBlockEntity := true, unbreakable := true }
  | .target _ => { Attrs.cube true with signalSource := true }
  | .redstoneLamp _ => .cube true
  -- `DispenserBlock`: `PushReaction.NORMAL`, but a block entity, so pistons cannot move it
  | .dropper _ => { Attrs.cube true with hasBlockEntity := true, analogOutput := true }

/-- `BlockState.isAir`. -/
def isAir (b : Block) : Bool := b.attrs.air

/-- `BlockState.isRedstoneConductor`, as an attribute of the state. -/
def isConductor (b : Block) : Bool := b.pinned fun b => b.attrs.conductor

/-- `BlockState.hasBlockEntity`. -/
def hasBlockEntity (b : Block) : Bool := b.attrs.hasBlockEntity

/-- `BlockState.hasAnalogOutputSignal`. -/
def hasAnalogOutputSignal (b : Block) : Bool := b.attrs.analogOutput

end Block

end Redstone
