module

public import Redstone.Defs.Basic.Pos
public import Redstone.Defs.Entity.Data.Base

/-!
# Entity data: tnt

Primed TNT (`PrimedTnt`): the fuse, the explosion power and the fall distance, which are saved
with the entity, and two fields of `Entity` that are not saved but decide where the entity
stands (`mainSupportingBlockPos`, `onGroundNoBlocks`), and whether it was in water at the end
of its last tick (`wasTouchingWater`).

Not kept: the displayed block state (`block_state`), the owner, `usedPortal`, the portal
cooldown, fire and air, which have no effect on what the model covers.
-/

@[expose] public section

namespace Redstone.Entities

/-- The data of the entity besides `Base`. -/
structure Tnt where
  /-- `getFuse()`: the game ticks left before the explosion (`fuse` in the saved data). -/
  fuse : Int
  /-- The bits of the `float` `explosionPower` (`explosion_power`; 4.0 when absent). -/
  explosionPower : UInt32
  /-- `Entity.fallDistance`, a `double` (`fall_distance`). -/
  fallDistance : Float
  /-- `Entity.mainSupportingBlockPos`: the block the entity stands on. Not saved. -/
  supportingBlock : Option Pos
  /-- `Entity.onGroundNoBlocks`: the entity was on the ground without a block under it. Not
  saved. -/
  onGroundNoBlocks : Bool
  /-- `Entity.wasTouchingWater` (`isInWater()`): the entity was in water when it last updated
  its fluid interaction, at the end of its tick. Not saved. -/
  wasTouchingWater : Bool := false
  /-- `Entity.pistonDeltas`: how far pistons have moved the entity along each axis in the game
  tick `pistonDeltasGameTime`. Not saved. -/
  pistonDeltas : Vec3 := ⟨0, 0, 0⟩
  /-- `Entity.pistonDeltasGameTime`. Not saved. -/
  pistonDeltasGameTime : Nat := 0
  /-- `Entity.stuckSpeedMultiplier`, set by blocks such as cobwebs. Not saved. -/
  stuckSpeedMultiplier : Vec3 := ⟨0, 0, 0⟩
  /-- `Entity.movementThisTick`: the movements made by others (the lid of a shulker box) since
  the effects of blocks were last applied, which the entity's next tick applies before its
  own. Not saved. -/
  movementThisTick : List Movement := []
  deriving Repr

namespace Tnt

/-- The data of a `PrimedTnt` right after its constructor: a fuse of 80 ticks and power 4. -/
instance : Inhabited Tnt :=
  ⟨{ fuse := 80, explosionPower := 0x40800000, fallDistance := 0.0, supportingBlock := none,
     onGroundNoBlocks := false }⟩

/-- Two primed TNT have the same data when their saved fields agree, the `double` bit for bit.
The fields that the game does not save are not compared. -/
instance : BEq Tnt :=
  ⟨fun a b => a.fuse == b.fuse && a.explosionPower == b.explosionPower &&
    a.fallDistance.toBits == b.fallDistance.toBits⟩

/-- `Mth.clamp(power, 0.0F, 128.0F)` on the bits of a `float`, as `readAdditionalSaveData`
applies it to `explosion_power`. -/
def clampPower (bits : Nat) : UInt32 :=
  let f := Float32.ofBits (UInt32.ofNat bits)
  if f < 0.0 then 0 else if f > 128.0 then 0x43000000 else UInt32.ofNat bits

/-- Reads the data from the entity's saved NBT (`readAdditionalSaveData` and
`Entity.load`). Fields the model does not keep are ignored. -/
def ofNbt? (nbt : Nbt) : Option Tnt :=
  let power :=
    match nbt.get? "explosion_power" with
    | some (.float bits) => clampPower bits
    | _ => 0x40800000
  let fall :=
    match nbt.get? "fall_distance" with
    | some (.double bits) => Float.ofBits (UInt64.ofNat bits)
    | _ => 0.0
  some { fuse := nbt.intD "fuse" 80, explosionPower := power, fallDistance := fall,
         supportingBlock := none, onGroundNoBlocks := false }

end Tnt

end Redstone.Entities
