module

public import Redstone.Defs.Entity.Data.FallingBlock

/-!
# Entity data: projectile

A projectile such as an arrow, a snowball, an egg, a fireball or a wind charge (`Projectile`
and its subclasses). What is kept is what the flight of these and the hit of a block need: of
`Entity` the fire, the gravity flag and whether it was in water, of `Projectile` whether the
shot was announced, of `AbstractArrow` whether the arrow is in the ground, the block it hit,
how long it has been lying and how long it still shakes, of `AbstractHurtingProjectile` the
acceleration, of `LargeFireball` the power of its explosion, and of `AbstractArrow` what the
hit of an entity needs: the base damage, the critical flag, the pierce level and whether a
weapon is recorded. An entity that a piston moves (`Entity.move`) keeps the state of that in
`phys`, as the entities of `Redstone.Entity.Physics` do; a projectile never moves that way in
its own tick.

The owner and the item are not kept: no projectile of the model has an owner, and the item is
what a player would pick up.
-/

@[expose] public section

namespace Redstone.Entities

/-- The data of the entity besides `Base`. -/
structure Projectile where
  /-- `AbstractArrow.isInGround()` (`inGround`). -/
  inGround : Bool := false
  /-- `AbstractArrow.life` (`life`): the game ticks the arrow has been lying. -/
  life : Int := 0
  /-- `AbstractArrow.shakeTime` (`shake`). -/
  shake : Int := 0
  /-- `AbstractArrow.lastState` (`inBlockState`): the state of the block the arrow hit. -/
  lastState : Option Block := none
  /-- `Projectile.hasBeenShot` (`HasBeenShot`): the game event of the shot was sent. -/
  hasBeenShot : Bool := false
  /-- `Entity.getRemainingFireTicks()` (`Fire`). -/
  fire : Int := 0
  /-- `Entity.isNoGravity()` (`NoGravity`). -/
  noGravity : Bool := false
  /-- `Entity.tickCount`: the number of game ticks the entity has been ticked. Not saved. -/
  tickCount : Nat := 0
  /-- `Entity.firstTick`: `Entity.baseTick` has not run yet. Not saved. -/
  firstTick : Bool := true
  /-- `Entity.wasTouchingWater` (`isInWater()`): the projectile was in water when it last
  updated its fluid interaction (`Entity.baseTick`). Not saved. -/
  wasTouchingWater : Bool := false
  /-- `AbstractHurtingProjectile.accelerationPower` (`acceleration_power`): what a fireball or
  a wind charge gains in speed every tick. A projectile that is read from saved data without
  the key has 0.1, a wind charge too, although the game makes wind charges with none. -/
  accelerationPower : Float := 0.1
  /-- `LargeFireball.explosionPower` (`ExplosionPower`). -/
  explosionPower : Int := 1
  /-- `Entity.random`, the entity's own generator, once the model has drawn from it. `none`
  stands for the generator as the constructor of the entity left it. Not saved. -/
  random : Option JavaRandom := none
  /-- `AbstractArrow.baseDamage` (`damage`): the damage of an arrow at a speed of one block per
  tick. -/
  baseDamage : Float := 2.0
  /-- `AbstractArrow.isCritArrow()` (`crit`). -/
  crit : Bool := false
  /-- `AbstractArrow.getPierceLevel()` (`PierceLevel`). -/
  pierceLevel : Int := 0
  /-- `AbstractArrow.firedFromWeapon` (`weapon`) is recorded: its enchantments would change the
  damage of a hit. -/
  hasWeapon : Bool := false
  /-- The state of `Entity.move` (`Redstone.Entity.Physics`), which only a piston uses for a
  projectile. Of its saved fields only `fallDistance` is read; `noGravity`, `wasTouchingWater`,
  the fire and the generator of a projectile are the fields above. -/
  phys : Physics := {}
  deriving Repr, Inhabited

/-- Two values are equal (`==`) when the fields that the game saves agree. -/
instance : BEq Projectile :=
  ⟨fun a b => a.inGround == b.inGround && a.life == b.life && a.shake == b.shake &&
    a.lastState == b.lastState && a.hasBeenShot == b.hasBeenShot && a.fire == b.fire &&
    a.noGravity == b.noGravity && a.accelerationPower == b.accelerationPower &&
    a.explosionPower == b.explosionPower && a.baseDamage.toBits == b.baseDamage.toBits &&
    a.crit == b.crit && a.pierceLevel == b.pierceLevel && a.hasWeapon == b.hasWeapon &&
    a.phys.fallDistance.toBits == b.phys.fallDistance.toBits⟩

namespace Projectile

/-- Reads the data from the entity's saved NBT. Fields the model does not keep are ignored, and
so is a block state that cannot be read. -/
def ofNbt? (nbt : Nbt) : Option Projectile :=
  let lastState :=
    match nbt.get? "inBlockState" with
    | some (.string s) => (BlockId.ofName? s).map Block.default
    | some t => FallingBlock.blockOfNbt? t
    | none => none
  some {
    inGround := nbt.boolD "inGround" false
    life := nbt.intD "life" 0
    shake := nbt.intD "shake" 0 % 256
    lastState := lastState
    hasBeenShot := nbt.boolD "HasBeenShot" false
    fire := nbt.intD "Fire" 0
    noGravity := nbt.boolD "NoGravity" false
    -- `getDoubleOr`: a number of any type
    accelerationPower :=
      match nbt.get? "acceleration_power" with
      | some (.double bits) => Float.ofBits (UInt64.ofNat bits)
      | some (.float bits) => (Float32.ofBits (UInt32.ofNat bits)).toFloat
      | some t => (t.toInt?.map Float.ofInt).getD 0.1
      | none => 0.1
    explosionPower := nbt.intD "ExplosionPower" 1
    baseDamage :=
      match nbt.get? "damage" with
      | some (.double bits) => Float.ofBits (UInt64.ofNat bits)
      | _ => 2.0
    crit := nbt.boolD "crit" false
    pierceLevel := nbt.intD "PierceLevel" 0
    hasWeapon := (nbt.get? "weapon").isSome
    phys := { fallDistance :=
      match nbt.get? "fall_distance" with
      | some (.double bits) => Float.ofBits (UInt64.ofNat bits)
      | _ => 0 } }

/-- Whether a minecart and a projectile whose boxes meet act on each other, which is what
`Entity.Minecart.contact` asks for: never. A projectile cannot be pushed (`Entity.isPushable`)
and cannot be collided with (`Entity.canBeCollidedWith`), and a minecart picks up none. What a
projectile does to a minecart it hits is the projectile's business
(`Redstone.Entity.Projectile.hitEntity`). -/
def touchesMinecart (_d : Projectile) : Option Bool := some false

end Projectile

end Redstone.Entities
