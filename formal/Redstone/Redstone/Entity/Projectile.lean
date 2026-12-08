module

public import Redstone.Entity.Clip
public import Redstone.Entity.Still
public import Redstone.Entity.ExperienceOrb
public import Redstone.Component.Sculk
public import Redstone.Component.Fire
public import Redstone.Entity.Minecart

/-!
# Projectiles

Java classes: `Projectile` (`tick`, `hitTargetOrDeflectSelf`, `onHit`, `onHitBlock`),
`AbstractArrow` (`tick`, `stepMoveAndHit`, `onHitBlock`, `shouldFall`, `startFalling`,
`tickDespawn`), `Arrow`, `SpectralArrow`, `ThrownTrident`, `ThrowableProjectile` (`tick`),
`Snowball`, `ThrownEgg`, `ThrownExperienceBottle`, `AbstractHurtingProjectile` (`tick`,
`applyInertia`), `Fireball`, `SmallFireball`, `LargeFireball`, `AbstractWindCharge`,
`WindCharge`, `BreezeWindCharge`,
`ProjectileUtil` (`getHitResultOnMoveVector`), `Entity` (`baseTick`, `updateFluidInteraction`).

Arrows, spectral arrows, tridents, snowballs, eggs, bottles o' enchanting, fireballs and wind
charges fly. In every game tick a projectile follows the segment of its velocity through the
blocks (`Level.clip`, `Redstone.Entity.Clip`),
tells the blocks on its way that it is inside them (`Redstone.Entity.Touch`, which is how a
flying arrow presses a wooden button, a wooden pressure plate or a tripwire), slows down by the
drag of the air and speeds up by gravity. When the segment meets the collision shape of a block,
the block is told where and on which face it was hit (`Behaviour.onProjectileHit`), and the game
event `projectile_land` is sent. An arrow then stays in the block: it is put a twentieth of a
block back from the point of the hit, stops, and from then on grows older until it disappears
after 1200 ticks. When the block that holds it is gone (`shouldFall`), the arrow starts to fall
again (`startFalling`). A snowball or an egg disappears when it hits. So does a bottle o'
enchanting, which is heavier (its gravity is 0.07) and leaves three to eleven points of
experience as orbs a quarter of a block in front of the face it hit
(`ExperienceOrb.awardWithDirection`).

A fireball or a wind charge (`AbstractHurtingProjectile`) has no weight: every tick it gains
its acceleration along its way and loses a part of its speed. A small fireball burns and, where
it hits a block, lights a fire in front of the face it hit (and what a burning projectile
lights: TNT, a campfire, a candle). A large fireball explodes there, as a mob does
(`Level.ExplosionInteraction.MOB`, with fire, so only some of the drops of what it destroys
survive: `Redstone.Entity.Tnt.Explosion`). A wind charge bursts a quarter of a block in
front of the face: an explosion that destroys nothing and instead triggers the blocks it
reaches (`Level.ExplosionInteraction.TRIGGER`, `Redstone.Entity.Tnt.windChargeCalculator`):
doors, trapdoors and fence gates open or close, buttons are pressed, levers are pulled, bells
ring and candles go out (`Behaviour.onExplosionHit`), and entities are pushed away.

## Fluids

At the end of its tick (`Entity.baseTick`) a flying projectile looks which fluids its box
reaches (`Redstone.Entity.Fluid.update`): water and lava push it along their flow, and a
projectile that has just come into water makes a splash, which draws from its own generator. In
the tick after, a projectile that was in water is slowed down more than by air: an arrow keeps
six tenths of its speed (a trident 99 hundredths), a snowball, an egg or a fireball eight
tenths; a wind charge is not slowed down at all. Water that a projectile passes through puts
its fire out and lava sets it on fire (`fluidEffects`), and an arrow in water stops burning
(`isInWaterOrRain`). An arrow in the ground does not look at fluids any more, so it keeps
believing what it knew when it landed.

An arrow whose position lies inside the collision shape of a block gets stuck there.

## Fire

Fire and soul fire on the way of a projectile set it on fire for eight seconds
(`BaseFireBlock.fireIgnite`, through `Redstone.Entity.Touch`), as lava does for fifteen. A
projectile that burns lights the TNT (`Component.Tnt`), the candles and the campfires it hits,
melts the powder snow it passes through, and sets on fire the minecart it hits. A small fireball
burns all the time (`shouldBurn`), so a fire charge that a dispenser shoots through the fire
lit by the one before burns for eight seconds instead of one. Being hurt by fire or lava, and
burning down, does nothing to a projectile. It never rains on a projectile: the world of the
test harness has a biome without rain (`Level.isRainingAt`), so `isInWaterOrRain` and
`Entity.isInRain` only look at water.

## Entities

On its way a projectile can hit an entity (`ProjectileUtil.getEntityHitResult`, for an arrow
`getManyEntityHitResult`: `entityHits`), before the first block in its way. The model follows
the hits on minecarts (`VehicleEntity.hurtServer`, `hurtMinecart`): a minecart always takes a
hit, its damage adds up, and above 40 it breaks and drops itself and its load.

* An arrow (`arrowHitEntity`) does the damage of its speed times its base damage; a burning
  arrow sets the minecart on fire and makes a TNT minecart explode at once
  (`MinecartTNT.hurtServer`). The arrow is gone.
* A snowball or an egg hurts by nothing, which still counts as a hit: a burning one primes a
  TNT minecart.
* A small fireball sets the minecart on fire and hurts it by 5, which breaks it; a large one
  hurts it by 6 and explodes; a wind charge hurts it by 1 and bursts where it hit.

A projectile neither pushes a minecart nor stands in its way (`Entity.Minecart.contact`).

## Pistons and bubble columns

A piston, a slime block or a honey block moves an arrow as it moves any other entity
(`moveByPiston`, `Redstone.Entity.PistonPush`): an arrow in the ground is pushed along by the
block it sticks in, or falls when that block moves away; an arrow in flight is moved by the
piston and goes on with its velocity, which a slime block sets. A projectile in a bubble column
gains speed up or down (`Projectile.onInsideBubbleColumn`, `onAboveBubbleColumn`, in
`Redstone.Entity.Touch`), and a thrown projectile feels the columns around it in its first tick
(`handleFirstTickBubbleColumn`). Farmland or a path that turns to dirt under an arrow lifts it
(`Component.Ground.pushEntitiesUp`).

The numbers a projectile draws come from its own generator (`Entity.random`), which the test
harness seeds from the id of the entity (`Entity.randomAfterUuid`): an arrow draws one for the
pitch of the sound of every hit and three when it starts to fall, an egg draws one to decide
whether it hatches.

## What is left out

* Hits on entities other than minecarts. Whenever a projectile would hit another entity
  (`Entity.canBeHitByProjectile`: falling blocks, primed TNT, item frames, mobs, fireballs),
  or an entity whose size the model does not know lies in the level, the model sets
  `Level.overflow`. So does a hit that the order of the game's entity sections decides (two
  entities met at the same distance), the hit of a trident, of an arrow that pierces or that
  was shot from a weapon (enchantments) on a minecart, and that of a bottle o' enchanting,
  whose orbs fly back along its way (`awardWithDirection` with the reversed velocity). A wind
  charge does not hit another wind charge.
* A trident is an arrow here: its owner (loyalty) and its enchantments (channeling, which calls
  lightning on a rod) are not modelled.
* Every other projectile: ender pearls, potions and fireworks set `Level.overflow`: they have
  a life of their own.
* An orb of a bottle o' enchanting that appears inside the collision shape of a block: the game
  looks for the nearest free place within a quarter of a block
  (`ExperienceOrb.unstuckIfPossible`). Under a full block that the bottle hit from below there
  is none, and the orb stays where it is; that is modelled. In every other case the model sets
  `Level.overflow`. Dragon fireballs and wither skulls are not
  projectiles of the model at all (`projectileTypes`).
* The box of a wind charge lies 0.15 below its position (`AbstractWindCharge.makeBoundingBox`).
  The flight, the fluids and the blocks it touches use that box. The blocks are found along the
  way of the position moved down by as much, which can differ from the game in the last bit of
  a way that is not level; and the units that look for entities in a box (pressure plates,
  tripwire, the hits of other projectiles) use the box of `Redstone.Entity.Still`, which is
  not moved down.
* Pistons that move a projectile other than an arrow: snowballs, eggs, bottles, fireballs and
  wind charges make sounds and game events when they are moved on the ground, and the box of a
  wind charge lies below its position; the model sets `Level.overflow`.
* The game rule `mob_griefing` has its default value, and no projectile has an owner: a
  projectile may always interact with blocks (`mayInteract`), and a wind charge is never
  deflected.
* An egg that hatches (one in eight): the chicken is a mob, and the model sets
  `Level.overflow`.
* The owner of a projectile (`leftOwner`, statistics, advancements, the sender of vibrations),
  the rotation, the pierce level and enchanted weapons, the world border
  (`clipIncludingBorder`), portals, and `noPhysics` (a trident coming back).
* A block of amethyst, a cluster or a bud chimes when it is hit, at a pitch drawn from the
  generator of the level (`AmethystBlock.onProjectileHit`), and a burning projectile lights a
  candle or a campfire (`AbstractCandleBlock.onProjectileHit`,
  `CampfireBlock.onProjectileHit`): these are done here (`onHitBlock`), since only the
  projectile knows whether it burns.
* A cauldron of lava sets a projectile on fire where the projectile meets the shape of the
  filled cauldron, which the model does not have: when the way of a projectile meets one, the
  model sets `Level.overflow` (`meetsLavaCauldron`). A burning projectile that meets a cauldron
  of water or of powder snow, which would put it out and lose a level, sets it as well
  (`Redstone.Entity.Touch`).
* The owner of a projectile, which the game names as the source of the game event of the shot
  and writes into a vibration (`projectile_owner`): no projectile of the model has an owner
  that is in the world, so the shot has no source.

## Scenarios that wait in `conformance/data/pending/scenarios/projectile`

* `egg-hatches-floor` and `egg-hatches-target`: the egg hatches (its own generator decides,
  one in eight) when it lands on the floor (tick 17) or on a target block (tick 3), and the
  chicken is a mob, which the model leaves out: it sets `Level.overflow`.

The scenarios of the fireballs and the wind charges in `conformance/data/scenarios/projectile` are
written by `conformance/data/palettes/wind_charge_gen.py`; those of projectiles that pass through
fire, hit minecarts, are moved by pistons, meet bubble columns and are lifted out of farmland, in
`conformance/data/scenarios/projectile-interactions`, by
`conformance/data/palettes/projectile_interactions_gen.py`.
-/

@[expose] public section

namespace Redstone.Entity.Projectile

/-- The entity types whose tick is that of `AbstractArrow`. A trident is one of them as long as
it has no owner to return to and no enchantment, which is all the model knows of a trident. -/
def arrowTypes : List String :=
  ["minecraft:arrow", "minecraft:spectral_arrow", "minecraft:trident"]

/-- The entity types whose tick is that of `ThrowableProjectile` and that disappear on a hit
without doing more to blocks. -/
def throwableTypes : List String :=
  ["minecraft:snowball", "minecraft:egg", "minecraft:experience_bottle"]

/-- The entity types whose tick is that of `AbstractHurtingProjectile` and that the model
follows: the fireballs and the wind charges (`Redstone.Entity.Tnt.windChargeTypes`). -/
def hurtingTypes : List String :=
  ["minecraft:fireball", "minecraft:small_fireball"] ++ Tnt.windChargeTypes

/-- `EntityType.getDimensions` of an arrow, which is `0.5F` wide and `0.5F` high. -/
def arrowDims : Dimensions := .ofBits 0x3f000000 0x3f000000

/-- `EntityType.getDimensions` of a snowball or an egg: `0.25F` wide and `0.25F` high. -/
def throwableDims : Dimensions := .ofBits 0x3e800000 0x3e800000

/-- `EntityType.getDimensions` of a small fireball or a wind charge: `0.3125F` wide and
`0.3125F` high. -/
def smallDims : Dimensions := .ofBits 0x3ea00000 0x3ea00000

/-- `EntityType.getDimensions` of a large fireball: `1.0F` wide and `1.0F` high. -/
def fireballDims : Dimensions := .ofBits 0x3f800000 0x3f800000

/-- `0.99F`, the drag of the air on a projectile (`getAirDrag`), as a `double`. -/
def airDrag : Float := Phys.f 0x3f7d70a4

/-- `0.15F`, by which the box of a wind charge lies below its position
(`AbstractWindCharge.makeBoundingBox`), as a `double`. -/
def windChargeOffset : Float := Phys.f 0x3e19999a

/-- The position from which the box of a projectile of the type named `type` is made: the
position itself, or, for a wind charge, the point `windChargeOffset` below it. -/
def boxOrigin (type : String) (pos : Vec3) : Vec3 :=
  if Tnt.windChargeTypes.contains type then ⟨pos.x, pos.y - windChargeOffset, pos.z⟩ else pos

/-- The projectile with index `i`: the entity, its type and its data. -/
def get? (i : Nat) : M (Option (Entity × String × Entities.Projectile)) := do
  match (← get).entity? i with
  | some e =>
    match e.data with
    | .projectile type d => return some (e, type, d)
    | _ => return none
  | none => return none

/-- Changes the data of the projectile with index `i`. -/
def modifyData (i : Nat) (g : Entities.Projectile → Entities.Projectile) : M Unit :=
  Level.modifyEntity i fun e =>
    match e.data with
    | .projectile type d => { e with data := .projectile type (g d) }
    | _ => e

/-- `Entity.setPos(pos)` for the entity with index `i`. -/
def setPos (i : Nat) (pos : Vec3) : M Unit :=
  Level.modifyEntity i fun e => { e with base := { e.base with pos := pos } }

/-- `Entity.setDeltaMovement(motion)` for the entity with index `i`. -/
def setMotion (i : Nat) (motion : Vec3) : M Unit :=
  Level.modifyEntity i fun e => { e with base := { e.base with motion := motion } }

/-- The projectile's own generator (`Entity.random`). -/
def random (e : Entity) (d : Entities.Projectile) : JavaRandom :=
  d.random.getD (Entity.randomAfterUuid e.id)

/-- `RandomSource.nextFloat()` of the generator of the projectile with index `i`, as the
numerator of a fraction with denominator `2 ^ 24`. -/
def nextFloat (i : Nat) : M Nat := do
  let some (e, _, d) ← get? i | return 0
  let (n, r) := (random e d).nextFloat24
  modifyData i fun d => { d with random := some r }
  return n

/-- `Entity.isPickable()` as far as the model can tell: what a projectile can hit. Items,
experience orbs, lightning and the projectiles that cannot be redirected are not pickable. -/
def isPickable (e : Entity) : Bool :=
  match e.data with
  | .item _ | .experienceOrb _ | .lightning _ => false
  | .projectile type _ =>
    type ∈ ["minecraft:fireball", "minecraft:small_fireball", "minecraft:wind_charge",
      "minecraft:breeze_wind_charge", "minecraft:dragon_fireball", "minecraft:wither_skull"]
  | .other type d => !(type == "minecraft:marker" || type == "minecraft:area_effect_cloud" ||
      type == "minecraft:interaction" || type.endsWith "_display" ||
      (type == "minecraft:armor_stand" && d.marker))
  | _ => true

/-- `ProjectileUtil.computeMargin(source)`: how much the box of an entity is widened for a
projectile that has been ticked `tickCount` times, as a `double`. -/
def computeMargin (tickCount : Nat) : Float :=
  let m : Float32 := (Float32.ofNat tickCount - 2) / 20
  let m := if m ≤ Float32.ofBits 0x3e99999a then m else Float32.ofBits 0x3e99999a
  (if m ≥ 0 then m else 0).toFloat

/-- `Vec3.distanceToSqr(other)`. -/
def distanceToSqr (a b : Vec3) : Float :=
  let dx := b.x - a.x
  let dy := b.y - a.y
  let dz := b.z - a.z
  dx * dx + dy * dy + dz * dz

/-- An entity that the way of a projectile meets (`EntityHitResult`): the entity and the point
of the hit. -/
structure EntityHit where
  /-- `getEntity()`. -/
  entity : Entity
  /-- `getLocation()`. -/
  location : Vec3

/-- The entity search of `ProjectileUtil.getEntityHitResult` (for a thrown projectile) and of
`ProjectileUtil.getManyEntityHitResult` (for an arrow, if `arrow`) for the projectile with
index `i`, whose way goes from `start` to `stop`: the entities that can be hit
(`canBeHitByProjectile`), whose box meets `area`, and whose box, or whose box widened by
`margin`, the way enters, each with the point of the hit, in the order of the level's list.

* A thrown projectile, a fireball or a wind charge hits the widened box where the way enters it.
* An arrow hits the box itself where the way enters it. Otherwise, if the margin is positive
  and the way enters the widened box, the game looks along the line from that point to the
  centre of the box, up to the first block in between: if that line meets the box, the arrow
  hits it at the point on the widened box (`projectSurfaceHitLocation` is false).

The box of an item frame is that of `Redstone.Entity.Hanging`. `skip` holds for the entities
that the projectile cannot hit besides those (`canHitEntity`).
The flag tells that an entity of unknown size lay in the level, or that a block whose collision
shape is not modelled lay on a line the arrow looked along; the caller then sets
`Level.overflow`. -/
def entityHits (l : Level) (i : Nat) (area : AABB) (start stop : Vec3) (margin : Float)
    (arrow : Bool) (skip : Entity → Bool := fun _ => false) : List EntityHit × Bool :=
  l.entities.foldr (init := ([], false)) fun o (hits, unknown) =>
    if o.index == i || !isPickable o || skip o then (hits, unknown)
    else
      let box? :=
        match o.data with
        | .itemFrame _ d => some (Hanging.boundingBox d)
        | _ => Still.boundingBox? o
      match box? with
      | none => (hits, true)
      | some box =>
        if !box.intersects area then (hits, unknown)
        else if !arrow then
          match (box.inflate margin margin margin).clip start stop with
          | some location => (⟨o, location⟩ :: hits, unknown)
          | none => (hits, unknown)
        else
          match box.clip start stop with
          | some location => (⟨o, location⟩ :: hits, unknown)
          | none =>
            if margin ≤ 0.0 then (hits, unknown)
            else
              match (box.inflate margin margin margin).clip start stop with
              | none => (hits, unknown)
              | some outside =>
                let center := box.center
                let (blockHit, unmodelled) := l.clip outside center
                let towards := if blockHit.miss then center else blockHit.location
                if (box.clip outside towards).isSome then
                  (⟨o, outside⟩ :: hits, unknown || unmodelled)
                else (hits, unknown || unmodelled)

/-- The entity a thrown projectile, a fireball or a wind charge hits
(`ProjectileUtil.getEntityHitResult`): of the hits of `entityHits`, the one nearest to `start`.
The flag tells that two hits were equally near, where the game takes the first in the order of
its entity sections, which the model does not follow; the caller sets `Level.overflow`. -/
def nearestHit (start : Vec3) (hits : List EntityHit) : Option EntityHit × Bool :=
  hits.foldl (init := (none, false)) fun (best, tie) h =>
    match best with
    | none => (some h, tie)
    | some b =>
      let dh := distanceToSqr start h.location
      let db := distanceToSqr start b.location
      if dh < db then (some h, false) else (best, tie || dh == db)

/-- The entity an arrow hits first (`AbstractArrow.stepMoveAndHit`): of the hits of
`entityHits`, sorted by the distance from `start` to the position of the entity, the first. The
flag tells that another entity was as far, where the order of the game's entity sections
decides; the caller sets `Level.overflow`. -/
def firstArrowHit (start : Vec3) (hits : List EntityHit) : Option EntityHit × Bool :=
  hits.foldl (init := (none, false)) fun (best, tie) h =>
    match best with
    | none => (some h, tie)
    | some b =>
      let dh := distanceToSqr start h.entity.base.pos
      let db := distanceToSqr start b.entity.base.pos
      if dh < db then (some h, false) else (best, tie || dh == db)

/-- A cauldron of lava touches `box`. It would set the projectile on fire
(`LavaCauldronBlock.entityInside`), as lava does, but only where the projectile meets the shape
of the filled cauldron (`getEntityInsideCollisionShape`), which the model does not have; the
caller sets `Level.overflow`. The box is more than the game asks for, so this holds more often
than the game acts. (A burning projectile that meets a cauldron of water or of powder snow sets
`Level.overflow` in `Redstone.Entity.Touch`.) -/
def meetsLavaCauldron (l : Level) (box : AABB) : Bool :=
  (PlacedShape.range (Phys.floor box.minX) (Phys.floor box.maxX + 1)).any fun x =>
    (PlacedShape.range (Phys.floor box.minY) (Phys.floor box.maxY + 1)).any fun y =>
      (PlacedShape.range (Phys.floor box.minZ) (Phys.floor box.maxZ + 1)).any fun z =>
        (l.blockAt ⟨x, y, z⟩).is .lava_cauldron

/-- The block the entity with index `i` steps on (`getOnPosLegacy`), if it is on the ground. -/
def effectPos (i : Nat) : M (Option Pos) := do
  let l ← get
  let some e := l.entity? i | return none
  return if e.base.onGround then some (Entity.getOnPosLegacy l e) else none

/-- `ThrowableProjectile.handleFirstTickBubbleColumn` for the projectile with index `i`, whose
box is `box`: in its first tick, every bubble column in the blocks the box reaches
(`LevelReader.findBlocksIn`) acts on it as on an entity precisely inside it
(`Entity.Touch.bubbleColumnInside`). -/
def handleFirstTickBubbleColumn (i : Nat) (box : AABB) : M Unit := do
  for p in box.blocks do
    if let .bubbleColumn column := (← get).blockAt p then
      Touch.bubbleColumnInside i column.drag p

/-- What the fluids and the blocks on the way of the projectile with index `i` do to it
(`InsideBlockEffectApplier.applyAndClear`): water and powder snow put its fire out
(`Entity.clearFire`), lava sets it on fire for fifteen seconds (`Entity.lavaIgnite`; no
projectile of the model is immune to fire), and fire or soul fire for eight seconds
(`BaseFireBlock.fireIgnite`; a projectile that was put out waits a tick, its fire ticks going
up by one from below zero). Being hurt by lava or by fire does nothing to a projectile
(`Projectile.hurtServer` only marks it as hurt, `AbstractHurtingProjectile.hurtServer` does
nothing). A burning projectile melts the powder snow it is in.

Then the end of `Entity.applyEffectsFromBlocks`: a projectile that burned and no longer does
hisses, at a pitch of two numbers from its own generator (`playEntityOnFireExtinguishedSound`,
which a fireball overrides with nothing), and the fire ticks of a projectile that neither burns
nor was set on fire are set to zero (`-getFireImmuneTicks()`). -/
def fluidEffects (i : Nat) (effects : List Entity.Touch.FluidEffect) : M Unit := do
  let some (_, _, before) ← get? i | return
  for effect in effects do
    match effect with
    | .extinguish => modifyData i fun d => { d with fire := min 0 d.fire }
    | .lavaIgnite => modifyData i fun d => { d with fire := max d.fire 300 }
    | .lavaHurt | .fireHurt _ => pure ()
    | .fireIgnite =>
      modifyData i fun d =>
        let fire := if d.fire < 0 then d.fire + 1 else d.fire
        { d with fire := if fire ≥ 0 && fire < 160 then 160 else fire }
    -- a burning projectile destroys the powder snow it is in (`PowderSnowBlock.entityInside`)
    | .meltPowderSnow p =>
      if let some (_, _, d) ← get? i then
        if d.fire > 0 then discard <| Level.destroyBlock p false
  let some (e, type, d) ← get? i | return
  if before.fire > 0 && d.fire ≤ 0 &&
      !(type == "minecraft:fireball" || type == "minecraft:small_fireball") then
    let r := ((random e d).nextFloat24.2).nextFloat24.2
    modifyData i fun d => { d with random := some r }
  if d.fire ≤ 0 && d.fire ≤ before.fire then modifyData i fun d => { d with fire := 0 }

/-- `Entity.updateFluidInteraction` for the projectile with index `i`, whose box is that of
`dims` at the point `origin` and whose width is the `float` with the bits `width`. A projectile
that has just come into water, and is not in its first tick, makes a splash
(`doWaterSplashEffect`: numbers from its own generator, and a game event). If fluids push it
(`isPushedByFluid`, given as `pushed`), water and lava push it along their flow. -/
def updateFluidInteraction (dims : Dimensions) (width : UInt32) (pushed : Bool) (i : Nat) :
    M Unit := do
  let some (e, type, d) ← get? i | return
  let box := dims.box (boxOrigin type e.base.pos)
  let l ← get
  let found := Entity.Fluid.update l box (ignoreCurrent := !pushed)
  let inWater := found.inWater
  if inWater && !d.wasTouchingWater && !d.firstTick then
    modifyData i fun d =>
      { d with random := some (Entity.Fluid.splashRandom (random e d) width) }
    -- `this.gameEvent(GameEvent.SPLASH)`, where the projectile is
    Component.Sculk.entityGameEvent "minecraft:splash" i e.base.pos
  modifyData i fun d => { d with wasTouchingWater := inWater }
  if pushed then setMotion i (found.push e.base.motion)

/-- `Projectile.tick`, after the subclass has moved the projectile: the game event of the shot,
once, and then `Entity.baseTick`, in which the projectile looks at the fluids around it
(`updateFluidInteraction`), a burning projectile burns down and a projectile that fell out of
the world is removed. `width` is the width of the entity type as the bits of a `float`, and
`pushed` tells whether fluids push the projectile (`isPushedByFluid`). -/
def baseTick (dims : Dimensions) (i : Nat) (width : UInt32) (pushed : Bool := true) : M Unit := do
  let some (e, _, d) ← get? i | return
  if !d.hasBeenShot then
    -- `this.gameEvent(GameEvent.PROJECTILE_SHOOT, this.getOwner())`, where the projectile is
    Component.Sculk.onGameEventAt "minecraft:projectile_shoot" e.base.pos {}
    modifyData i fun d => { d with hasBeenShot := true }
  updateFluidInteraction dims width pushed i
  modifyData i fun d =>
    { d with fire := if d.fire > 0 then d.fire - 1 else d.fire, firstTick := false }
  -- `checkBelowWorld`
  if e.base.pos.y < -128 then Level.removeEntity i

/-- `Projectile.onHitBlock(hitResult)`: the block that was hit is told. -/
def onHitBlock (i : Nat) (hit : BlockHitResult) : M Unit := do
  let state ← Level.getBlock hit.blockPos
  let burning := ((← get? i).any fun (_, _, d) => d.fire > 0)
  match state with
  | .amethystCluster _ _ =>
    -- `AmethystBlock.onProjectileHit`: the pitch of the chime
    modify fun l => { l with random := l.random.nextFloat24.2 }
  | .candle id s =>
    -- `AbstractCandleBlock.onProjectileHit`, `CandleBlock.canBeLit`, `setLit`
    if burning && !s.lit && !s.waterlogged then
      discard <| Level.setBlock hit.blockPos (.candle id { s with lit := true }) 11
  | .campfire id s =>
    -- `CampfireBlock.onProjectileHit`: a burning projectile lights the fire
    if burning && !s.lit && !s.waterlogged then
      discard <| Level.setBlock hit.blockPos (.campfire id { s with lit := true }) 11
  | _ =>
    if state.is .amethyst_block || state.is .budding_amethyst then
      modify fun l => { l with random := l.random.nextFloat24.2 }
  (← Level.behaviour state).onProjectileHit hit.blockPos hit.direction hit.location i

/-- The end of `Projectile.onHit(hitResult)` for a block: the game event of the landing. -/
def landed (i : Nat) (hit : BlockHitResult) : M Unit := do
  Level.gameEvent "minecraft:projectile_land" hit.blockPos
    { sourceEntity := some (.entity i), affectedState := some (← Level.getBlock hit.blockPos) }

/-! ### Hits on entities -/

/-- `Entity.igniteForTicks(ticks)` for the minecart with index `j`: it burns for `ticks`, unless
it already burns for longer. -/
def igniteMinecart (j : Nat) (ticks : Int) : M Unit :=
  Level.modifyEntity j fun e =>
    match e.data with
    | .minecart kind d =>
      if d.remainingFireTicks < ticks then
        { e with data := .minecart kind { d with remainingFireTicks := ticks } }
      else e
    | _ => e

/-- `VehicleEntity.hurtServer(level, source, damage)` for the minecart with index `j`, hurt by
the projectile with index `i`, which is the direct source (`DamageSource.getDirectEntity`). It
always succeeds: the damage adds up and is announced, and a minecart whose damage exceeds 40
breaks and drops itself and its load. A projectile that burns ignites a TNT minecart
(`MinecartTNT.damageSourceIgnitesTnt`): such a source destroys it at once
(`shouldSourceDestroy`), which primes it; a projectile that does not burn breaks a slow TNT
minecart like any other and primes a fast one (`MinecartTNT.destroy`). This is what
`Entity.Minecart.hurtByBlock` does for a block that is or is not fire, with the items that a
broken minecart drops made in the tick of the projectile. -/
def hurtMinecart (i j : Nat) (damage : Float32) (burning : Bool) : M Unit :=
  Minecart.hurtByBlock j (i + 1) damage burning

/-- The end of `Projectile.onHit(hitResult)` for an entity: the game event of the landing, where
the projectile hit the entity. -/
def landedOnEntity (i : Nat) (hit : EntityHit) : M Unit :=
  Component.Sculk.onGameEventAt "minecraft:projectile_land" hit.location
    { sourceEntity := some (.entity i) }

/-- `AbstractArrow.onHitEntity(hitResult)` for the arrow with index `i` and the rest of
`Projectile.onHit`, for a minecart that it hits; any other entity sets `Level.overflow`, and so
do a trident (`ThrownTrident.onHitEntity`), an arrow that pierces and one shot from a weapon,
whose enchantments the model does not have.

The damage is the speed of the arrow (as a `float`) times its base damage, rounded up; a
critical arrow adds a draw from its own generator. A burning arrow sets the minecart on fire for
five seconds (`igniteForSeconds`). Then the minecart is hurt (`hurtMinecart`), except that a
burning arrow makes a TNT minecart explode at once (`MinecartTNT.hurtServer`), with the square
of the speed of the arrow as the speed of the explosion. The minecart always takes the hit, so
the arrow draws the pitch of its sound and is discarded; the caller removes it at the end of
its tick, which the game goes on with. -/
def arrowHitEntity (i : Nat) (hit : EntityHit) : M Unit := do
  let some (e, type, d) ← get? i | return
  let .minecart _ _ := hit.entity.data
    | Level.setOverflow
  if type == "minecraft:trident" || d.pierceLevel > 0 || d.hasWeapon then Level.setOverflow
  let j := hit.entity.index
  -- `(float)this.getDeltaMovement().length()`, and `Mth.ceil(Mth.clamp(pow * damage, ...))`
  let pow := Phys.toFloat32 e.base.motion.lengthSqr.sqrt
  let raw := pow * d.baseDamage
  let clamped := if raw < 0.0 then 0.0 else Phys.min raw 2147483647.0
  let damage : Nat := clamped.ceil.toUInt64.toNat
  let damage ←
    if d.crit then do
      let (n, r) := (random e d).nextInt (damage / 2 + 2)
      modifyData i fun d => { d with random := some r }
      pure (min (damage + n) 2147483647)
    else pure damage
  let burning := d.fire > 0
  if burning then igniteMinecart j 100
  match (← get).entity? j with
  | some ⟨_, base, .minecart .tnt md⟩ =>
    if burning then
      let cart : Minecart.Cart :=
        { index := j, kind := .tnt, pos := base.pos, motion := base.motion
          onGround := base.onGround, d := md, alive := true, actor := i + 1 }
      discard <| (Minecart.explode e.base.motion.lengthSqr).run cart
    else hurtMinecart i j (Float32.ofNat damage) false
  | some _ => hurtMinecart i j (Float32.ofNat damage) burning
  | none => pure ()
  -- the pitch of the sound
  discard <| nextFloat i
  landedOnEntity i hit

/-- `onHitEntity` of a snowball, an egg or a bottle o' enchanting with the rest of
`Projectile.onHit` and of the subclass's `onHit`, for the projectile with index `i` of the type
named `type` and a minecart that it hits; any other entity sets `Level.overflow`. A snowball or
an egg hurts the minecart by nothing (`hurt(…, 0)`), which still counts as a hit
(`hurtMinecart`); a bottle o' enchanting does nothing to it, but its orbs fly back along its way
(`awardWithDirection` with the reversed velocity), which the model does not have: it sets
`Level.overflow`. Then the landing is announced, one egg in eight hatches (`Level.overflow`),
and the projectile is gone. -/
def throwableHitEntity (i : Nat) (type : String) (hit : EntityHit) : M Unit := do
  let some (e, _, d) ← get? i | return
  let .minecart _ _ := hit.entity.data
    | Level.setOverflow
  if type == "minecraft:experience_bottle" then Level.setOverflow
  else hurtMinecart i hit.entity.index 0.0 (d.fire > 0)
  landedOnEntity i hit
  if type == "minecraft:egg" then
    if ((random e d).nextInt 8).1 == 0 then Level.setOverflow
  Level.removeEntity i

/-- `AbstractArrow.shouldFall` for an arrow in the ground: no block collides with the small box
around its position (`new AABB(position, position).inflate(0.06)`). While a piston moves the
arrow, the blocks that move in `noClip` are not in the way (`PistonMovingBlockEntity.NOCLIP`).
The flag tells that a block whose collision shape is not modelled was near. -/
def shouldFall (l : Level) (pos : Vec3) (noClip : Option Direction := none) : Bool × Bool :=
  let box := (AABB.of pos.x pos.y pos.z pos.x pos.y pos.z).inflate 0.06 0.06 0.06
  let (shapes, unmodelled) := l.blockCollisions box noClip
  (shapes.isEmpty, unmodelled)

/-- `RandomSource.nextFloat() * 0.2F`, as a `double`. -/
def fallFactor (n : Nat) : Float := (Float32.ofNat n / 16777216 * Float32.ofBits 0x3e4ccccd).toFloat

/-- `AbstractArrow.startFalling`: the arrow is no longer in the ground, keeps a random part of
its velocity, and is young again. -/
def startFalling (i : Nat) : M Unit := do
  let x ← nextFloat i
  let y ← nextFloat i
  let z ← nextFloat i
  Level.modifyEntity i fun e =>
    { e with base := { e.base with
        motion := e.base.motion.mul (fallFactor x) (fallFactor y) (fallFactor z) } }
  modifyData i fun d => { d with inGround := false, life := 0 }

/-- `AbstractArrow.onHitBlock(hitResult)` and the rest of `Projectile.onHit`: the block is told,
then the arrow backs out a twentieth of a block against its velocity, stops and is in the
ground. -/
def arrowOnHit (i : Nat) (hit : BlockHitResult) : M Unit := do
  let lastState ← Level.getBlock hit.blockPos
  modifyData i fun d => { d with lastState := some lastState }
  onHitBlock i hit
  let some (e, _, _) ← get? i | return
  let movement := e.base.motion
  -- `new Vec3(signum(x), signum(y), signum(z)).scale(0.05F)`
  let back (v : Float) : Float :=
    if v > 0.0 then Phys.f 0x3d4ccccd else if v < 0.0 then -Phys.f 0x3d4ccccd else 0.0
  setPos i (e.base.pos.sub ⟨back movement.x, back movement.y, back movement.z⟩)
  setMotion i .zero
  -- the pitch of the sound
  discard <| nextFloat i
  modifyData i fun d => { d with inGround := true, shake := 7 }
  landed i hit

/-- `AbstractArrow.getWaterInertia()` as a `double`: `0.6F`, and `0.99F` for a trident. -/
def waterInertia (type : String) : Float :=
  if type == "minecraft:trident" then Phys.f 0x3f7d70a4 else Phys.f 0x3f19999a

/-- The part of `AbstractArrow.tick` for an arrow that flies: the drag of water, if the arrow
was in water, `stepMoveAndHit` along the velocity it had before that, the drag of the air if it
was not in water, gravity, and `Projectile.tick`.

In `stepMoveAndHit` the arrow goes up to the first entity it hits on its way to the first
block (`firstArrowHit`), or else to the block, tells the blocks on that way, and hits the
entity (`arrowHitEntity`) or the block. An arrow that hit an entity is discarded, but the game
goes on with its tick (the drag, gravity and `Projectile.tick` of a removed entity, which may
still announce its shot or a splash); the model removes it at the end. -/
def arrowFly (i : Nat) : M Unit := do
  let some (e, type, d) ← get? i | return
  let l ← get
  let start := e.base.pos
  let movement := e.base.motion
  if d.wasTouchingWater then
    let inertia := waterInertia type
    setMotion i (movement.mul inertia inertia inertia)
  if meetsLavaCauldron l ((arrowDims.box start).expandTowards movement) then Level.setOverflow
  let (hit, unmodelled) := l.clip start (start.add movement)
  if unmodelled then Level.setOverflow
  -- `stepMoveAndHit`: `getBoundingBox().expandTowards(getDeltaMovement()).inflate(1.0)`
  let motion := ((← get? i).map fun (e, _, _) => e.base.motion).getD movement
  let area := ((arrowDims.box start).expandTowards motion).inflate 1.0 1.0 1.0
  let (hits, unknown) :=
    entityHits l i area start hit.location (computeMargin d.tickCount) true
  let (entityHit, tie) := firstArrowHit start hits
  if unknown || tie then Level.setOverflow
  let stop := match entityHit with
    | some h => h.location
    | none => hit.location
  setPos i stop
  Touch.applyEffectsFromBlocks arrowDims i (← effectPos i) [⟨start, stop, none⟩]
    (fluidEffects i)
  let mut discarded := false
  match entityHit with
  | some h =>
    if (← get? i).isSome then
      arrowHitEntity i h
      discarded := true
  | none =>
    if ((← get? i).isSome) && !hit.miss then
      -- `hitTargetOrDeflectSelf`
      if !(← Level.getBlock hit.blockPos).isAir then arrowOnHit i hit
  let some (e, _, d) ← get? i | return
  if !d.wasTouchingWater then setMotion i (e.base.motion.mul airDrag airDrag airDrag)
  if !d.inGround && !d.noGravity then
    Level.modifyEntity i fun e =>
      { e with base := { e.base with motion := e.base.motion.add ⟨0.0, -0.05, 0.0⟩ } }
  -- `AbstractArrow.isPushedByFluid`: not in the ground
  baseTick arrowDims i 0x3f000000 (pushed := !d.inGround)
  if discarded then Level.removeEntity i

/-- `AbstractArrow.tick` for the entity with index `i`. -/
def arrowTick (i : Nat) : M Unit := do
  let some (e, _, d) ← get? i | return
  let l ← get
  let pos := e.base.pos
  let blockPos := pos.blockPos
  let blockState := l.blockAt blockPos
  -- an arrow inside the collision shape of a block is stuck in it
  -- the shape of a block that a piston moves comes from its block entity
  -- (`MovingPistonBlock.getCollisionShape`)
  let (shape, unmodelledShape) :=
    if blockState.is .moving_piston then l.movingPistonShape blockPos
    else (blockState.collisionShape, blockState.collisionUnmodelled)
  if !blockState.isAir && unmodelledShape then Level.setOverflow
  let stuck := !blockState.isAir && !unmodelledShape &&
    shape.boxes.any fun box => (box.atBlock blockPos).contains pos
  if stuck then
    setMotion i .zero
    -- `onSyncedDataUpdated`: an arrow that has been ticked before starts to shake
    let shakes := !d.inGround && !d.firstTick && d.shake ≤ 0
    modifyData i fun d => { d with inGround := true, shake := if shakes then 7 else d.shake }
  modifyData i fun d =>
    { d with shake := if d.shake > 0 then d.shake - 1 else d.shake, tickCount := d.tickCount + 1 }
  -- `isInWaterOrRain`: water puts out the fire (`clearFire`); it never rains on the arrow
  if d.wasTouchingWater then modifyData i fun d => { d with fire := min 0 d.fire }
  if d.inGround || stuck then
    if meetsLavaCauldron l (arrowDims.box pos) then Level.setOverflow
    let falls ←
      if d.lastState == some blockState then pure false
      else
        let (falls, unmodelled) := shouldFall l pos
        if unmodelled then Level.setOverflow
        pure falls
    if falls then startFalling i
    else
      -- `tickDespawn`
      if d.life + 1 ≥ 1200 then
        Level.removeEntity i
        return
      modifyData i fun d => { d with life := d.life + 1 }
    -- `applyEffectsFromBlocks`: the arrow made no movement
    Touch.applyEffectsFromBlocks arrowDims i (← effectPos i) [⟨pos, pos, none⟩] (fluidEffects i)
  else arrowFly i

/-! ### Snowballs, eggs and bottles o' enchanting -/

/-- `new ExperienceOrb(level, pos, roughly, value)` and `addFreshEntity`, for `roughly` the
normal of the face `face`: an orb worth `value` half its size in front of `pos`, with a random
velocity that does not point against the normal, drawn like its rotation from its own
generator.

An orb that appears inside the collision shape of a block looks for the nearest place where it
fits, among the centres within a quarter of a block of its own (`unstuckIfPossible`,
`CollisionGetter.findFreePosition`): the cube of those centres, which is the box of the orb,
less every colliding box grown by a quarter of a block. When a full block grown so holds the
whole cube, nothing is left and the orb stays; otherwise `Level.overflow` is set. -/
def addExperienceOrb (pos : Vec3) (face : Direction) (value : Nat) : M Unit := do
  let r ← Level.newEntityRandom
  let (yaw, r) := r.nextFloat24
  let (dx, r) := r.nextDouble53
  let (dy, r) := r.nextDouble53
  let (dz, r) := r.nextDouble53
  let toDouble (n : Nat) : Float := Float.ofNat n * Float.ofBits 0x3ca0000000000000
  let scale := Float.ofBits 0x3fc999999999999a
  let shift := Float.ofBits 0x3fb999999999999a
  let motion : Vec3 :=
    ⟨(toDouble dx * scale - shift) * 2.0, toDouble dy * scale * 2.0,
      (toDouble dz * scale - shift) * 2.0⟩
  let n : Pos := (⟨0, 0, 0⟩ : Pos).step face
  let roughly : Vec3 := ⟨Float.ofInt n.x, Float.ofInt n.y, Float.ofInt n.z⟩
  -- `roughly.dot(randomMovement) < 0.0`
  let motion :=
    if roughly.x * motion.x + roughly.y * motion.y + roughly.z * motion.z < 0.0 then
      motion.mul (-1.0) (-1.0) (-1.0)
    else motion
  -- `pos.add(roughly.normalize().scale(size * 0.5))`: the size of an orb is 0.5
  let pos := pos.add ⟨roughly.x * 0.25, roughly.y * 0.25, roughly.z * 0.25⟩
  let l ← get
  let box := ExperienceOrb.kind.dims.box pos
  let (shapes, unmodelled) := l.blockCollisions box
  let holds (s : PlacedShape) : Bool :=
    s.shape.isBlock && [Axis.x, Axis.y, Axis.z].all fun ax =>
      s.pos.coord ax - 0.25 ≤ box.min ax && box.max ax ≤ s.pos.coord ax + 1.25
  if unmodelled || (!shapes.isEmpty && !shapes.any holds) then Level.setOverflow
  let data : Entities.ExperienceOrb :=
    { value := value
      yRot := ((Float32.ofNat yaw / 16777216) * 360).toBits.toNat
      phys := { random := some r, sectionEntry := (l.gameTime, 0) } }
  discard <| Level.addEntity ⟨pos, motion, false⟩ (.experienceOrb data)

/-- The loop of `ExperienceOrb.awardWithDirection(level, pos, roughly, amount)` for the normal
of the face `face`. `fuel` bounds the number of orbs; the amount is enough. -/
def awardExperience (pos : Vec3) (face : Direction) : Nat → Nat → M Unit
  | 0, _ => pure ()
  | fuel + 1, amount => do
    if amount = 0 then return
    let value := Level.experienceValue amount
    if !(← Level.tryMergeToExistingOrbAt pos value) then addExperienceOrb pos face value
    awardExperience pos face fuel (amount - value)

/-- `ThrowableProjectile.tick` for the entity with index `i`, with `Snowball.onHit`,
`ThrownEgg.onHit` and `ThrownExperienceBottle.onHit`. The projectile hits the entity nearest to
its start that its way meets before the first block (`nearestHit`, `throwableHitEntity`), or
else that block. -/
def throwableTick (i : Nat) : M Unit := do
  let some (e, _, d) ← get? i | return
  if d.firstTick then handleFirstTickBubbleColumn i (throwableDims.box e.base.pos)
  let some (e, type, d) ← get? i | return
  let l ← get
  let start := e.base.pos
  -- `applyGravity`, `applyInertia`: `0.8F` in water
  let gravity : Float := if type == "minecraft:experience_bottle" then 0.07 else 0.03
  let movement := if d.noGravity then e.base.motion else e.base.motion.add ⟨0.0, -gravity, 0.0⟩
  let inertia := if d.wasTouchingWater then Phys.f 0x3f4ccccd else airDrag
  let movement := movement.mul inertia inertia inertia
  setMotion i movement
  modifyData i fun d => { d with tickCount := d.tickCount + 1 }
  -- `ProjectileUtil.getHitResultOnMoveVector`
  if meetsLavaCauldron l ((throwableDims.box start).expandTowards movement) then
    Level.setOverflow
  let (hit, unmodelled) := l.clip start (start.add movement)
  if unmodelled then Level.setOverflow
  let area := ((throwableDims.box start).expandTowards movement).inflate 1.0 1.0 1.0
  let (hits, unknown) :=
    entityHits l i area start hit.location (computeMargin (d.tickCount + 1)) false
  let (entityHit, tie) := nearestHit start hits
  if unknown || tie then Level.setOverflow
  let stop := match entityHit with
    | some h => h.location
    | none => if hit.miss then start.add movement else hit.location
  setPos i stop
  Touch.applyEffectsFromBlocks throwableDims i (← effectPos i) [⟨start, stop, none⟩]
    (fluidEffects i)
  baseTick throwableDims i 0x3e800000
  if let some h := entityHit then
    if (← get? i).isSome then throwableHitEntity i type h
    return
  if hit.miss then return
  let some (e, _, d) ← get? i | return
  -- `hitTargetOrDeflectSelf`
  if (← Level.getBlock hit.blockPos).isAir then return
  onHitBlock i hit
  landed i hit
  if type == "minecraft:egg" then
    -- one egg in eight hatches
    if ((random e d).nextInt 8).1 == 0 then Level.setOverflow
  if type == "minecraft:experience_bottle" then
    -- `3 + this.random.nextInt(5) + this.random.nextInt(5)`
    let (a, r) := (random e d).nextInt 5
    let (b, _) := r.nextInt 5
    awardExperience hit.location hit.direction (3 + a + b) (3 + a + b)
  Level.removeEntity i

/-! ### Fireballs and wind charges -/

/-- `ServerLevel.explode` for a projectile: `Redstone.Entity.Tnt.explode` with the projectile
as the source of the explosion. -/
def explode (i : Nat) (center : Vec3) (radius : Float32) (fire : Bool)
    (interaction : Tnt.ExplosionInteraction) (calculator : Tnt.DamageCalculator) : M Unit := do
  Tnt.explode center radius fire interaction calculator (some i) (i + 1)

/-- `WindCharge.explode(position)` and `BreezeWindCharge.explode(position)`: an explosion that
triggers blocks, of the power 1.2 with the knockback 1.22 for the wind charge that is thrown,
and of the power 3 with the knockback 1 for the wind charge of a breeze. -/
def windExplode (i : Nat) (type : String) (position : Vec3) : M Unit :=
  if type == "minecraft:breeze_wind_charge" then
    explode i position 3.0 false .trigger (Tnt.windChargeCalculator 1.0)
  else
    explode i position (Float32.ofBits 0x3f99999a) false .trigger
      (Tnt.windChargeCalculator (Float32.ofBits 0x3f9c28f6))

/-- `Projectile.onHit(hitResult)` for a block, as the fireballs and the wind charges override
it and `onHitBlock`.

* A wind charge (`AbstractWindCharge.onHitBlock`, `onHit`) tells the block, bursts a quarter of
  a block in front of the face it hit, and is gone.
* A small fireball (`SmallFireball.onHitBlock`, `onHit`) tells the block, lights a fire in the
  block in front of the face if that is air (`BaseFireBlock.getState`), and is gone.
* A large fireball (`LargeFireball.onHit`) tells the block and then explodes where it is, with
  fire, as a mob does. -/
def hurtingOnHit (i : Nat) (type : String) (hit : BlockHitResult) : M Unit := do
  onHitBlock i hit
  if Tnt.windChargeTypes.contains type then
    let normal := (⟨0, 0, 0⟩ : Pos).step hit.direction
    let explosionPos : Vec3 :=
      ⟨hit.location.x + Float.ofInt normal.x * 0.25, hit.location.y + Float.ofInt normal.y * 0.25,
        hit.location.z + Float.ofInt normal.z * 0.25⟩
    windExplode i type explosionPos
    Level.removeEntity i
    landed i hit
  else if type == "minecraft:small_fireball" then
    let pos := hit.blockPos.step hit.direction
    if (← Level.getBlock pos).isAir then
      discard <| Level.setBlock pos (Component.Fire.getState (← get) pos) 3
    landed i hit
    Level.removeEntity i
  else
    landed i hit
    let some (e, _, d) ← get? i | return
    explode i e.base.pos (Float32.ofInt d.explosionPower) true .mob
      { directSourceInWater := d.wasTouchingWater }
    Level.removeEntity i

/-- `onHitEntity` of a fireball or a wind charge with the rest of `Projectile.onHit` and of the
subclass's `onHit`, for the projectile with index `i` of the type named `type` and a minecart
that it hits; any other entity sets `Level.overflow`.

* A small fireball (`SmallFireball.onHitEntity`) sets the minecart on fire for five seconds and
  hurts it by 5, which breaks it (or primes a TNT minecart, the fireball being on fire).
* A large fireball (`LargeFireball.onHitEntity`, `onHit`) hurts it by 6 and then explodes where
  it is, with fire, as a mob does.
* A wind charge (`AbstractWindCharge.onHitEntity`) hurts it by 1 and bursts where it is.

The landing is announced after `onHitEntity`, and the projectile is gone. -/
def hurtingHitEntity (i : Nat) (type : String) (hit : EntityHit) : M Unit := do
  let some (e, _, d) ← get? i | return
  let .minecart _ _ := hit.entity.data
    | Level.setOverflow
  let j := hit.entity.index
  let burning := d.fire > 0
  if Tnt.windChargeTypes.contains type then
    hurtMinecart i j 1.0 burning
    windExplode i type e.base.pos
    landedOnEntity i hit
    Level.removeEntity i
  else if type == "minecraft:small_fireball" then
    igniteMinecart j 100
    hurtMinecart i j 5.0 burning
    landedOnEntity i hit
    Level.removeEntity i
  else
    hurtMinecart i j 6.0 burning
    landedOnEntity i hit
    let some (e, _, d) ← get? i | return
    explode i e.base.pos (Float32.ofInt d.explosionPower) true .mob {}
    Level.removeEntity i

/-- `AbstractHurtingProjectile.tick` for the entity with index `i`, a fireball or a wind charge
(`AbstractWindCharge.tick`, which lets a wind charge burst 30 blocks above the world).

The projectile first changes its speed (`applyInertia`): it gains `accelerationPower` along its
way and keeps a part of the sum, 95 hundredths in air and 8 tenths in water; a wind charge keeps
all of it. Then it moves along its velocity up to the first block in its way, tells the blocks
it touches, runs `Projectile.tick`, burns for another second unless it is a wind charge
(`shouldBurn`), and at last hits the block, or the entity nearest to its start that its way
meets before the block (`nearestHit`, `hurtingHitEntity`). -/
def hurtingTick (i : Nat) : M Unit := do
  let some (e, type, d) ← get? i | return
  let l ← get
  let wind := Tnt.windChargeTypes.contains type
  let large := type == "minecraft:fireball"
  let dims := if large then fireballDims else smallDims
  let width : UInt32 := if large then 0x3f800000 else 0x3ea00000
  let start := e.base.pos
  modifyData i fun d => { d with tickCount := d.tickCount + 1 }
  -- `AbstractWindCharge.tick`: `getBlockY() > level.getMaxY() + 30`
  if wind && start.blockPos.y > 319 + 30 then
    windExplode i type start
    Level.removeEntity i
    return
  -- `applyInertia`
  let inertia : Float :=
    if wind then 1.0
    else if d.wasTouchingWater then Phys.f 0x3f4ccccd
    else Phys.f 0x3f733333
  let movement := e.base.motion
  let movement :=
    Entity.Fluid.scale
      (movement.add (Entity.Fluid.scale (Entity.Fluid.normalize movement) d.accelerationPower))
      inertia
  setMotion i movement
  -- `ProjectileUtil.getHitResultOnMoveVector`
  let box := dims.box (boxOrigin type start)
  if meetsLavaCauldron l (box.expandTowards movement) then Level.setOverflow
  let (hit, unmodelled) := l.clip start (start.add movement)
  if unmodelled then Level.setOverflow
  let area := (box.expandTowards movement).inflate 1.0 1.0 1.0
  let (hits, unknown) :=
    entityHits l i area start hit.location (computeMargin (d.tickCount + 1)) false
      (fun o => wind &&
        (Tnt.windChargeTypes.contains o.data.typeName ||
          o.data.typeName == "minecraft:end_crystal"))
  let (entityHit, tie) := nearestHit start hits
  if unknown || tie then Level.setOverflow
  let stop := match entityHit with
    | some h => h.location
    | none => if hit.miss then start.add movement else hit.location
  setPos i stop
  Touch.applyEffectsFromBlocks dims i (← effectPos i)
    [⟨boxOrigin type start, boxOrigin type stop, none⟩] (fluidEffects i)
  baseTick dims i width
  -- `shouldBurn`: `igniteForSeconds(1.0F)`
  if !wind then modifyData i fun d => { d with fire := max d.fire 20 }
  if let some h := entityHit then
    if (← get? i).isSome then hurtingHitEntity i type h
    return
  if hit.miss then return
  if ((← get? i).isNone) then return
  -- `hitTargetOrDeflectSelf`
  if (← Level.getBlock hit.blockPos).isAir then return
  hurtingOnHit i type hit

/-! ### Pistons -/

/-- What `Entity.move` needs to know about an arrow (`Redstone.Entity.Physics`): its size. An
arrow never moves by `Entity.move` in its own tick, so its gravity and its drag do not enter;
its fall does it no harm (`Entity.causeFallDamage`), and it makes no sound and no game event
when it moves (`AbstractArrow.getMovementEmission` is `NONE`). -/
def arrowKind : Entity.Kind := { dims := arrowDims, gravity := 0.05, airDrag := airDrag }

/-- `PistonMovingBlockEntity.moveEntityByPiston` for the arrow with index `i`:
`Entity.move(MoverType.PISTON, delta)` while the blocks that move in `pistonDirection` are not in
its way (`Level.moveEntity`), the effects of the blocks between the old position and the new
one (`Entity.applyEffectsFromBlocks(previousPos, position())`, with what fluids and fire do to a
projectile, `fluidEffects`), and the movement is taken off the record of the movements of this
tick (`removeLatestMovementRecording`). An arrow in the ground is moved like one in flight: the
game has nothing that holds it to its block. But after the move it looks whether it should fall
(`AbstractArrow.move`), while the blocks that the piston moves are not in its way, and then
falls (`startFalling`). `Entity.move` reads whether the arrow is in water (`isInWater()`, for
its fall), which the arrow keeps with its own data. -/
def moveByPiston (i : Nat) (delta : Vec3) (pistonDirection : Direction) : M Unit := do
  let some (e, _, _) ← get? i | return
  modifyData i fun d => { d with phys := { d.phys with wasTouchingWater := d.wasTouchingWater } }
  let previousPos := e.base.pos
  Level.moveEntity arrowKind i delta (some pistonDirection)
  if let some (e, _, d) ← get? i then
    if d.inGround then
      let (falls, unmodelled) := shouldFall (← get) e.base.pos (some pistonDirection)
      if unmodelled then Level.setOverflow
      if falls then startFalling i
  if let some (e, _, _) ← get? i then
    Touch.applyEffectsFromBlocks arrowDims i (← effectPos i) [⟨previousPos, e.base.pos, none⟩]
      (fluidEffects i)
  Level.modifyEntity i fun e =>
    e.modifyPhys fun p => { p with movementThisTick := p.movementThisTick.dropLast }

/-- The tick of a projectile. -/
def tick (i : Nat) : M Unit := do
  let some (_, type, d) ← get? i | return
  -- powder snow would carry the projectile (`Level.clip`, `Entity.Touch.insideShape`)
  if d.phys.fallDistance > 2.5 then Level.setOverflow
  if arrowTypes.contains type then arrowTick i
  else if throwableTypes.contains type then throwableTick i
  else if hurtingTypes.contains type then hurtingTick i
  else Level.setOverflow

/-- The behaviour of the entity. -/
def behaviour : EntityBehaviour := ⟨tick⟩

end Redstone.Entity.Projectile
