module

public import Redstone.Entity.Clip
public import Redstone.Entity.Still
public import Redstone.Entity.ExperienceOrb
public import Redstone.Component.Fire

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

The numbers a projectile draws come from its own generator (`Entity.random`), which the test
harness seeds from the id of the entity (`Entity.randomAfterUuid`): an arrow draws one for the
pitch of the sound of every hit and three when it starts to fall, an egg draws one to decide
whether it hatches.

## What is left out

* Hits on entities. Whenever the way of a projectile meets the box of an entity it could hit
  (`Entity.canBeHitByProjectile`: minecarts, falling blocks, primed TNT, item frames, mobs,
  fireballs), the model sets `Level.overflow`. A wind charge does not hit another wind charge.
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
* Bubble columns: a projectile that touches one sets `Level.overflow`. So does a burning
  projectile while it rains.
* The game rule `mob_griefing` has its default value, and no projectile has an owner: a
  projectile may always interact with blocks (`mayInteract`), and a wind charge is never
  deflected.
* An egg that hatches (one in eight): the chicken is a mob, and the model sets
  `Level.overflow`.
* The owner of a projectile (`leftOwner`, statistics, advancements, the sender of vibrations),
  the rotation, critical arrows, the pierce level and enchanted weapons, the world border
  (`clipIncludingBorder`), portals, and `noPhysics` (a trident coming back).
* A block of amethyst, a cluster or a bud chimes when it is hit, at a pitch drawn from the
  generator of the level (`AmethystBlock.onProjectileHit`), and a burning projectile lights a
  candle or a campfire (`AbstractCandleBlock.onProjectileHit`,
  `CampfireBlock.onProjectileHit`): these are done here (`onHitBlock`), since only the
  projectile knows whether it burns.
* Blocks that light or put out an entity that passes through them do not do so to a projectile:
  when its way meets fire, soul fire or a cauldron of lava, or, while it burns, powder snow or a
  cauldron of water or powder snow, the model sets `Level.overflow` (`meetsFire`).
* Sculk sensors: a game event of the model has the centre of a block as its origin, where the
  game has the position of the projectile, and the vibration of the game records the UUID of
  the projectile, which the model does not have. So when a sculk sensor is near enough to hear
  the shot, the splash, the landing or the burst, the model sets `Level.overflow`
  (`sensorNear`).

## Scenarios that wait in `tests/pending/scenarios/projectile`

* `egg-hatches-*`: the egg hatches, and the chicken is a mob.
* `sculk-*`: a sculk sensor hears the shot or the landing, see above.

The scenarios of the fireballs and the wind charges in `tests/scenarios/projectile` are written
by `tests/palettes/wind_charge_gen.py`.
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
def get? (i : ℕ) : M (Option (Entity × String × Entities.Projectile)) := do
  match (← get).entity? i with
  | some e =>
    match e.data with
    | .projectile type d => return some (e, type, d)
    | _ => return none
  | none => return none

/-- Changes the data of the projectile with index `i`. -/
def modifyData (i : ℕ) (g : Entities.Projectile → Entities.Projectile) : M Unit :=
  Level.modifyEntity i fun e =>
    match e.data with
    | .projectile type d => { e with data := .projectile type (g d) }
    | _ => e

/-- `Entity.setPos(pos)` for the entity with index `i`. -/
def setPos (i : ℕ) (pos : Vec3) : M Unit :=
  Level.modifyEntity i fun e => { e with base := { e.base with pos := pos } }

/-- `Entity.setDeltaMovement(motion)` for the entity with index `i`. -/
def setMotion (i : ℕ) (motion : Vec3) : M Unit :=
  Level.modifyEntity i fun e => { e with base := { e.base with motion := motion } }

/-- The projectile's own generator (`Entity.random`). -/
def random (e : Entity) (d : Entities.Projectile) : JavaRandom :=
  d.random.getD (Entity.randomAfterUuid e.id)

/-- `RandomSource.nextFloat()` of the generator of the projectile with index `i`, as the
numerator of a fraction with denominator `2 ^ 24`. -/
def nextFloat (i : ℕ) : M ℕ := do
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
def computeMargin (tickCount : ℕ) : Float :=
  let m : Float32 := (Float32.ofNat tickCount - 2) / 20
  let m := if m ≤ Float32.ofBits 0x3e99999a then m else Float32.ofBits 0x3e99999a
  (if m ≥ 0 then m else 0).toFloat

/-- The entity search of `ProjectileUtil.getEntityHitResult` (for a thrown projectile) and of
`ProjectileUtil.getManyEntityHitResult` (for an arrow, if `arrow`) for the projectile with
index `i`, whose way goes from `start` to `stop`: an entity that can be hit lies in `area`, and
the way enters its box, or its box widened by `margin`. An entity of unknown size counts as
met. For an arrow the game then looks whether the entity can be reached from the point on the
widened box; here it always can. `skip` holds for the entities that the projectile cannot hit
(`canHitEntity`). Hits on entities are not modelled; the caller sets `Level.overflow`. -/
def meetsEntity (l : Level) (i : ℕ) (area : AABB) (start stop : Vec3) (margin : Float)
    (arrow : Bool) (skip : Entity → Bool := fun _ => false) : Bool :=
  l.entities.any fun o =>
    o.index != i && isPickable o && !skip o &&
      match Still.boundingBox? o with
      | none => true
      | some box =>
        box.intersects area &&
          ((arrow && (box.clip start stop).isSome) ||
            ((!arrow || margin > 0.0) &&
              ((box.inflate margin margin margin).clip start stop).isSome))

/-- A block that would light an entity touches `box` (fire, soul fire, a cauldron of lava:
`InsideBlockEffectType.FIRE_IGNITE`, `LAVA_IGNITE`), or, if the entity burns, one that would put
it out (powder snow, a cauldron of water or of powder snow). The model does neither to a
projectile; the caller sets `Level.overflow`. The game asks for more than the box (the shape
of the block has to be met), so this holds more often than the game acts. -/
def meetsFire (l : Level) (box : AABB) (burning : Bool) : Bool :=
  (PlacedShape.range (Phys.floor box.minX) (Phys.floor box.maxX + 1)).any fun x =>
    (PlacedShape.range (Phys.floor box.minY) (Phys.floor box.maxY + 1)).any fun y =>
      (PlacedShape.range (Phys.floor box.minZ) (Phys.floor box.maxZ + 1)).any fun z =>
        let b := l.blockAt ⟨x, y, z⟩
        b.is .fire || b.is .soul_fire || b.is .lava_cauldron ||
          (burning && (b.is .powder_snow || b.is .water_cauldron || b.is .powder_snow_cauldron))

/-- A sculk sensor is near enough to `p` to hear a game event there: within 16 blocks, the
radius of a calibrated sensor, and one more, because the game has the event at the exact
position of the projectile, which may lie in the block next to `p`. The sensors are found as
the listeners are (`Component.Sculk.onGameEventAt`), among the ticking block entities. -/
def sensorNear (l : Level) (p : Pos) : Bool :=
  (l.blockEntityTickers ++ l.pendingBlockEntityTickers).any fun q =>
    let b := l.blockAt q
    (b.is .sculk_sensor || b.is .calibrated_sculk_sensor) &&
      (q.x - p.x) * (q.x - p.x) + (q.y - p.y) * (q.y - p.y) + (q.z - p.z) * (q.z - p.z) ≤
        17 * 17

/-- `Level.gameEvent(event, pos, context)` for an event of a projectile. A sculk sensor that
could hear it would hear it from another point than in the game, so the model gives up. -/
def gameEvent (event : String) (p : Pos) (context : GameEventContext := {}) : M Unit := do
  if sensorNear (← get) p then Level.setOverflow
  Level.gameEvent event p context

/-- The block the entity with index `i` steps on (`getOnPosLegacy`), if it is on the ground. -/
def effectPos (i : ℕ) : M (Option Pos) := do
  let l ← get
  let some e := l.entity? i | return none
  return if e.base.onGround then some (Entity.getOnPosLegacy l e) else none

/-- A bubble column touches `box`. A bubble column pushes the entities inside it
(`BubbleColumnBlock.entityInside`), which the model does not do; the caller sets
`Level.overflow`. -/
def meetsBubbleColumn (l : Level) (box : AABB) : Bool :=
  (PlacedShape.range (Phys.floor box.minX) (Phys.floor box.maxX + 1)).any fun x =>
    (PlacedShape.range (Phys.floor box.minY) (Phys.floor box.maxY + 1)).any fun y =>
      (PlacedShape.range (Phys.floor box.minZ) (Phys.floor box.maxZ + 1)).any fun z =>
        (l.blockAt ⟨x, y, z⟩).is .bubble_column

/-- What the fluids on the way of the projectile with index `i` do to it
(`InsideBlockEffectApplier.applyAndClear`): water puts its fire out (`Entity.clearFire`), lava
sets it on fire for fifteen seconds (`Entity.lavaIgnite`; no projectile of the model is immune
to fire). Being hurt by lava does nothing to a projectile (`Projectile.hurtServer`).

Then the end of `Entity.applyEffectsFromBlocks`: a projectile that burned and no longer does
hisses, at a pitch of two numbers from its own generator (`playEntityOnFireExtinguishedSound`,
which a fireball overrides with nothing), and the fire ticks of a projectile that neither burns
nor was set on fire are set to zero (`-getFireImmuneTicks()`). -/
def fluidEffects (i : ℕ) (effects : List Entity.Touch.FluidEffect) : M Unit := do
  let some (_, _, before) ← get? i | return
  for effect in effects do
    match effect with
    | .extinguish => modifyData i fun d => { d with fire := min 0 d.fire }
    | .lavaIgnite => modifyData i fun d => { d with fire := max d.fire 300 }
    | .lavaHurt => pure ()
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
def updateFluidInteraction (dims : Dimensions) (width : UInt32) (pushed : Bool) (i : ℕ) :
    M Unit := do
  let some (e, type, d) ← get? i | return
  let box := dims.box (boxOrigin type e.base.pos)
  let l ← get
  if meetsBubbleColumn l box then Level.setOverflow
  let found := Entity.Fluid.update l box (ignoreCurrent := !pushed)
  let inWater := found.inWater
  if inWater && !d.wasTouchingWater && !d.firstTick then
    modifyData i fun d =>
      { d with random := some (Entity.Fluid.splashRandom (random e d) width) }
    gameEvent "minecraft:splash" e.base.pos.blockPos
  modifyData i fun d => { d with wasTouchingWater := inWater }
  if pushed then setMotion i (found.push e.base.motion)

/-- `Projectile.tick`, after the subclass has moved the projectile: the game event of the shot,
once, and then `Entity.baseTick`, in which the projectile looks at the fluids around it
(`updateFluidInteraction`), a burning projectile burns down and a projectile that fell out of
the world is removed. `width` is the width of the entity type as the bits of a `float`, and
`pushed` tells whether fluids push the projectile (`isPushedByFluid`). -/
def baseTick (dims : Dimensions) (i : ℕ) (width : UInt32) (pushed : Bool := true) : M Unit := do
  let some (e, _, d) ← get? i | return
  if !d.hasBeenShot then
    gameEvent "minecraft:projectile_shoot" e.base.pos.blockPos
    modifyData i fun d => { d with hasBeenShot := true }
  updateFluidInteraction dims width pushed i
  modifyData i fun d =>
    { d with fire := if d.fire > 0 then d.fire - 1 else d.fire, firstTick := false }
  -- `checkBelowWorld`
  if e.base.pos.y < -128 then Level.removeEntity i

/-- `Projectile.onHitBlock(hitResult)`: the block that was hit is told. -/
def onHitBlock (i : ℕ) (hit : BlockHitResult) : M Unit := do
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
def landed (i : ℕ) (hit : BlockHitResult) : M Unit := do
  gameEvent "minecraft:projectile_land" hit.blockPos
    { sourceEntity := some (.entity i), affectedState := some (← Level.getBlock hit.blockPos) }

/-! ### Arrows -/

/-- `AbstractArrow.shouldFall` for an arrow in the ground: no block collides with the small box
around its position (`new AABB(position, position).inflate(0.06)`). The flag tells that a block
whose collision shape is not modelled was near. -/
def shouldFall (l : Level) (pos : Vec3) : Bool × Bool :=
  let box := (AABB.of pos.x pos.y pos.z pos.x pos.y pos.z).inflate 0.06 0.06 0.06
  let (shapes, unmodelled) := l.blockCollisions box
  (shapes.isEmpty, unmodelled)

/-- `RandomSource.nextFloat() * 0.2F`, as a `double`. -/
def fallFactor (n : ℕ) : Float := (Float32.ofNat n / 16777216 * Float32.ofBits 0x3e4ccccd).toFloat

/-- `AbstractArrow.startFalling`: the arrow is no longer in the ground, keeps a random part of
its velocity, and is young again. -/
def startFalling (i : ℕ) : M Unit := do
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
def arrowOnHit (i : ℕ) (hit : BlockHitResult) : M Unit := do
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
was not in water, gravity, and `Projectile.tick`. -/
def arrowFly (i : ℕ) : M Unit := do
  let some (e, type, d) ← get? i | return
  let l ← get
  let start := e.base.pos
  let movement := e.base.motion
  if d.wasTouchingWater then
    let inertia := waterInertia type
    setMotion i (movement.mul inertia inertia inertia)
  if meetsFire l ((arrowDims.box start).expandTowards movement) (d.fire > 0) then
    Level.setOverflow
  let (hit, unmodelled) := l.clip start (start.add movement)
  if unmodelled then Level.setOverflow
  -- `stepMoveAndHit`
  let area := ((arrowDims.box start).expandTowards movement).inflate 1.0 1.0 1.0
  if meetsEntity l i area start hit.location (computeMargin d.tickCount) true then
    Level.setOverflow
  setPos i hit.location
  Touch.applyEffectsFromBlocks arrowDims i (← effectPos i) [⟨start, hit.location, none⟩]
    (fluidEffects i)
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

/-- `AbstractArrow.tick` for the entity with index `i`. -/
def arrowTick (i : ℕ) : M Unit := do
  let some (e, _, d) ← get? i | return
  let l ← get
  let pos := e.base.pos
  let blockPos := pos.blockPos
  let blockState := l.blockAt blockPos
  -- an arrow inside the collision shape of a block is stuck in it
  if !blockState.isAir && blockState.collisionUnmodelled then Level.setOverflow
  let stuck := !blockState.isAir && !blockState.collisionUnmodelled &&
    blockState.collisionShape.boxes.any fun box => (box.atBlock blockPos).contains pos
  if stuck then
    setMotion i .zero
    -- `onSyncedDataUpdated`: an arrow that has been ticked before starts to shake
    let shakes := !d.inGround && !d.firstTick && d.shake ≤ 0
    modifyData i fun d => { d with inGround := true, shake := if shakes then 7 else d.shake }
  modifyData i fun d =>
    { d with shake := if d.shake > 0 then d.shake - 1 else d.shake, tickCount := d.tickCount + 1 }
  -- `isInWaterOrRain`: water puts out the fire (`clearFire`), and rain would
  if d.fire > 0 && l.weather != .clear then Level.setOverflow
  if d.wasTouchingWater then modifyData i fun d => { d with fire := min 0 d.fire }
  if d.inGround || stuck then
    if meetsFire l (arrowDims.box pos) (d.fire > 0) then Level.setOverflow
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
def addExperienceOrb (pos : Vec3) (face : Direction) (value : ℕ) : M Unit := do
  let r ← Level.newEntityRandom
  let (yaw, r) := r.nextFloat24
  let (dx, r) := r.nextDouble53
  let (dy, r) := r.nextDouble53
  let (dz, r) := r.nextDouble53
  let toDouble (n : ℕ) : Float := Float.ofNat n * Float.ofBits 0x3ca0000000000000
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
def awardExperience (pos : Vec3) (face : Direction) : ℕ → ℕ → M Unit
  | 0, _ => pure ()
  | fuel + 1, amount => do
    if amount = 0 then return
    let value := Level.experienceValue amount
    if !(← Level.tryMergeToExistingOrbAt pos value) then addExperienceOrb pos face value
    awardExperience pos face fuel (amount - value)

/-- `ThrowableProjectile.tick` for the entity with index `i`, with `Snowball.onHit`,
`ThrownEgg.onHit` and `ThrownExperienceBottle.onHit`. -/
def throwableTick (i : ℕ) : M Unit := do
  let some (e, type, d) ← get? i | return
  let l ← get
  let start := e.base.pos
  -- `handleFirstTickBubbleColumn`
  if d.firstTick && meetsBubbleColumn l (throwableDims.box start) then Level.setOverflow
  if d.fire > 0 && l.weather != .clear then Level.setOverflow
  -- `applyGravity`, `applyInertia`: `0.8F` in water
  let gravity : Float := if type == "minecraft:experience_bottle" then 0.07 else 0.03
  let movement := if d.noGravity then e.base.motion else e.base.motion.add ⟨0.0, -gravity, 0.0⟩
  let inertia := if d.wasTouchingWater then Phys.f 0x3f4ccccd else airDrag
  let movement := movement.mul inertia inertia inertia
  setMotion i movement
  modifyData i fun d => { d with tickCount := d.tickCount + 1 }
  -- `ProjectileUtil.getHitResultOnMoveVector`
  if meetsFire l ((throwableDims.box start).expandTowards movement) (d.fire > 0) then
    Level.setOverflow
  let (hit, unmodelled) := l.clip start (start.add movement)
  if unmodelled then Level.setOverflow
  let area := ((throwableDims.box start).expandTowards movement).inflate 1.0 1.0 1.0
  if meetsEntity l i area start hit.location (computeMargin (d.tickCount + 1)) false then
    Level.setOverflow
  let stop := if hit.miss then start.add movement else hit.location
  setPos i stop
  Touch.applyEffectsFromBlocks throwableDims i (← effectPos i) [⟨start, stop, none⟩]
    (fluidEffects i)
  baseTick throwableDims i 0x3e800000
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

/-- `ServerLevel.explode` for a projectile: `Redstone.Entity.Tnt.explode`, after a look for a
sculk sensor that would hear the explosion from the exact place of its centre. -/
def explode (i : ℕ) (center : Vec3) (radius : Float32) (fire : Bool)
    (interaction : Tnt.ExplosionInteraction) (calculator : Tnt.DamageCalculator) : M Unit := do
  if sensorNear (← get) center.blockPos then Level.setOverflow
  Tnt.explode center radius fire interaction calculator (some i) (i + 1)

/-- `WindCharge.explode(position)` and `BreezeWindCharge.explode(position)`: an explosion that
triggers blocks, of the power 1.2 with the knockback 1.22 for the wind charge that is thrown,
and of the power 3 with the knockback 1 for the wind charge of a breeze. -/
def windExplode (i : ℕ) (type : String) (position : Vec3) : M Unit :=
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
def hurtingOnHit (i : ℕ) (type : String) (hit : BlockHitResult) : M Unit := do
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
    explode i e.base.pos (Float32.ofInt d.explosionPower) true .mob {}
    Level.removeEntity i

/-- `AbstractHurtingProjectile.tick` for the entity with index `i`, a fireball or a wind charge
(`AbstractWindCharge.tick`, which lets a wind charge burst 30 blocks above the world).

The projectile first changes its speed (`applyInertia`): it gains `accelerationPower` along its
way and keeps a part of the sum, 95 hundredths in air and 8 tenths in water; a wind charge keeps
all of it. Then it moves along its velocity up to the first block in its way, tells the blocks
it touches, runs `Projectile.tick`, burns for another second unless it is a wind charge
(`shouldBurn`), and at last hits the block. -/
def hurtingTick (i : ℕ) : M Unit := do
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
  if d.fire > 0 && l.weather != .clear then Level.setOverflow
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
  if meetsFire l (box.expandTowards movement) (d.fire > 0 || !wind) then Level.setOverflow
  let (hit, unmodelled) := l.clip start (start.add movement)
  if unmodelled then Level.setOverflow
  let area := (box.expandTowards movement).inflate 1.0 1.0 1.0
  if meetsEntity l i area start hit.location (computeMargin (d.tickCount + 1)) false
      (fun o => wind &&
        (Tnt.windChargeTypes.contains o.data.typeName ||
          o.data.typeName == "minecraft:end_crystal")) then
    Level.setOverflow
  let stop := if hit.miss then start.add movement else hit.location
  setPos i stop
  Touch.applyEffectsFromBlocks dims i (← effectPos i)
    [⟨boxOrigin type start, boxOrigin type stop, none⟩] (fluidEffects i)
  baseTick dims i width
  -- `shouldBurn`: `igniteForSeconds(1.0F)`
  if !wind then modifyData i fun d => { d with fire := max d.fire 20 }
  if hit.miss then return
  if ((← get? i).isNone) then return
  -- `hitTargetOrDeflectSelf`
  if (← Level.getBlock hit.blockPos).isAir then return
  hurtingOnHit i type hit

/-- The tick of a projectile. -/
def tick (i : ℕ) : M Unit := do
  let some (_, type, _) ← get? i | return
  if arrowTypes.contains type then arrowTick i
  else if throwableTypes.contains type then throwableTick i
  else if hurtingTypes.contains type then hurtingTick i
  else Level.setOverflow

/-- The behaviour of the entity. -/
def behaviour : EntityBehaviour := ⟨tick⟩

end Redstone.Entity.Projectile
