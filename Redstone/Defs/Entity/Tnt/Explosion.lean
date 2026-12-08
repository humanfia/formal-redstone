module

public import Redstone.Defs.Entity.Tnt.Physics
public import Redstone.Defs.Entity.Tnt.JavaMath
public import Redstone.Defs.Entity.Tnt.HashSet
public import Redstone.Defs.Block.Generated.Items
public import Redstone.Defs.Entity.Still
public import Redstone.Defs.Entity.ItemDrop
public import Redstone.Defs.Entity.Minecart.Slots
public import Redstone.Defs.Component.Sculk

/-!
# Explosions

Java classes: `ServerExplosion`, `ExplosionDamageCalculator`,
`EntityBasedExplosionDamageCalculator`, `ServerLevel.explode`, `BlockBehaviour.onExplosionHit`,
the constructor of `PrimedTnt`, and what an explosion does to the entities it reaches
(`ItemEntity.hurtServer`, `VehicleEntity.hurtServer`, `MinecartTNT.destroy`,
`ArmorStand.hurtServer`, `Entity.push`).

An explosion (`ServerExplosion.explode`) does four things, in this order:

1. `calculateExplodedPositions`: 1352 rays leave the centre, each with a random strength
   drawn from the level's random number generator. A ray loses strength with every step and
   with the explosion resistance of the blocks it crosses; every position it reaches with
   strength left is collected, air included. Who explodes may change the resistance of a block
   and keep a block out of it (`DamageCalculator`): a primed TNT minecart spares rails and what
   they lie on, a respawn anchor in water blows up nothing.
2. `hurtEntities`: the entities within twice the power are hurt and pushed away, in proportion
   to how much of them the centre can see (`getSeenPercent`).
3. `interactWithBlocks`, unless the explosion keeps the blocks: the collected positions are
   shuffled with the level's random number generator and every block is told that the explosion
   hit it (`onExplosionHit`). A block that is not air is replaced by air; a TNT block becomes a
   primed TNT with a short random fuse (`TntBlock.wasExploded`).
4. `createFire`, if the explosion makes fire: one position in three, if it is air above a solid
   block, is set on fire.

The positions are collected in a `java.util.HashSet` and shuffled afterwards, so the order in
which blocks are removed depends on the iteration order of that hash set, which `JHashSet`
reproduces (`Redstone.Entity.Tnt.HashSet`).

## Entities

What `hurtEntities` does to an entity depends on its kind:

* primed TNT and falling blocks are pushed;
* an item loses health and disappears when it has none left (a nether star is not hurt);
* a minecart takes damage, which wears off again (`Entities.Minecart.damage`); with more than
  40 it breaks and drops itself as an item, and a minecart with a chest or a hopper first drops
  what it holds. A TNT minecart never breaks: it is primed with a fuse of 0 to 38 ticks, drawn from
  its own generator;
* an experience orb loses health as an item does and disappears when it has none left
  (`ExperienceOrb.hurtServer`); it is pushed;
* an item frame that is not fixed is killed, whatever the damage, and drops itself and its item
  (`BlockAttachedEntity.hurtServer`, `ItemFrame.dropItem`; `Redstone.Entity.Hanging`). A fixed
  frame is neither hurt nor moved. A frame that is `Invulnerable` is not hurt, but the push of
  the explosion breaks it all the same (`BlockAttachedEntity.push`). A frame ignores the
  explosion of an entity that is in water (`BlockAttachedEntity.ignoreExplosion`);
* a lightning bolt is not hurt (`LightningBolt.hurtServer`) but pushed: it never moves, yet its
  velocity changes;
* an arrow, a spectral arrow or a trident is pushed unless it is stuck in a block
  (`AbstractArrow.push`); a snowball, an egg, a bottle o' enchanting or a fireball is pushed.
  Being hurt only marks a projectile for the clients (`Projectile.hurtServer`, `markHurt`);
* an armour stand breaks.

The entities are gone through in the order of the entity sections (`sectionKey`), which
matters when more than one of them drops something.

## Blocks: the hook

`BlockBehaviour.onExplosionHit` is overridden by the blocks an explosion can trigger (doors,
trapdoors, fence gates, buttons, levers, bells, candles). Every override has the form
"if `explosion.canTriggerBlocks()` then react; then the method of `BlockBehaviour`", and the
method of `BlockBehaviour` does nothing for an explosion that triggers blocks. The hook
`Behaviour.onExplosionHit` therefore stands for the reaction alone: `onExplosionHit` here calls
it for an explosion that triggers blocks (`ExplosionInteraction.trigger`) and does the work of
`BlockBehaviour` for every other.

## Wind charges

The burst of a wind charge (`Redstone.Entity.Projectile`) is an explosion of this kind
(`Level.ExplosionInteraction.TRIGGER`, with the calculator `windChargeCalculator`). Its rays are
stopped by nothing but barriers and bedrock, it destroys nothing and hurts nothing: the blocks it
reaches are told (`Behaviour.onExplosionHit`), and the entities are pushed. It leaves alone what
the game calls block-like entities (`ServerExplosion.shouldAffectBlocklikeEntities`: items, item
frames, paintings, leash knots and armour stands).

## Tests

`tests/scenarios/explosion-entities`: TNT among experience orbs (`tnt-orbs`), item frames that
are empty, hold an item, are fixed, glow, are `Invulnerable` or drop nothing of their item
(`tnt-frames`, `tnt-frames-far`), TNT in water next to frames (`tnt-frames-in-water`), arrows,
a spectral arrow and a trident stuck in blocks with a snowball and an egg in flight
(`tnt-arrows`), and a lightning bolt (`tnt-lightning`, `tnt-lightning-later`).

## What is left out

* Living entities: damage needs health, which the model does not keep. A mob, a boat, an end
  crystal, a painting, a leash knot or any other entity not listed above within reach sets
  `Level.overflow`; so do the projectiles that the model does not follow (ender pearls,
  potions, fireworks), and an item frame whose data the model could not read.
* An armour stand is taken to be visible and to carry nothing (the model keeps neither the flag
  `Invisible` nor the equipment): it breaks and drops nothing. A marker armour stand is not hurt
  (`ArmorStand.hurtServer` spares markers) but pushed, and keeps the velocity it gets, since it
  has no physics (`ArmorStand.hasPhysics`, `travel`); only `LivingEntity.aiStep` clears the
  components of that velocity below 0.003 in each tick. The model's entities at rest
  (`Redstone.Entity.Still`) do not run `aiStep`, and an invisible marker would ignore the
  explosion altogether (`ArmorStand.ignoreExplosion`), so a marker within reach sets
  `Level.overflow`.
* An item whose stack has data components sets `Level.overflow`: the components may make it
  resistant, or make it drop what it holds when it is destroyed.
* The flag `Invulnerable` of an entity other than an item frame, custom names of minecarts (the
  dropped item carries the name), and passengers.
* The owner of the explosion: the model has none, so the game events of a frame that the
  explosion kills name the frame (`BlockAttachedEntity.kill` with no one who caused it).
* The game rule `mob_griefing` has its default value: the burst of a wind charge of a breeze
  triggers blocks (`canTriggerBlocks`).
* The owner that an explosion gives to a fireball or a wind charge it reaches
  (`REDIRECTABLE_PROJECTILE`).
* The collision context of a falling block in powder snow (`Level.overflow` when the line of
  sight to one crosses powder snow).
* Drops: what an exploded block drops is `Level.getExplosionDrops`, also when the explosion
  lets drops decay (that of a block or of a mob, `ExplosionInteraction.block`, `mob`: only some
  of the drops survive, by the generator of each loot table). The silverfish of an infested
  block (`Level.spawnAfterBreak`) is a mob and sets `Level.overflow`.
* The overrides of `onExplosionHit` of the beehive and the creaking heart, which act on mobs.
* Two exploded positions with the same hash in a tree bucket of the hash set, which Java orders
  by identity hash code, set `Level.overflow`; this needs positions 31 blocks apart.
* The build limits are those of the overworld (y from -64 to 319). The game rules that decide
  what an explosion does to blocks have their default values.
-/

@[expose] public section

namespace Redstone.Entity.Tnt

/-! ### The level's random number generator -/

/-- `RandomSource.nextFloat()` on the level's generator. -/
def nextFloat (r : JavaRandom) : Float32 × JavaRandom :=
  let (n, r) := r.nextFloat24
  (Float32.ofNat n * Float32.ofBits 0x33800000, r)

/-- `RandomSource.nextDouble()` on the level's generator. -/
def nextDouble (r : JavaRandom) : Float × JavaRandom :=
  let (n, r) := r.nextDouble53
  (Float.ofNat n * wide 0x25000000, r)

/-- Draws from `Level.random` with `f`. -/
def drawRandom {α : Type} (f : JavaRandom → α × JavaRandom) : M α :=
  modifyGet fun l =>
    let (a, r) := f l.random
    (a, { l with random := r })

/-! ### Primed TNT -/

/-- The constructor `PrimedTnt(level, x, y, z, owner)` followed by `addFreshEntity`: a primed
TNT at the bottom centre of the block position `p`, moving up and slightly sideways in a random
direction, with the given fuse. Returns the index of the entity. -/
def addPrimedTnt (p : Pos) (fuse : JavaRandom → Int × JavaRandom) : M Nat := do
  let position : Vec3 := ⟨Float.ofInt p.x + 0.5, Float.ofInt p.y, Float.ofInt p.z + 0.5⟩
  let rot := (← drawRandom nextDouble) * wide 0x40c90fdb
  let motion : Vec3 := ⟨-(JavaMath.sin rot) * 0.02, wide 0x3e4ccccd, -(JavaMath.cos rot) * 0.02⟩
  let fuse ← drawRandom fuse
  Level.addEntity ⟨position, motion, false⟩ (.tnt { (default : Entities.Tnt) with fuse := fuse })

/-- `PrimedTnt.getRandomShortFuse(80, random)`: between 10 and 29 ticks. -/
def randomShortFuse (r : JavaRandom) : Int × JavaRandom :=
  let (n, r) := r.nextInt 20
  ((n : Int) + 10, r)

/-! ### The rays -/

/-- `ExplosionDamageCalculator.getBlockExplosionResistance`: nothing for air without fluid,
otherwise the larger of the resistances of the block and of its fluid (100 for water and
lava). -/
def blockExplosionResistance (b : Block) : Option Float32 :=
  if b.isAir && b.attrs.fluid.isEmpty then none
  else
    let block := explosionResistance b.id
    let fluid : Float32 := if b.attrs.fluid.isEmpty then 0.0 else 100.0
    some (if block ≥ fluid then block else fluid)

/-- `Level.isInWorldBounds` for the overworld. -/
def isInWorldBounds (p : Pos) : Bool :=
  -64 ≤ p.y && p.y < 320 && -30000000 ≤ p.x && p.x < 30000000 && -30000000 ≤ p.z &&
    p.z < 30000000

/-- `ExplosionDamageCalculator`, with the methods that who explodes can change
(`EntityBasedExplosionDamageCalculator` asks the exploding entity; a respawn anchor and a wind
charge bring a calculator of their own). The default is the calculator of the class itself. -/
structure DamageCalculator where
  /-- `getBlockExplosionResistance(explosion, level, pos, block, fluid)`. -/
  getBlockExplosionResistance : Level → Pos → Block → Option Float32 :=
    fun _ _ b => blockExplosionResistance b
  /-- `shouldBlockExplode(explosion, level, pos, state, power)`. -/
  shouldBlockExplode : Level → Pos → Block → Bool := fun _ _ _ => true
  /-- `shouldDamageEntity(explosion, entity)`, which no calculator makes depend on the
  entity. -/
  shouldDamageEntity : Bool := true
  /-- `getKnockbackMultiplier(entity)`, for an entity that is not a flying player. -/
  knockbackMultiplier : Float32 := 1.0
  /-- `ServerExplosion.shouldAffectBlocklikeEntities()`, which belongs to the explosion and not
  to its calculator in the game: with the game rule `mob_griefing` on, it holds unless a wind
  charge explodes. Items, item frames, paintings, leash knots and armour stands ignore an
  explosion for which it does not hold (`Entity.ignoreExplosion`). -/
  affectsBlocklikeEntities : Bool := true
  /-- `Explosion.getDirectSourceEntity().isInWater()`, which also belongs to the explosion: the
  entity that explodes was in water when it last looked (`Entity.wasTouchingWater`). An item
  frame, a painting or a leash knot ignores such an explosion
  (`BlockAttachedEntity.ignoreExplosion`). False for an explosion without an entity. -/
  directSourceInWater : Bool := false

/-- The calculator of an explosion whose source is a TNT minecart
(`MinecartTNT.getBlockExplosionResistance` and `shouldBlockExplode`): while the minecart is
primed, a rail and the block under a rail have no resistance and do not explode. -/
def minecartTntCalculator (primed : Bool) : DamageCalculator where
  getBlockExplosionResistance l p b :=
    (blockExplosionResistance b).map fun r =>
      if primed && (b.isRail || (l.blockAt (p.step .up)).isRail) then 0.0 else r
  shouldBlockExplode l p b := !(primed && (b.isRail || (l.blockAt (p.step .up)).isRail))

/-- The block tag `minecraft:blocks_wind_charge_explosions`. -/
def blocksWindChargeExplosions (b : Block) : Bool := b.is .barrier || b.is .bedrock

/-- The calculator of the burst of a wind charge (`SimpleExplosionDamageCalculator(true, false,
knockback, BLOCKS_WIND_CHARGE_EXPLOSIONS)`): a block of the tag stops a ray, no other block or
fluid weakens it, every block reached is told, and entities are pushed but not hurt. `knockback`
is 1.22 for the wind charge that is thrown (`WindCharge.EXPLOSION_DAMAGE_CALCULATOR`) and 1 for
the wind charge of a breeze (`AbstractWindCharge.EXPLOSION_DAMAGE_CALCULATOR`). -/
def windChargeCalculator (knockback : Float32) : DamageCalculator where
  getBlockExplosionResistance _ _ b :=
    if blocksWindChargeExplosions b then some 3600000.0 else none
  shouldDamageEntity := false
  knockbackMultiplier := knockback
  affectsBlocklikeEntities := false

/-- The inner loop of `calculateExplodedPositions`, bounded by `fuel` steps: follows one ray
from `pos` in steps of 0.3 along `dir` while it has power left, and collects what it reaches. -/
def rayLoop (l : Level) (rules : DamageCalculator) (dir : Vec3) :
    Nat → Float32 → Vec3 → JHashSet → JHashSet × Bool
  | 0, _, _, set => (set, true)
  | fuel + 1, power, pos, set =>
    if power > 0.0 then
      let p := blockPos pos
      if !isInWorldBounds p then (set, false)
      else
        let b := l.blockAt p
        let power :=
          match rules.getBlockExplosionResistance l p b with
          | some r => power - (r + Float32.ofBits 0x3e99999a) * Float32.ofBits 0x3e99999a
          | none => power
        let set := if power > 0.0 && rules.shouldBlockExplode l p b then set.insert p else set
        let step := wide 0x3e99999a
        rayLoop l rules dir fuel (power - Float32.ofBits 0x3e666667)
          ⟨pos.x + dir.x * step, pos.y + dir.y * step, pos.z + dir.z * step⟩ set
    else (set, false)

/-- The coordinate `i / 15.0F * 2.0F - 1.0F` of a ray's direction before normalization. -/
def rayCoord (i : Nat) : Float :=
  (Float32.ofNat i / 15.0 * 2.0 - 1.0).toFloat

/-- `ServerExplosion.calculateExplodedPositions`: the positions the explosion reaches, in the
iteration order of the hash set, the generator after the 1352 draws, and whether a bound of the
model was hit. -/
def calculateExplodedPositions (l : Level) (center : Vec3) (radius : Float32)
    (rules : DamageCalculator := {}) : List Pos × JavaRandom × Bool := Id.run do
  let mut set := JHashSet.empty
  let mut random := l.random
  let mut bad := false
  for xx in List.range 16 do
    for yy in List.range 16 do
      for zz in List.range 16 do
        if xx == 0 || xx == 15 || yy == 0 || yy == 15 || zz == 0 || zz == 15 then
          let xd := rayCoord xx
          let yd := rayCoord yy
          let zd := rayCoord zz
          let d := Float.sqrt (xd * xd + yd * yd + zd * zd)
          let (f, r) := nextFloat random
          random := r
          let power := radius * (Float32.ofBits 0x3f333333 + f * Float32.ofBits 0x3f19999a)
          let (s, b) := rayLoop l rules ⟨xd / d, yd / d, zd / d⟩ 4096 power center set
          set := s
          if b then bad := true
  return (set.toList, random, bad || set.unordered)

/-! ### Entities -/

/-- `ServerExplosion.getSeenPercent(center, entity)` for an entity with the bounding box `bb`:
the share of a grid of points of the box from which the centre can be seen. `clip a b` tells
whether a block lies between two points for this entity, and whether the model could not decide
it; the second component of the result tells the latter for any of the points. -/
def getSeenPercent (center : Vec3) (bb : AABB) (clip : Vec3 → Vec3 → Bool × Bool) :
    Float32 × Bool :=
  Id.run do
  let xs := 1.0 / ((bb.maxX - bb.minX) * 2.0 + 1.0)
  let ys := 1.0 / ((bb.maxY - bb.minY) * 2.0 + 1.0)
  let zs := 1.0 / ((bb.maxZ - bb.minZ) * 2.0 + 1.0)
  let xOffset := (1.0 - Float.floor (1.0 / xs) * xs) / 2.0
  let zOffset := (1.0 - Float.floor (1.0 / zs) * zs) / 2.0
  if xs < 0.0 || ys < 0.0 || zs < 0.0 then return (0.0, false)
  let mut hits := 0
  let mut count := 0
  let mut bad := false
  -- the three loops `for (double v = 0.0; v <= 1.0; v += step)`, at most 64 steps each
  let steps (step : Float) : List Float × Bool :=
    let vs := (List.range 65).map fun i => i.repeat (· + step) 0.0
    ((vs.take 64).takeWhile (· ≤ 1.0), vs.all (· ≤ 1.0))
  let (xxs, bx) := steps xs
  let (yys, by') := steps ys
  let (zzs, bz) := steps zs
  if bx || by' || bz then bad := true
  for xx in xxs do
    for yy in yys do
      for zz in zzs do
        let x := lerp xx bb.minX bb.maxX
        let y := lerp yy bb.minY bb.maxY
        let z := lerp zz bb.minZ bb.maxZ
        let (hit, unmodelled) := clip ⟨x + xOffset, y, z + zOffset⟩ center
        if unmodelled then bad := true
        if !hit then hits := hits + 1
        count := count + 1
  return (Float32.ofNat hits / Float32.ofNat count, bad)

/-- The entity types of the class `AbstractWindCharge`. -/
def windChargeTypes : List String := ["minecraft:wind_charge", "minecraft:breeze_wind_charge"]

/-- What `hurtEntities` needs to know of an entity before it looks at its kind. -/
structure Target where
  /-- `Entity.getBoundingBox()`. -/
  box : AABB
  /-- The point the explosion pushes the entity away from, above its position: nothing for a
  primed TNT (`position()`), the eye height for every other entity (`getEyePosition()`). -/
  originHeight : Float
  /-- `Entity.fallDistance`, on which the collision shape of powder snow depends. -/
  fall : Float
  /-- The entity is a falling block, for which powder snow is solid. -/
  fallingBlock : Bool

/-- `EntityDimensions.eyeHeight` of an entity type with the height `height`: 85 hundredths of
the height, unless the type says otherwise, as the arrows do. Only the types that an explosion
pushes matter. -/
def eyeHeight (type : String) (height : Float32) : Float :=
  if type == "minecraft:arrow" || type == "minecraft:spectral_arrow" ||
      type == "minecraft:trident" then
    (0.13 : Float32).toFloat
  else (height * (0.85 : Float32)).toFloat

/-- The `Target` of an entity; `none` for an entity of a type whose size the model does not
know. -/
def target? (e : Entity) : Option Target :=
  match e.data with
  | .tnt d => some ⟨entityBox e.base.pos, 0.0, d.fallDistance, false⟩
  | data =>
    (Still.info? e).map fun info =>
      let fall :=
        match data with
        | .item d => d.phys.fallDistance
        | .fallingBlock d => d.phys.fallDistance
        | .minecart _ d => d.fallDistance
        | .experienceOrb d => d.phys.fallDistance
        | _ => 0.0
      let fallingBlock := match data with | .fallingBlock _ => true | _ => false
      ⟨Still.makeBoundingBox info e.base.pos, eyeHeight data.typeName info.height, fall,
        fallingBlock⟩

/-- `Level.clip` with `ClipContext.Block.COLLIDER` for the entity `t`: `clipCollider` with the
context of the entity, which decides the shapes of powder snow and of scaffolding. -/
def Target.clip (l : Level) (t : Target) (a b : Vec3) : Bool × Bool :=
  clipCollider l ⟨t.fall, t.fallingBlock, t.box.minY⟩ a b

/-- `ExplosionDamageCalculator.getEntityDamageAmount(explosion, entity, exposure)`, for an
entity at `dist` times twice the radius from the centre. -/
def entityDamageAmount (doubleRadius : Float32) (dist : Float) (exposure : Float32) : Float32 :=
  let pow := (1.0 - dist) * exposure.toFloat
  ((pow * pow + pow) / 2.0 * 7.0 * doubleRadius.toFloat + 1.0).toFloat32

/-- The conversion `(int) x` of a `float`: towards zero. -/
def truncInt (x : Float32) : Int :=
  if x < 0.0 then -((-x).floor.toInt64.toInt) else x.floor.toInt64.toInt

/-- `ItemEntity.hurtServer` for the damage of an explosion: the item loses health, announces
the damage and is discarded when no health is left. A nether star is resistant to explosions
(`ItemStack.canBeHurtBy`, component `damage_resistant`). -/
def hurtItem (e : Entity) (d : Entities.Item) (damage : Float32) : M Unit := do
  if d.item == "minecraft:nether_star" then return
  if d.hasComponents then Level.setOverflow
  let health := truncInt (Float32.ofInt d.health - damage)
  Level.modifyEntity e.index fun e => { e with data := .item { d with health := health } }
  -- `this.gameEvent(GameEvent.ENTITY_DAMAGE, source.getEntity())`: where the item is; the
  -- damage of an explosion names the one who set it off, whom the model does not have
  Component.Sculk.onGameEventAt "minecraft:entity_damage" e.base.pos {}
  if health ≤ 0 then Level.removeEntity e.index

/-- `ExperienceOrb.hurtServer` for the damage of an explosion: the orb loses health
(`(int)(health - damage)`) and is discarded when no health is left. Unlike an item it announces
nothing. -/
def hurtOrb (e : Entity) (d : Entities.ExperienceOrb) (damage : Float32) : M Unit := do
  let health := truncInt (Float32.ofInt d.health - damage)
  Level.modifyEntity e.index fun e => { e with data := .experienceOrb { d with health := health } }
  if health ≤ 0 then Level.removeEntity e.index

/-- The `Target` of an item frame: its own box (`Entity.Hanging.boundingBox`), and an eye height
of 0 (`EntityType.ITEM_FRAME`, `eyeHeight(0.0F)`). -/
def frameTarget (d : Entities.ItemFrame) : Target := ⟨Hanging.boundingBox d, 0.0, 0.0, false⟩

/-- `ServerExplosion.hurtEntities` for an item frame that does not ignore the explosion, after
`exposure` and `knockback` have been worked out (`exposure` is only needed for a frame that is
`Invulnerable`, and computed only then).

`ItemFrame.hurtServer`: a fixed frame is not hurt by an explosion. Neither is one that is
`Invulnerable` (`isInvulnerableToBase`). Any other frame is killed, whatever the damage, and drops
itself and its item (`BlockAttachedEntity.hurtServer`, `kill` and `ItemFrame.dropItem`: the item
is not taken out first, since the damage of an explosion is not one that only knocks the item
out, `shouldDamageDropItem`).

`ItemFrame.push`, which `pushFromExplosion` calls: a fixed frame is not moved, and any other
frame that is still there is killed and drops itself and its item as soon as the push is not
zero (`BlockAttachedEntity.push`). That only matters for a frame that is `Invulnerable`. `actor`
is as in `Entity.Item.spawnAtLocation`. -/
def hurtItemFrame (e : Entity) (glow : Bool) (d : Entities.ItemFrame) (damage : Bool)
    (knockback : Vec3) (actor : Nat) : M Unit := do
  if d.fixed then return
  if damage && !d.invulnerable then
    Hanging.dropItem e glow d (killed := true) (actor := actor)
  else if visFinite knockback &&
      knockback.x * knockback.x + knockback.y * knockback.y + knockback.z * knockback.z > 0.0 then
    Hanging.dropItem e glow d (killed := true) (actor := actor)

/-- `Containers.dropItemStack(level, x, y, z, itemStack)` for a stack that an entity at the
block position `p` drops: `ItemDrop.dropItemStack`, with the items entering their entity
section in the tick of `actor` (`Entities.Physics.sectionEntry`). The position is drawn even
for an empty stack; `fuel` bounds the number of item entities. -/
def dropItemStack (p : Pos) (stack : ItemStack) (actor : Nat) : M Unit := do
  let x := Float.ofInt p.x + (← ItemDrop.nextDouble) * 0.75 + 0.125
  let y := Float.ofInt p.y + (← ItemDrop.nextDouble) * 0.75
  let z := Float.ofInt p.z + (← ItemDrop.nextDouble) * 0.75 + 0.125
  let rec loop : Nat → ItemStack → M Unit
    | 0, stack => if stack.isEmpty then pure () else Level.setOverflow
    | fuel + 1, stack => do
      if stack.isEmpty then return
      let n := min ((← ItemDrop.nextInt 21) + 10) stack.count
      let vx ← ItemDrop.triangle 0.0 0.11485000171139836
      let vy ← ItemDrop.triangle 0.2 0.11485000171139836
      let vz ← ItemDrop.triangle 0.0 0.11485000171139836
      discard <| Item.spawnStack ⟨x, y, z⟩ ⟨vx, vy, vz⟩ stack.id n stack.hasComponents actor
        (components := stack.components)
      loop fuel (stack.withCount (stack.count - n))
  loop stack.count stack

/-- `VehicleEntity.getDropItem()` of the kinds of minecart. -/
def minecartDropItem : MinecartKind → String
  | .minecart | .spawner | .commandBlock => "minecraft:minecart"
  | .chest => "minecraft:chest_minecart"
  | .furnace => "minecraft:furnace_minecart"
  | .tnt => "minecraft:tnt_minecart"
  | .hopper => "minecraft:hopper_minecart"

/-- `VehicleEntity.hurtServer` for the damage of an explosion. The damage is added up
(`setDamage`) and announced. A TNT minecart is destroyed by any explosion
(`shouldSourceDestroy`), which for it means that it is primed, with a fuse of two draws from its
own generator, unless it is primed already (`MinecartTNT.destroy`). Another minecart is
destroyed when its damage exceeds 40 (`VehicleEntity.destroy`): it is killed and drops its item
(the game rule `entity_drops` is on).

A minecart with a container drops what it holds when it is removed
(`AbstractMinecartContainer.remove`), which is before it drops itself, and once more afterwards
(`ContainerEntity.chestVehicleDestroyed`), when the container is empty. `Containers.dropContents`
draws a position for every slot, empty or not, so the second time only moves the level's
generator on. `actor` is as in `Entity.Item.spawnAtLocation`. -/
def hurtMinecart (e : Entity) (kind : MinecartKind) (d : Entities.Minecart) (damage : Float32)
    (actor : Nat) : M Unit := do
  let pos := e.base.pos
  let d := { d with damage := d.damage + damage * 10.0 }
  let setData (d : Entities.Minecart) : M Unit :=
    Level.modifyEntity e.index fun e => { e with data := .minecart kind d }
  -- `this.gameEvent(GameEvent.ENTITY_DAMAGE, source.getEntity())`, as for an item
  Component.Sculk.onGameEventAt "minecraft:entity_damage" pos {}
  if kind == .tnt then
    if d.fuse < 0 then
      let r := d.random.getD (Entity.randomAfterUuid e.id)
      let (a, r) := r.nextInt 20
      let (b, r) := r.nextInt 20
      setData { d with fuse := (a : Int) + (b : Int), random := some r }
    else setData d
  else if d.damage > 40.0 then
    let slots := if kind == .chest then 27 else if kind == .hopper then 5 else 0
    if slots != 0 && d.hasLootTable then Level.setOverflow
    for slot in List.range slots do
      dropItemStack (blockPos pos) (d.items.getItem slot) actor
    Level.removeEntity e.index
    Component.Sculk.entityGameEvent "minecraft:entity_die" e.index pos
    discard <| Item.spawnAtLocation pos (minecartDropItem kind) actor
    for _ in List.range slots do
      dropItemStack (blockPos pos) .empty actor
  else setData d

/-- The place of an entity in the order in which `EntitySectionStorage` goes through the
entities of a region: `Entity.Item.sectionKey`, which knows when an item or a falling block
entered its section, with what a minecart knows about itself. The other kinds of entity count
as having been in their section since the level was loaded. -/
def sectionKey (e : Entity) : List Int := MinecartContainer.sectionKey e

/-- Inserts an entity into a list ordered by `sectionKey`. -/
def insertBySection (e : Entity) (es : List Entity) : List Entity :=
  MinecartContainer.insertBySection e es

/-- `ServerExplosion.hurtEntities`: every entity within twice the power of the centre, except
the one that explodes (`source`), is hurt (`Entity.hurtServer`) and then pushed away from the
centre (`Entity.pushFromExplosion`), both in proportion to the share of it that the centre can
see. What being hurt means depends on the kind of entity; see the module docstring. An entity
of a kind for which it is not modelled sets `Level.overflow`. `actor` is as in
`Entity.Item.spawnAtLocation`. -/
def hurtEntities (center : Vec3) (radius : Float32) (rules : DamageCalculator := {})
    (source : Option Nat := none) (actor : Nat := 0) : M Unit := do
  if radius < Float32.ofBits 0x3727c5ac then return
  let doubleRadius := radius * 2.0
  let distOf (pos : Vec3) : Float :=
    let delta := vsub pos center
    Float.sqrt (delta.x * delta.x + delta.y * delta.y + delta.z * delta.z) / doubleRadius.toFloat
  let found := (← get).entities.filter fun e =>
    some e.index != source && !(distOf e.base.pos > 1.0)
  for found in found.foldl (fun acc e => insertBySection e acc) [] do
    let l ← get
    let some e := l.entity? found.index | continue
    -- `Entity.ignoreExplosion(explosion)`
    let blocklike :=
      match e.data with
      | .item _ | .itemFrame _ _ => true
      | .other type _ =>
        type == "minecraft:armor_stand" || type == "minecraft:painting" ||
          type == "minecraft:leash_knot" || type == "minecraft:item_frame" ||
          type == "minecraft:glow_item_frame"
      | _ => false
    if blocklike && !rules.affectsBlocklikeEntities then continue
    -- `BlockAttachedEntity.ignoreExplosion`: a hanging entity ignores the explosion of an
    -- entity in water
    let hanging :=
      match e.data with
      | .itemFrame _ _ => true
      | .other type _ =>
        type == "minecraft:painting" || type == "minecraft:leash_knot" ||
          type == "minecraft:item_frame" || type == "minecraft:glow_item_frame"
      | _ => false
    if hanging && rules.directSourceInWater then continue
    -- `AbstractWindCharge.push` does nothing, and `AbstractHurtingProjectile.hurtServer` neither
    if windChargeTypes.contains e.data.typeName then continue
    if let .itemFrame glow d := e.data then
      let pos := e.base.pos
      let dist := distOf pos
      let t := frameTarget d
      let direction := normalize (vsub ⟨pos.x, pos.y + t.originHeight, pos.z⟩ center)
      -- the exposure only decides the push, which only matters to a frame that the damage
      -- does not kill; `getSeenPercent` has no other effect
      let exposure : Float32 ←
        if d.fixed || (rules.shouldDamageEntity && !d.invulnerable) then pure 0.0
        else if !rules.shouldDamageEntity && rules.knockbackMultiplier == 0.0 then pure 0.0
        else do
          let (exposure, bad) := getSeenPercent center t.box (t.clip l)
          if bad then Level.setOverflow
          pure exposure
      let knockbackPower :=
        (1.0 - dist) * exposure.toFloat * rules.knockbackMultiplier.toFloat * (1.0 - 0.0)
      hurtItemFrame e glow d rules.shouldDamageEntity (vscale direction knockbackPower) actor
      continue
    let some t := target? e
      | Level.setOverflow
    let pos := e.base.pos
    let dist := distOf pos
    let direction := normalize (vsub ⟨pos.x, pos.y + t.originHeight, pos.z⟩ center)
    let (exposure, bad) :=
      if !rules.shouldDamageEntity && rules.knockbackMultiplier == 0.0 then (0.0, false)
      else getSeenPercent center t.box (t.clip l)
    if bad then Level.setOverflow
    let damage := entityDamageAmount doubleRadius dist exposure
    let knockbackPower :=
      (1.0 - dist) * exposure.toFloat * rules.knockbackMultiplier.toFloat * (1.0 - 0.0)
    let knockback := vscale direction knockbackPower
    -- `Entity.push(impulse)`, for an entity that is still there
    let push : M Unit :=
      if visFinite knockback then
        Level.modifyEntity e.index fun e =>
          { e with base := { e.base with motion := vadd e.base.motion knockback } }
      else pure ()
    match e.data with
    | .tnt _ | .fallingBlock _ => push
    | .item d =>
      if rules.shouldDamageEntity then hurtItem e d damage
      push
    | .minecart kind d =>
      if rules.shouldDamageEntity then hurtMinecart e kind d damage actor
      push
    | .experienceOrb d =>
      if rules.shouldDamageEntity then hurtOrb e d damage
      push
    | .lightning _ =>
      -- `LightningBolt.hurtServer` does nothing; the bolt is pushed, though it never moves
      push
    | .projectile type d =>
      -- `Projectile.hurtServer` only marks the projectile as hurt (`markHurt`, which tells the
      -- clients its velocity), and no projectile of the model overrides it but the fireballs,
      -- whose `AbstractHurtingProjectile.hurtServer` does nothing to them here
      if type == "minecraft:arrow" || type == "minecraft:spectral_arrow" ||
          type == "minecraft:trident" then
        -- `AbstractArrow.push`
        if !d.inGround then push
      else if type == "minecraft:fireball" || type == "minecraft:small_fireball" ||
          type == "minecraft:snowball" || type == "minecraft:egg" ||
          type == "minecraft:experience_bottle" then
        push
      else Level.setOverflow
    | .other "minecraft:armor_stand" d =>
      if d.marker || !rules.shouldDamageEntity then Level.setOverflow
      else
        -- `ArmorStand.hurtServer`: `brokenByAnything` and `kill`
        Level.removeEntity e.index
        Component.Sculk.entityGameEvent "minecraft:entity_die" e.index pos
    | _ => Level.setOverflow

/-! ### Blocks -/

/-- `Util.shuffle(list, random)`. -/
def shuffle (ps : Array Pos) (r : JavaRandom) : Array Pos × JavaRandom :=
  (List.range (ps.size - 1)).foldl
    (fun (ps, r) k =>
      let i := ps.size - k
      let (swapTo, r) := r.nextInt i
      (ps.swapIfInBounds (i - 1) swapTo, r))
    (ps, r)

/-- `ServerExplosion.addOrAppendStack`: adds a stack, dropped by the block at `p`, to the ones
collected so far (`ServerExplosion.StackCollector`: where the stack will be dropped, and the
stack). It is merged into the collected ones of the same item with the same data components,
which take up to 16 and keep their position (`StackCollector.tryMerge`,
`ItemEntity.areMergable`, `ItemEntity.merge`), and what is left becomes a new stack at `p`. An
empty stack is kept only if it is the first. -/
def addOrAppendStack (collected : Array (Pos × ItemStack)) (p : Pos) (stack : ItemStack) :
    Array (Pos × ItemStack) :=
  if stack.count == 0 then (if collected.isEmpty then collected.push (p, stack) else collected)
  else
    let size : Int := itemMaxStackSize stack.id
    let (collected, rest) := collected.foldl
      (fun ((acc, n) : Array (Pos × ItemStack) × Int) (q, s) =>
        if n > 0 && s.count > 0 && s.id == stack.id && s.components == stack.components &&
            n + s.count ≤ size then
          let delta := min (min size 16 - s.count) n
          (acc.push (q, { s with count := (s.count + delta).toNat }), n - delta)
        else (acc.push (q, s), n))
      (#[], (stack.count : Int))
    if rest > 0 then collected.push (p, { stack with count := rest.toNat }) else collected

/-- `Explosion.BlockInteraction`: what an explosion does to the blocks it reaches. -/
inductive BlockInteraction
  | keep
  | destroy
  | destroyWithDecay
  | triggerBlock
  deriving DecidableEq, Repr

/-- `Level.ExplosionInteraction`: the kind of thing that explodes. -/
inductive ExplosionInteraction
  | none
  | block
  | mob
  | tnt
  | trigger
  deriving DecidableEq, Repr

/-- The switch of `ServerLevel.explode`, with the default game rules: the drops of what a block
or a mob blows up decay (`block_explosion_drop_decay`, `mob_explosion_drop_decay`), those of
what TNT blows up do not (`tnt_explosion_drop_decay`), and mobs may destroy blocks
(`mob_griefing`). -/
def ExplosionInteraction.blockInteraction : ExplosionInteraction → BlockInteraction
  | .none => .keep
  | .block | .mob => .destroyWithDecay
  | .tnt => .destroy
  | .trigger => .triggerBlock

/-- `LootContextParams.EXPLOSION_RADIUS` of an explosion with the given radius, as the loot
tables use it (`ExplosionCondition`, `ApplyExplosionDecay`: `random.nextFloat() <= 1.0F /
radius`), in the form of `LootContext.decay`: the number of values `v` of a draw
`nextFloat() = v / 2 ^ 24` that pass. The product with `2 ^ 24` is exact. -/
def decayThreshold (radius : Float32) : Nat :=
  ((1.0 / radius) * 16777216).floor.toUInt64.toNat + 1

/-- `BlockState.onExplosionHit(level, pos, explosion, onHit)`.

An explosion that triggers blocks runs the block's own reaction, the hook
`Behaviour.onExplosionHit`, and nothing else (the candle of a cake is put out here, as a
burning projectile lights a candle in `Redstone.Entity.Projectile.onHitBlock`). For every
other explosion this is the method of `BlockBehaviour`: a block that is not air releases what it does besides its loot
(`Level.spawnAfterBreak`, without experience: the explosion is not a player's), its drops
(`Level.getExplosionDrops`) are added to `collected`, the block is replaced by air, and then
told so (`Block.wasExploded`). Only TNT reacts to that, and it drops nothing
(`dropFromExplosion`): it becomes a primed TNT with a short fuse (`TntBlock.wasExploded`).

`radius` is the radius of the explosion, which the loot tables are given when the drops decay,
and `thisEntity` says whether an entity exploded (`Explosion.getDirectSourceEntity`). -/
def onExplosionHit (interaction : BlockInteraction) (radius : Float32) (thisEntity : Bool)
    (collected : Array (Pos × ItemStack)) (p : Pos) : M (Array (Pos × ItemStack)) := do
  let state ← Level.getBlock p
  if interaction == .triggerBlock then
    match state with
    | .candleCake id s =>
      -- `AbstractCandleBlock.onExplosionHit` for the candle of a cake (`extinguish`)
      if s.lit then
        discard <| Level.setBlock p (.candleCake id { s with lit := false }) 11
        Level.gameEvent "minecraft:block_change" p
    | _ => (← Level.behaviour state).onExplosionHit p
    return collected
  if state.isAir then return collected
  let mut collected := collected
  if !state.is .tnt then
    let be ← Level.peekBlockEntity p
    let decay := if interaction == .destroyWithDecay then some (decayThreshold radius) else none
    Level.spawnAfterBreak state p false
    let drops ← Level.getExplosionDrops state p be decay thisEntity
    collected := drops.foldl (fun s stack => addOrAppendStack s p stack) collected
  discard <| Level.setBlock p .AIR 3
  if state.is .tnt then discard <| addPrimedTnt p randomShortFuse
  return collected

/-- `ServerExplosion.interactWithBlocks`: shuffles the positions, tells each block that the
explosion hit it, and drops what was collected, every stack where the first block that dropped
that item was (`Level.popResource`). What the blocks drop and what dropping a stack does are not
decided here: both are in `Redstone.Mechanics.Update`, next to `Level.getDrops`. Returns the
positions as shuffled. -/
def interactWithBlocks (ps : List Pos) (interaction : BlockInteraction) (radius : Float32)
    (thisEntity : Bool) : M (List Pos) := do
  let ps := (← drawRandom (shuffle ps.toArray)).toList
  let collected ← ps.foldlM (onExplosionHit interaction radius thisEntity) #[]
  collected.forM fun (p, stack) => Level.popResourceStack p stack
  return ps

/-- `BaseFireBlock.getState(level, pos)` above a block that is solid all through
(`isSolidRender`, which makes its top face sturdy): soul fire on soul sand and soul soil
(`SoulFireBlock.canSurviveOnBlock`), and otherwise the fire that burns on the floor
(`FireBlock.getStateForPlacement`). -/
def fireState (below : Block) : Block :=
  if below.id == .soul_sand || below.id == .soul_soil then .default .soul_fire
  else .default .fire

/-- `ServerExplosion.createFire`: for every position a draw; one in three is set on fire if
it is air above a block that is solid all through. -/
def createFire (ps : List Pos) : M Unit := do
  for p in ps do
    let n ← drawRandom (·.nextInt 3)
    if n == 0 && (← Level.getBlock p).isAir then
      let below ← Level.getBlock (p.step .down)
      if below.attrs.solidRender then discard <| Level.setBlock p (fireState below) 3

/-- `ServerLevel.explode(source, damageSource, damageCalculator, x, y, z, r, fire,
interactionType)` and `ServerExplosion.explode`: an explosion of the given power at `center`.
`source` is the index of the entity that explodes, which the explosion leaves alone, and
`calculator` what that entity or the caller has to say about blocks; `actor` is as in
`Entity.Item.spawnAtLocation`.

Whether the explosion has an entity as its source (`Explosion.getDirectSourceEntity`, which the
loot tables of the blocks it destroys see as `this`) is read off its kind: the explosions of
kind `block` that the model has are those of a bed and of a respawn anchor, which have none,
and every other explosion is that of an entity (which may have been removed already, as a
primed TNT is, so that `source` does not say). An end crystal, an entity that explodes as a
block does, is not modelled. -/
def explode (center : Vec3) (radius : Float32) (fire : Bool) (interaction : ExplosionInteraction)
    (calculator : DamageCalculator := {}) (source : Option Nat := none) (actor : Nat := 0) :
    M Unit := do
  -- `level.gameEvent(source, GameEvent.EXPLODE, center)`
  Component.Sculk.onGameEventAt "minecraft:explode" center { sourceEntity := source.map .entity }
  let (toBlow, random, bad) := calculateExplodedPositions (← get) center radius calculator
  modify fun l => { l with random := random }
  if bad then Level.setOverflow
  hurtEntities center radius calculator source actor
  let blockInteraction := interaction.blockInteraction
  let toBlow ←
    if blockInteraction != .keep then
      interactWithBlocks toBlow blockInteraction radius (interaction != .block)
    else pure toBlow
  if fire then createFire toBlow

end Redstone.Entity.Tnt
