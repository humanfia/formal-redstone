module

public import Redstone.Defs.Mechanics.Tick
public import Redstone.Defs.Block.FaceShape
public import Redstone.Defs.Entity.Geometry
public import Redstone.Defs.World.Light
public import Redstone.Defs.Component.Growth
public import Redstone.Defs.Component.Supported
public import Redstone.Defs.Entity.Minecart
public import Redstone.Defs.Component.Sculk

/-!
# Columns of plants, vines and blocks that cover faces

Java classes: `CactusBlock`, `SugarCaneBlock`, `BambooStalkBlock`, `BambooSaplingBlock`,
`ChorusPlantBlock` (with `PipeBlock`), `ChorusFlowerBlock`, `GrowingPlantBlock` with
`GrowingPlantHeadBlock` and `GrowingPlantBodyBlock` (`KelpBlock`, `KelpPlantBlock`,
`CaveVinesBlock`, `CaveVinesPlantBlock` with `CaveVines`, `TwistingVinesBlock`,
`TwistingVinesPlantBlock`, `WeepingVinesBlock`, `WeepingVinesPlantBlock`), `VineBlock`,
`MultifaceBlock` (resin clump; `GlowLichenBlock`, `SculkVeinBlock`).

These blocks stay only where `canSurvive` holds, and they find out through shape updates.

* A cactus, a sugar cane, a bamboo stalk, a chorus plant or flower, and a piece of a growing
  plant (kelp; cave, twisting and weeping vines) that cannot stay schedules a tick of one game
  tick, and breaks in that tick (`destroyBlock` with drops). The break is a shape update for
  the piece next to it, so a column breaks one piece per game tick, away from the piece that
  lost its support. This is how a cactus farm works: a cactus with a solid block beside it
  breaks.
* A bamboo sapling, a vine and a block that covers faces (glow lichen, sculk vein, resin clump)
  change at once, inside the shape update: the sapling becomes air, a vine loses the faces
  that nothing holds, a covering block loses the face whose block went away, and each becomes
  air when no face is left.
* The pieces of a growing plant change into one another: a head with another piece of the plant
  in front of it becomes a body, and a body with nothing of the plant in front of it becomes a
  head, of an age drawn from the level's random number generator (`getStateForPlacement`).
  Cave vines keep their berries.
* Kelp, which holds water, and a waterlogged covering block schedule a fluid tick of water on
  a shape update (`Level.scheduleFluidTick`).
* A cactus hurts the entities that touch it (`entityInside`): an item loses one of its five
  health points each time, and disappears with the last.
* Glow berries are picked from cave vines with an empty hand (`CaveVines.use`).
* A projectile breaks a chorus flower (`onProjectileHit`).
* On random ticks the plants grow, with draws from the level's random number generator in the
  order of the game. A cactus and a sugar cane age under air and at age 15 put a block of
  their kind on themselves while they are less than three high; a cactus of age 8 may get a
  cactus flower. Bamboo and its sapling grow one time in three where the light above is 9 or
  more, up to 16 high. The head of kelp and of cave, twisting and weeping vines puts a head of
  the next age in front of itself (cave vines draw their berries). A chorus flower grows
  upwards or branches and dies at age 5. A vine spreads to the sides, around corners, up and
  down.
* Bone meal (`growCrop`) grows bamboo and its sapling, kelp and the nether vines from their
  head or their body, gives cave vines berries, and spreads glow lichen to one more face, on
  the same block, beside it or around a corner, from a face and towards a direction drawn
  from the level's random number generator (`MultifaceSpreader`).

## What is left out

* The spreading of sculk veins with a charge (`SculkVeinBlock.attemptUseCharge`, through
  their own `MultifaceSpreader`): a charge comes only from a sculk catalyst when a mob dies
  near it (`SculkCatalystBlockEntity`), and mobs are excluded from the model. Bone meal on glow
  lichen, which spreads through the same spreader, is modelled (`lichenBonemeal`). Neither
  block gets random ticks.
* What a cactus does to entities other than items, experience orbs, minecarts, falling blocks,
  primed TNT, projectiles and lightning (none of the last four is hurt): any other entity sets
  `Level.overflow`. (An item frame never touches blocks.) So does an item
  with data components, which may resist the damage or spill what it contains
  (`ItemStack.canBeHurtBy`, `Item.onDestroyed`). The flag `Invulnerable` of an entity is not
  kept, so an item that has it is hurt all the same.
* The owner of a projectile that hits a chorus flower (`Projectile.mayInteract`): players and
  mobs shoot nothing here.
* The offset of bamboo and its sapling inside their cell (`BlockState.getOffset`): the
  collisions unit owns the shapes, and the entity units set `Level.overflow` at bamboo.
* Placement (`getStateForPlacement` with a context, `canBeReplaced`,
  `MultifaceBlock.isValidStateForPlacement`): players place no blocks.
* The shape of a `moving_piston` that a vine or a covering block hangs on is the one
  `Level.supportAttrs` gives. A shulker box whose lid is up holds a covering block or a vine
  only along the axis of its lid (`canAttachTo`), as in the game.

## Scenarios that wait in `tests/pending/scenarios/vine`

None waits now; `lichen-shulker`, a shulker box opening beside glow lichen, a sculk vein, a resin
clump and a vine, agrees with the server since `canAttachTo` sees the lid. (The water of kelp or of a waterlogged glow lichen flows out once the block is updated:
`tests/scenarios/vine/kelp-open-dry-wide` and `lichen-waterlogged-open-wide`. Their boxes hold
the water; two earlier versions in which it left the box, where the test runner keeps no world,
were removed.)
-/

@[expose] public section

namespace Redstone.Component.Vine

/-! ### Block tags -/

/-- The block tag `minecraft:sand`, which is `minecraft:supports_cactus`. -/
def supportsCactus : BlockId → Bool
  | .sand | .red_sand | .suspicious_sand => true
  | _ => false

/-- The block tag `minecraft:substrate_overworld`: `dirt`, `mud`, `moss_blocks` and
`grass_blocks`. -/
def substrateOverworld : BlockId → Bool
  | .dirt | .coarse_dirt | .rooted_dirt | .mud | .muddy_mangrove_roots | .moss_block
  | .pale_moss_block | .grass_block | .podzol | .mycelium => true
  | _ => false

/-- The block tag `minecraft:supports_sugar_cane`. -/
def supportsSugarCane (id : BlockId) : Bool := substrateOverworld id || supportsCactus id

/-- The block tag `minecraft:supports_bamboo`. -/
def supportsBamboo (id : BlockId) : Bool :=
  supportsCactus id || substrateOverworld id ||
    match id with
    | .bamboo | .bamboo_sapling | .gravel | .suspicious_gravel => true
    | _ => false

/-- The block tags `minecraft:supports_chorus_plant` and `minecraft:supports_chorus_flower`:
end stone. -/
def supportsChorus (b : Block) : Bool := b.is .end_stone

/-- `BlockState.liquid()`: water, lava and bubble columns. -/
def isLiquid (b : Block) : Bool := b.is .water || b.is .lava || b.is .bubble_column

/-! ### Breaking in a scheduled tick -/

/-- `Fluids.WATER.getTickDelay(level)`. -/
def waterTickDelay : Nat := 5

/-- `tick` of the blocks that break when they cannot stay. -/
def breakTick (survives : Level → Pos → Bool) (p : Pos) : M Unit := do
  if !survives (← get) p then discard <| Level.destroyBlock p true

/-- `updateShape` of `CactusBlock` and `SugarCaneBlock`: a block that cannot stay schedules the
tick in which it breaks. -/
def scheduleBreak (self : Block) (survives : Level → Pos → Bool) (p : Pos) : M Block := do
  if !survives (← get) p then Level.scheduleTick p self.id 1
  return self

/-! ### Cactus -/

/-- `CactusBlock.canSurvive`: no solid block and no lava beside it, a cactus or sand below it,
and no liquid above it. -/
def cactusCanSurvive (l : Level) (p : Pos) : Bool :=
  Direction.horizontals.all (fun d =>
      let q := p.step d
      !((l.blockAt q).attrs.solid || (l.fluidStateAt q).fluid.isLava)) &&
    (let below := l.blockAt (p.step .down)
     (below.is .cactus || supportsCactus below.id) && !isLiquid (l.blockAt (p.step .up)))

/-- `CactusBlock.entityInside`: `entity.hurt(damageSources().cactus(), 1.0F)` for the entity
with index `i`.

An item loses one health point, announces `entity_damage` and is discarded when no health is
left (`ItemEntity.hurtServer`). An experience orb loses one of its five health points and is
discarded with the last (`ExperienceOrb.hurtServer`). A minecart takes 10 points of damage and
breaks when it has more than 40 (`Entity.Minecart.hurtByBlock`; what it drops is made by its own
tick, which is where a minecart touches blocks). A falling block, primed TNT, a projectile and
lightning are not hurt. The damage of the other entities is not modelled. -/
def cactusEntityInside (i : Nat) : M Unit := do
  let some e := (← get).entity? i | return
  match e.data with
  | .item dt =>
    if dt.hasComponents then Level.setOverflow
    let health := dt.health - 1
    Level.modifyEntity i fun e => { e with data := .item { dt with health := health } }
    -- `this.gameEvent(GameEvent.ENTITY_DAMAGE, source.getEntity())`: where the item is, and a
    -- cactus is no entity
    Component.Sculk.onGameEventAt "minecraft:entity_damage" e.base.pos {}
    if health ≤ 0 then Level.removeEntity i
  | .experienceOrb dt =>
    let health := dt.health - 1
    Level.modifyEntity i fun e => { e with data := .experienceOrb { dt with health := health } }
    if health ≤ 0 then Level.removeEntity i
  | .minecart _ _ =>
    -- the items of a minecart that breaks are made by what moves it: its own tick, or a piston,
    -- which moves entities while the block entities are ticked (`Entity.Minecart.Cart.actor`)
    let l ← get
    let actor := if l.tickingBlockEntities then l.nextEntityIndex + 1 else i + 1
    Entity.Minecart.hurtByBlock i actor 1.0 false
  | .fallingBlock _ | .tnt _ | .projectile _ _ | .lightning _ => pure ()
  | _ => Level.setOverflow

/-! ### Sugar cane -/

/-- `SugarCaneBlock.canSurvive`: sugar cane below it, or a block that supports sugar cane with
water or frosted ice beside that block. -/
def sugarCaneCanSurvive (l : Level) (p : Pos) : Bool :=
  let q := p.step .down
  let below := l.blockAt q
  below.is .sugar_cane ||
    (supportsSugarCane below.id &&
      Direction.horizontals.any fun d =>
        let r := q.step d
        (l.fluidStateAt r).fluid.isWater || (l.blockAt r).is .frosted_ice)

/-! ### Bamboo -/

/-- `canSurvive` of `BambooStalkBlock` and `BambooSaplingBlock`. -/
def bambooCanSurvive (l : Level) (p : Pos) : Bool := supportsBamboo (l.blockAt (p.step .down)).id

/-- `BambooStalkBlock.updateShape`: a stalk that cannot stay schedules its break, and a thin
stalk under a thick one becomes thick. -/
def bambooUpdateShape (s : Blocks.BambooStalk) (p : Pos) (d : Direction) (neighbour : Block) :
    M Block := do
  if !bambooCanSurvive (← get) p then Level.scheduleTick p .bamboo 1
  match neighbour with
  | .bambooStalk n =>
    if d = .up && n.age.val > s.age.val then return .bambooStalk { s with age := 1 }
    else return .bambooStalk s
  | _ => return .bambooStalk s

/-- `BambooSaplingBlock.updateShape`: a sapling that cannot stay becomes air, and a sapling with
bamboo on it becomes bamboo. -/
def bambooSaplingUpdateShape (self : Block) (p : Pos) (d : Direction) (neighbour : Block) :
    M Block := do
  if !bambooCanSurvive (← get) p then return .AIR
  else if d = .up && neighbour.is .bamboo then
    return .bambooStalk { age := 0, leaves := .none, stage := 0 }
  else return self

/-! ### Faces -/

/-- One flag for each direction: the faces a vine or a covering block lies on, the sides on
which a chorus plant is connected. -/
structure Faces where
  down : Bool
  east : Bool
  north : Bool
  south : Bool
  up : Bool
  west : Bool

namespace Faces

/-- The flag of a direction. -/
def get (f : Faces) : Direction → Bool
  | .down => f.down
  | .up => f.up
  | .north => f.north
  | .south => f.south
  | .west => f.west
  | .east => f.east

/-- Sets the flag of a direction. -/
def set (f : Faces) (d : Direction) (v : Bool) : Faces :=
  match d with
  | .down => { f with down := v }
  | .up => { f with up := v }
  | .north => { f with north := v }
  | .south => { f with south := v }
  | .west => { f with west := v }
  | .east => { f with east := v }

/-- Some flag is set. -/
def any (f : Faces) : Bool := f.down || f.east || f.north || f.south || f.up || f.west

end Faces

/-- Whether a block with the attributes `a` holds what is attached to it from the direction
`d` (`d` points to the block): the face of its support shape or of its collision shape towards
the attached block is full. -/
def attachable (a : Attrs) (d : Direction) : Bool :=
  a.isFaceSturdy d.opposite || (FaceShape.ofIndex a.collision).isFaceFull d.opposite

/-- `MultifaceBlock.canAttachTo(level, directionTowardsNeighbour, neighbourPos, state)` for the
block at `q`. A shulker box whose lid is up (`ShulkerBox.isFullBlock` is false) has the collision
shape of its block entity, which reaches out of the block along the axis of the lid: its face
shapes are full on that axis and larger than a block on the other faces (`getFaceShape`), so
there only the sturdy face of its support shape holds. -/
def canAttachTo (l : Level) (d : Direction) (q : Pos) : Bool :=
  let a := l.supportAttrs q
  match l.blockAt q, l.blockEntities q with
  | .shulkerBox _ s, some (.shulkerBox e) =>
    if e.isFullBlock then attachable a d
    else a.isFaceSturdy d.opposite || d.axis == s.facing.axis
  | _, _ => attachable a d

/-! ### Chorus plant and flower -/

/-- The loop of `ChorusPlantBlock.canSurvive` over the sides: a chorus plant beside the block
settles the answer, `false` when the block has blocks above and below (`blocked`), `true` when
that plant stands on a chorus plant or on end stone. -/
def chorusPlantSides (l : Level) (p : Pos) (blocked : Bool) : List Direction → Option Bool
  | [] => none
  | d :: ds =>
    let q := p.step d
    if (l.blockAt q).is .chorus_plant then
      if blocked then some false
      else
        let below := l.blockAt (q.step .down)
        if below.is .chorus_plant || supportsChorus below then some true
        else chorusPlantSides l p blocked ds
    else chorusPlantSides l p blocked ds

/-- `ChorusPlantBlock.canSurvive`. -/
def chorusPlantCanSurvive (l : Level) (p : Pos) : Bool :=
  let below := l.blockAt (p.step .down)
  let blocked := !(l.blockAt (p.step .up)).isAir && !below.isAir
  match chorusPlantSides l p blocked Direction.horizontals with
  | some r => r
  | none => below.is .chorus_plant || supportsChorus below

/-- The connections of a chorus plant. -/
def chorusFaces (s : Blocks.ChorusPlant) : Faces := ⟨s.down, s.east, s.north, s.south, s.up, s.west⟩

/-- The chorus plant with the given connections. -/
def chorusOfFaces (f : Faces) : Block :=
  .chorusPlant
    { down := f.down, east := f.east, north := f.north, south := f.south, up := f.up,
      west := f.west }

/-- `ChorusPlantBlock.updateShape`: a plant that cannot stay schedules its break; otherwise it
connects to a chorus plant or flower on the side of the update, and to end stone below. -/
def chorusPlantUpdateShape (s : Blocks.ChorusPlant) (p : Pos) (d : Direction) (neighbour : Block) :
    M Block := do
  if !chorusPlantCanSurvive (← get) p then
    Level.scheduleTick p .chorus_plant 1
    return .chorusPlant s
  else
    let connect := neighbour.is .chorus_plant || neighbour.is .chorus_flower ||
      (d = .down && supportsChorus neighbour)
    return chorusOfFaces ((chorusFaces s).set d connect)

/-- The loop of `ChorusFlowerBlock.canSurvive` over the sides: exactly one chorus plant, and
air on the other sides. `one` says whether a plant was found already. -/
def chorusFlowerSides (l : Level) (p : Pos) : List Direction → Bool → Bool
  | [], one => one
  | d :: ds, one =>
    let n := l.blockAt (p.step d)
    if n.is .chorus_plant then
      if one then false else chorusFlowerSides l p ds true
    else if !n.isAir then false
    else chorusFlowerSides l p ds one

/-- `ChorusFlowerBlock.canSurvive`: a chorus plant or end stone below, or air below and a
single chorus plant beside it. -/
def chorusFlowerCanSurvive (l : Level) (p : Pos) : Bool :=
  let below := l.blockAt (p.step .down)
  if below.is .chorus_plant || supportsChorus below then true
  else if !below.isAir then false
  else chorusFlowerSides l p Direction.horizontals false

/-- The entity type tag `minecraft:impact_projectiles`: the projectiles that break blocks
(`Projectile.mayBreak`). -/
def impactProjectile : String → Bool
  | "minecraft:arrow" | "minecraft:spectral_arrow" | "minecraft:firework_rocket"
  | "minecraft:snowball" | "minecraft:fireball" | "minecraft:small_fireball" | "minecraft:egg"
  | "minecraft:trident" | "minecraft:dragon_fireball" | "minecraft:wither_skull"
  | "minecraft:wind_charge" | "minecraft:breeze_wind_charge" => true
  | _ => false

/-- `ChorusFlowerBlock.onProjectileHit`: a projectile that breaks blocks destroys the flower
(`destroyBlock(pos, true, projectile)`). With the projectile as its breaker the flower drops
itself, which it does not when it breaks for lack of support: the loot table asks for an entity
(`entity_properties` of `this`). So one stack is dropped here (`Block.popResource`), and the
block is then destroyed without the drops of a block that has no breaker. The projectile is the
source of the game event `block_destroy`.

The game rules `projectiles_can_break_blocks` and `mob_griefing` have their default values, and
a projectile has no owner whose rights would have to be asked (`Projectile.mayInteract`). -/
def chorusFlowerProjectileHit (p : Pos) (i : Nat) : M Unit := do
  let some e := (← get).entity? i | return
  let .projectile type _ := e.data | return
  if !impactProjectile type then return
  let state ← Level.getBlock p
  if state.isAir then return
  Level.popResource p "minecraft:chorus_flower" 1
  if ← Level.setBlock p state.fluidBlock then
    Level.gameEvent "minecraft:block_destroy" p
      { sourceEntity := some (.entity i), affectedState := some state }

/-! ### Growing plants -/

/-- A subclass pair of `GrowingPlantBlock`: the direction it grows in, its head and its body,
and whether it is kelp, which holds water (`scheduleFluidTicks`) and does not attach to a magma
block (`canAttachTo`). -/
structure Plant where
  growth : Direction
  head : BlockId
  body : BlockId
  kelp : Bool := false

/-- Kelp. -/
def kelp : Plant := { growth := .up, head := .kelp, body := .kelp_plant, kelp := true }

/-- Cave vines. -/
def caveVines : Plant := { growth := .down, head := .cave_vines, body := .cave_vines_plant }

/-- Twisting vines. -/
def twistingVines : Plant :=
  { growth := .up, head := .twisting_vines, body := .twisting_vines_plant }

/-- Weeping vines. -/
def weepingVines : Plant :=
  { growth := .down, head := .weeping_vines, body := .weeping_vines_plant }

/-- The block is a piece of the plant. -/
def Plant.has (k : Plant) (b : Block) : Bool := b.is k.head || b.is k.body

/-- `GrowingPlantBlock.canSurvive`: the block behind the piece, against the direction of
growth, is a piece of the plant or has a sturdy face towards it. -/
def plantCanSurvive (k : Plant) (l : Level) (p : Pos) : Bool :=
  let q := p.step k.growth.opposite
  let attachedTo := l.blockAt q
  !(k.kelp && attachedTo.is .magma_block) &&
    (k.has attachedTo || (l.supportAttrs q).isFaceSturdy k.growth)

/-- `GrowingPlantHeadBlock.updateShape`. `body` is what the head becomes when the plant goes on
in front of it (`updateBodyAfterConvertedFromHead`). -/
def headUpdateShape (k : Plant) (self body : Block) (p : Pos) (d : Direction)
    (neighbour : Block) : M Block := do
  if d = k.growth.opposite then
    let l ← get
    if !plantCanSurvive k l p then Level.scheduleTick p k.head 1
    else if k.has (l.blockAt (p.step k.growth)) then return body
  if d ≠ k.growth || !k.has neighbour then
    if k.kelp then Level.scheduleFluidTick p .water waterTickDelay
    return self
  else return body

/-- `GrowingPlantBodyBlock.updateShape`. `head` is the head the body becomes when nothing of
the plant is in front of it any more (`updateHeadAfterConvertedFromBody`), with the age that
`GrowingPlantHeadBlock.getStateForPlacement(random)` draws. -/
def bodyUpdateShape (k : Plant) (self : Block) (head : Fin 26 → Block) (p : Pos) (d : Direction)
    (neighbour : Block) : M Block := do
  if d = k.growth.opposite && !plantCanSurvive k (← get) p then Level.scheduleTick p k.body 1
  if d = k.growth && !k.has neighbour then
    let age ← modifyGet fun (l : Level) =>
      let (v, r) := l.random.nextInt 25
      (v, { l with random := r })
    return head ⟨age % 26, Nat.mod_lt _ (by decide)⟩
  else
    if k.kelp then Level.scheduleFluidTick p .water waterTickDelay
    return self

/-- `CaveVines.use`: picks the berries. `picked` is the block without them. The loot table
`harvest/cave_vine` gives one stack and draws nothing. -/
def caveVinesUse (berries : Bool) (picked : Block) (p : Pos) : M Bool := do
  if berries then
    Level.popResource p "minecraft:glow_berries" 1
    -- the pitch of the sound: `Mth.randomBetween(level.getRandom(), 0.8F, 1.2F)`
    modify fun l => { l with random := l.random.nextFloat24.2 }
    discard <| Level.setBlock p picked 2
    Level.gameEvent "minecraft:block_change" p
      { sourceEntity := some .player, affectedState := some picked }
    return true
  else return false

/-- The behaviour of the head of a growing plant. -/
def headBehaviour (k : Plant) (self body : Block) : Behaviour :=
  { Behaviour.inert self with
    canSurvive := plantCanSurvive k
    updateShape := fun p d _ neighbour => headUpdateShape k self body p d neighbour
    tick := breakTick (plantCanSurvive k) }

/-- The behaviour of the body of a growing plant. -/
def bodyBehaviour (k : Plant) (self : Block) (head : Fin 26 → Block) : Behaviour :=
  { Behaviour.inert self with
    canSurvive := plantCanSurvive k
    updateShape := fun p d _ neighbour => bodyUpdateShape k self head p d neighbour
    tick := breakTick (plantCanSurvive k) }

/-! ### Vines -/

/-- The faces of a vine. It has none below. -/
def vineFaces (s : Blocks.Vine) : Faces := ⟨false, s.east, s.north, s.south, s.up, s.west⟩

/-- `VineBlock.canSupportAtFace` for a side `d`, together with the second look at the vine above
that `getUpdatedState` takes: the block on that side holds the vine, or the vine above has the
same face. -/
def vineSideSupported (l : Level) (p : Pos) (d : Direction) : Bool :=
  canAttachTo l d (p.step d) ||
    match l.blockAt (p.step .up) with
    | .vine above => (vineFaces above).get d
    | _ => false

/-- `VineBlock.getUpdatedState`: the vine without the faces that nothing holds. The face `up`
asks the block above with the direction `DOWN`, as the game does
(`isAcceptableNeighbour(level, abovePos, Direction.DOWN)`), so it is the top face of that block
that has to be full. -/
def vineUpdatedState (s : Blocks.Vine) (l : Level) (p : Pos) : Blocks.Vine :=
  { up := s.up && canAttachTo l .down (p.step .up)
    north := s.north && vineSideSupported l p .north
    east := s.east && vineSideSupported l p .east
    south := s.south && vineSideSupported l p .south
    west := s.west && vineSideSupported l p .west }

/-- `VineBlock.canSurvive`: a face is left. -/
def vineCanSurvive (s : Blocks.Vine) (l : Level) (p : Pos) : Bool :=
  (vineFaces (vineUpdatedState s l p)).any

/-- `VineBlock.updateShape`: except for an update from below, the vine loses the faces that
nothing holds, and becomes air when none is left. -/
def vineUpdateShape (s : Blocks.Vine) (p : Pos) (d : Direction) : M Block := do
  if d = .down then return .vine s
  else
    let t := vineUpdatedState s (← get) p
    if (vineFaces t).any then return .vine t else return .AIR

/-! ### Blocks that cover faces -/

/-- `MultifaceBlock.canSurvive`: the block has a face, and each of its faces lies on a block
that holds it. -/
def multifaceCanSurvive (f : Faces) (l : Level) (p : Pos) : Bool :=
  f.any && Direction.values.all fun d => !f.get d || canAttachTo l d (p.step d)

/-- `MultifaceBlock.updateShape` for a block with the faces `f`; `ofFaces` gives the block with
other faces. A waterlogged block schedules a fluid tick. The face towards the neighbour goes
when the neighbour does not hold it, and the block becomes air with its last face. The game
asks the neighbour state it was given for its shape at the neighbour's position. -/
def multifaceUpdateShape (self : Block) (f : Faces) (waterlogged : Bool) (ofFaces : Faces → Block)
    (p : Pos) (d : Direction) (q : Pos) (neighbour : Block) : M Block := do
  if waterlogged then Level.scheduleFluidTick p .water waterTickDelay
  if !f.any then return .AIR
  let l ← get
  let holds := if l.blockAt q = neighbour then canAttachTo l d q else attachable neighbour.attrs d
  if f.get d && !holds then
    let g := f.set d false
    if g.any then return ofFaces g else return .AIR
  else return self

/-- The behaviour of a block that covers faces. -/
def multifaceBehaviour (self : Block) (f : Faces) (waterlogged : Bool) (ofFaces : Faces → Block) :
    Behaviour :=
  { Behaviour.inert self with
    canSurvive := multifaceCanSurvive f
    updateShape := fun p d q neighbour =>
      multifaceUpdateShape self f waterlogged ofFaces p d q neighbour }

/-! ### Growth: cactus and sugar cane -/

open Growth

/-- How many blocks of the kind `id` stand in a column that ends at `p`, `p` included: the loop
`while (level.getBlockState(pos.below(height)).is(this)) height++`. `fuel` bounds the walk; the
build height does. -/
def columnHeight (id : BlockId) (l : Level) (p : Pos) : Nat → Nat → Nat
  | 0, height => height
  | fuel + 1, height =>
    if (l.blockAt ⟨p.x, p.y - height, p.z⟩).id == id then columnHeight id l p fuel (height + 1)
    else height

/-- `random.nextDouble() <= 0.25` and `random.nextDouble() <= 0.1`: the bounds for the numerator
of the draw. -/
def cactusFlowerBound (height : Nat) : Nat := if height ≥ 3 then 2251799813685249 else 900719925474100

/-- `CactusBlock.randomTick`. Under air a cactus ages. At age 15 a cactus that is less than
three high puts a cactus on itself and starts again from 0; one that is three high stays as it
is. At age 8, where a cactus could stand above, a cactus flower may appear there (one time in
ten, one in four on a cactus three high or more).

The game then sends the new cactus above a neighbour update with the lower cactus's state
(`level.neighborChanged(aboveBlock, above, this, null, false)`); a cactus does not react to
neighbour updates, so nothing comes of it. -/
def cactusRandomTick (s : Blocks.Cactus) (p : Pos) : M Unit := do
  let above := p.step .up
  let l ← get
  if (l.blockAt above).isAir then
    let age := s.age.val
    let height := columnHeight .cactus l p 400 1
    if height ≥ 3 && age == 15 then return
    if age == 8 && cactusCanSurvive l above then
      if (← nextDouble) < cactusFlowerBound height then
        discard <| Level.setBlock above (.plain .cactus_flower)
    else if age == 15 && height < 3 then
      discard <| Level.setBlock above (.cactus ⟨0⟩)
      discard <| Level.setBlock p (.cactus ⟨0⟩) 260
    if age < 15 then discard <| Level.setBlock p (.cactus ⟨finOr (age + 1) s.age⟩) 260

/-- `SugarCaneBlock.randomTick`: under air, a sugar cane that is less than three high ages, and
at age 15 puts a sugar cane on itself and starts again from 0. -/
def sugarCaneRandomTick (s : Blocks.SugarCane) (p : Pos) : M Unit := do
  let above := p.step .up
  let l ← get
  if (l.blockAt above).isAir then
    let height := columnHeight .sugar_cane l p 400 1
    if height < 3 then
      if h : s.age.val < 15 then
        discard <| Level.setBlock p (.sugarCane ⟨⟨s.age.val + 1, by omega⟩⟩) 260
      else
        discard <| Level.setBlock above (.sugarCane ⟨0⟩)
        discard <| Level.setBlock p (.sugarCane ⟨0⟩) 260

/-! ### Growth: bamboo -/

/-- `getHeightAboveUpToMax` and `getHeightBelowUpToMax` of `BambooStalkBlock`: how many bamboo
stalks follow `p` in the direction `d`, at most 16. -/
def bambooHeight (l : Level) (p : Pos) (d : Direction) : Nat → Nat → Nat
  | 0, height => height
  | fuel + 1, height =>
    let dy : Int := if d = .up then height + 1 else -(height + 1 : Int)
    if (l.blockAt ⟨p.x, p.y + dy, p.z⟩).is .bamboo then bambooHeight l p d fuel (height + 1)
    else height

/-- `BambooStalkBlock.growBamboo(state, level, pos, random, height)`: a stalk is put on the
stalk `s` at `p`, which is `height` high. The new stalk has the leaves, and the two stalks
below it lose theirs step by step; the stalk is thick when the one below is or when there are
two stalks below; and from a height of 11 on it may be the last one (one time in four, and
always at height 15). -/
def growBamboo (s : Blocks.BambooStalk) (p : Pos) (height : Nat) : M Unit := do
  let l ← get
  let belowPos := p.step .down
  let twoBelowPos := belowPos.step .down
  let belowState := l.blockAt belowPos
  let twoBelowState := l.blockAt twoBelowPos
  let mut leaves : BambooLeaves := .none
  if height ≥ 1 then
    match belowState with
    | .bambooStalk b =>
      if b.leaves = .none then leaves := .small
      else
        leaves := .large
        if let .bambooStalk t := twoBelowState then
          discard <| Level.setBlock belowPos (.bambooStalk { b with leaves := .small })
          discard <| Level.setBlock twoBelowPos (.bambooStalk { t with leaves := .none })
    | _ => leaves := .small
  let age : Fin 2 := if s.age.val != 1 && !twoBelowState.is .bamboo then 0 else 1
  -- `(height < 11 || !(random.nextFloat() < 0.25F)) && height != 15 ? 0 : 1`
  let mut growing := true
  if height ≥ 11 then growing := !((← nextFloat) < 4194304)
  let stage : Fin 2 := if growing && height != 15 then 0 else 1
  discard <| Level.setBlock (p.step .up) (.bambooStalk { age, leaves, stage })

/-- `BambooStalkBlock.randomTick`, which the game gives to a stalk of stage 0: one time in
three, under air and with light of 9 or more above it, a stalk that is less than 16 high
grows. -/
def bambooRandomTick (s : Blocks.BambooStalk) (p : Pos) : M Unit := do
  if s.stage.val == 0 then
    if (← nextInt 3) == 0 then
      let l ← get
      let above := p.step .up
      if (l.blockAt above).isAir && 9 ≤ l.rawBrightness above then
        let height := bambooHeight l p .down 16 0 + 1
        if height < 16 then growBamboo s p height

/-- `BambooSaplingBlock.growBamboo`: a stalk with small leaves on the sapling, which then
becomes a stalk itself (`bambooSaplingUpdateShape`). -/
def growBambooSapling (p : Pos) : M Unit :=
  discard <| Level.setBlock (p.step .up) (.bambooStalk { age := 0, leaves := .small, stage := 0 })

/-- `BambooSaplingBlock.randomTick`. -/
def bambooSaplingRandomTick (p : Pos) : M Unit := do
  if (← nextInt 3) == 0 then
    let l ← get
    let above := p.step .up
    if (l.blockAt above).isAir && 9 ≤ l.rawBrightness above then growBambooSapling p

/-- Bone meal on a bamboo stalk (`isValidBonemealTarget`, `performBonemeal`): the top of the
column grows by one or two stalks while it may. -/
def bambooBonemeal (p : Pos) : M Bool := do
  let l ← get
  let heightAbove := bambooHeight l p .up 16 0
  let heightBelow := bambooHeight l p .down 16 0
  let top (heightAbove : Nat) : Pos := ⟨p.x, p.y + heightAbove, p.z⟩
  let growing (l : Level) (q : Pos) : Bool :=
    match l.blockAt q with
    | .bambooStalk t => t.stage.val != 1
    | _ => false
  let growthPos := (top heightAbove).step .up
  if !(heightAbove + heightBelow + 1 < 16 && growing l (top heightAbove) &&
      isInsideBuildHeight growthPos && (l.blockAt growthPos).isAir) then
    return false
  let newBamboo := 1 + (← nextInt 2)
  let mut heightAbove := heightAbove
  let mut totalHeight := heightAbove + heightBelow + 1
  for _ in [0:newBamboo] do
    let l ← get
    let topPos := top heightAbove
    let growthPos := topPos.step .up
    match l.blockAt topPos with
    | .bambooStalk topState =>
      if totalHeight ≥ 16 || topState.stage.val == 1 || !(l.blockAt growthPos).isAir ||
          !isInsideBuildHeight growthPos then
        return true
      growBamboo topState topPos totalHeight
      heightAbove := heightAbove + 1
      totalHeight := totalHeight + 1
    | _ => return true
  return true

/-! ### Growth: growing plants -/

/-- `canGrowInto(state)` of the head of the plant: kelp grows into water, the vines into air. -/
def Plant.canGrowInto (k : Plant) (b : Block) : Bool := if k.kelp then b.is .water else b.isAir

/-- `growPerTickProbability` as the bound for the numerator of `random.nextDouble()`: 0.14 for
kelp and 0.1 for the vines. -/
def Plant.growBound (k : Plant) : Nat := if k.kelp then 1261007895663739 else 900719925474100

/-- `GrowingPlantHeadBlock.randomTick`, for a head of age `age`: with the chance of the plant,
a head below age 25 puts a head of the next age in front of itself if the plant can grow into
what is there. `grown` is `getGrowIntoState`, the head of a given age; that of cave vines draws
whether it has berries. -/
def headRandomTick (k : Plant) (age : Nat) (grown : Nat → M Block) (p : Pos) : M Unit := do
  if age < 25 then
    if (← nextDouble) < k.growBound then
      let growthPos := p.step k.growth
      if k.canGrowInto ((← get).blockAt growthPos) then
        discard <| Level.setBlock growthPos (← grown (age + 1))

/-- `NetherVines.getBlocksToGrowWhenBonemealed(random)`: draws are made while they fall below
a chance that starts at 1 and is multiplied by 0.826 each time; the number of draws that did is
returned. The chance is a `double`, as in the game. -/
def netherVinesBlocksToGrow : Nat → Float → Nat → M Nat
  | 0, _, count => pure count
  | fuel + 1, growProbability, count => do
    if Float.ofNat (← nextDouble) / 9007199254740992.0 < growProbability then
      netherVinesBlocksToGrow fuel (growProbability * 0.826) (count + 1)
    else pure count

/-- `GrowingPlantHeadBlock.performBonemeal` for the head of age `age` at `p`: heads of
increasing age are put in front of it, as many as `getBlocksToGrowWhenBonemealed` says (one for
kelp) and as the plant can grow into. `head` gives the head of an age. -/
def headPerformBonemeal (k : Plant) (age : Nat) (head : Nat → Block) (p : Pos) : M Unit := do
  let blocksToGrow ← if k.kelp then pure 1 else netherVinesBlocksToGrow 2000 1.0 0
  let mut forwardPos := p.step k.growth
  let mut nextAge := min (age + 1) 25
  for _ in [0:blocksToGrow] do
    if !(k.canGrowInto ((← get).blockAt forwardPos) && isInsideBuildHeight forwardPos) then
      return
    discard <| Level.setBlock forwardPos (head nextAge)
    forwardPos := forwardPos.step k.growth
    nextAge := min (nextAge + 1) 25

/-- The age of the head of a growing plant other than cave vines, and the head of a given
age. -/
def head? : Block → Option (Plant × Nat × (Nat → Block))
  | .kelp s => some (kelp, s.age.val, fun n => .kelp ⟨Fin.ofNat 26 (min n 25)⟩)
  | .twistingVines s =>
    some (twistingVines, s.age.val, fun n => .twistingVines ⟨Fin.ofNat 26 (min n 25)⟩)
  | .weepingVines s =>
    some (weepingVines, s.age.val, fun n => .weepingVines ⟨Fin.ofNat 26 (min n 25)⟩)
  | _ => none

/-- Bone meal on the head of kelp or of twisting or weeping vines
(`GrowingPlantHeadBlock.isValidBonemealTarget`, `performBonemeal`). -/
def headBonemeal (k : Plant) (age : Nat) (head : Nat → Block) (p : Pos) : M Bool := do
  let growthPos := p.step k.growth
  if k.canGrowInto ((← get).blockAt growthPos) && isInsideBuildHeight growthPos then
    headPerformBonemeal k age head p
    return true
  else return false

/-- `BlockUtil.getTopConnectedBlock(level, pos, bodyBlock, growthDirection, headBlock)`: the
position of the head of the plant whose body is at `p`, if the body leads to one. -/
def getHeadPos (k : Plant) (l : Level) : Nat → Pos → Option Pos
  | 0, _ => none
  | fuel + 1, p =>
    let forwardPos := p.step k.growth
    let forwardState := l.blockAt forwardPos
    if forwardState.is k.body then getHeadPos k l fuel forwardPos
    else if forwardState.is k.head then some forwardPos
    else none

/-- Bone meal on the body of kelp or of twisting or weeping vines
(`GrowingPlantBodyBlock.isValidBonemealTarget`, `performBonemeal`): it is passed on to the head
of the plant. -/
def bodyBonemeal (k : Plant) (p : Pos) : M Bool := do
  let l ← get
  match getHeadPos k l 400 p with
  | none => return false
  | some headPos =>
    match head? (l.blockAt headPos) with
    | some (_, age, head) => headBonemeal k age head headPos
    | none => return false

/-- `random.nextFloat() < 0.11F`, the chance of berries on cave vines that grow: the bound for
the numerator of the draw. -/
def caveVinesBerriesBound : Nat := 1845494

/-! ### Growth: chorus flower -/

/-- `ChorusPlantBlock.getStateWithConnections(level, pos, plant)`: a chorus plant connected to
the chorus plants and flowers around `p`, and to end stone below. -/
def chorusWithConnections (l : Level) (p : Pos) : Block :=
  let connects (d : Direction) : Bool :=
    let b := l.blockAt (p.step d)
    b.is .chorus_plant || b.is .chorus_flower || (d = .down && supportsChorus b)
  chorusOfFaces
    ⟨connects .down, connects .east, connects .north, connects .south, connects .up,
      connects .west⟩

/-- `ChorusFlowerBlock.allNeighborsEmpty(level, pos, ignore)`. -/
def allNeighborsEmpty (l : Level) (p : Pos) (ignore : Option Direction) : Bool :=
  [Direction.north, .east, .south, .west].all fun d =>
    some d == ignore || (l.blockAt (p.step d)).isAir

/-- The chorus flower of the given age. -/
def chorusFlowerOfAge (age : Nat) : Block := .chorusFlower ⟨Fin.ofNat 6 (min age 5)⟩

/-- How many chorus plants stand below the flower at `p`, counted as the game does: `height`
starts at 1 and looks at up to four blocks further down; the flag says whether the column of
plants stands on end stone. -/
def chorusPillar (l : Level) (p : Pos) : Nat → Nat → Nat × Bool
  | 0, height => (height, false)
  | fuel + 1, height =>
    let testState := l.blockAt ⟨p.x, p.y - (height + 1), p.z⟩
    if !testState.is .chorus_plant then (height, supportsChorus testState)
    else chorusPillar l p fuel (height + 1)

/-- `ChorusFlowerBlock.randomTick`, for a flower of age `currentAge` below 5 with air above it.
The flower grows upwards (it becomes a plant, with a flower of its age above) when it stands on
end stone, on air, or on a column of plants that is short enough for a draw; otherwise it tries
to branch to the side, with flowers one age older, and when it cannot it dies (age 5). -/
def chorusFlowerRandomTick (currentAge : Nat) (p : Pos) : M Unit := do
  let above := p.step .up
  let l ← get
  if !((l.blockAt above).isAir && above.y ≤ 319) then return
  if currentAge ≥ 5 then return
  let belowState := l.blockAt (p.step .down)
  let mut growUpwards := false
  let mut pillarOnSupportBlock := false
  if supportsChorus belowState then growUpwards := true
  else if belowState.is .chorus_plant then
    let (height, onSupport) := chorusPillar l p 4 1
    pillarOnSupportBlock := onSupport
    if height < 2 then growUpwards := true
    else if height ≤ (← nextInt (if onSupport then 5 else 4)) then growUpwards := true
  else if belowState.isAir then growUpwards := true
  let l ← get
  if growUpwards && allNeighborsEmpty l above none && (l.blockAt (above.step .up)).isAir then
    discard <| Level.setBlock p (chorusWithConnections l p) 2
    discard <| Level.setBlock above (chorusFlowerOfAge currentAge) 2
  else if currentAge < 4 then
    let mut numBranchAttempts ← nextInt 4
    if pillarOnSupportBlock then numBranchAttempts := numBranchAttempts + 1
    let mut createdBranch := false
    for _ in [0:numBranchAttempts] do
      let direction ← randomHorizontal
      let target := p.step direction
      let l ← get
      if (l.blockAt target).isAir && (l.blockAt (target.step .down)).isAir &&
          allNeighborsEmpty l target (some direction.opposite) then
        discard <| Level.setBlock target (chorusFlowerOfAge (currentAge + 1)) 2
        createdBranch := true
    if createdBranch then
      discard <| Level.setBlock p (chorusWithConnections (← get) p) 2
    else discard <| Level.setBlock p (chorusFlowerOfAge 5) 2
  else discard <| Level.setBlock p (chorusFlowerOfAge 5) 2

/-! ### Growth: vines -/

/-- `state.setValue(getPropertyForFace(d), v)` for a vine and a direction other than down. -/
def vineSet (s : Blocks.Vine) (d : Direction) (v : Bool) : Blocks.Vine :=
  match d with
  | .up => { s with up := v }
  | .north => { s with north := v }
  | .south => { s with south := v }
  | .west => { s with west := v }
  | .east => { s with east := v }
  | .down => s

/-- A vine without faces: `defaultBlockState()`. -/
def vineDefault : Blocks.Vine := ⟨false, false, false, false, false⟩

/-- `VineBlock.canSpread`: at most four vines within four blocks horizontally and one
vertically, the vine itself among them. -/
def vineCanSpread (l : Level) (p : Pos) : Bool :=
  let count := (List.range 9).foldl (init := 0) fun n (dx : Nat) =>
    (List.range 3).foldl (init := n) fun n (dy : Nat) =>
      (List.range 9).foldl (init := n) fun n (dz : Nat) =>
        if (l.blockAt ⟨p.x + dx - 4, p.y + dy - 1, p.z + dz - 4⟩).is .vine then n + 1 else n
  count ≤ 4

/-- `VineBlock.hasHorizontalConnection`. -/
def vineHasHorizontal (s : Blocks.Vine) : Bool := s.north || s.east || s.south || s.west

/-- `Direction.getClockWise()` for a horizontal direction. -/
def clockWise : Direction → Direction
  | .north => .east
  | .east => .south
  | .south => .west
  | .west => .north
  | d => d

/-- `random.nextFloat() < 0.05`, a comparison with a `double`: the bound for the numerator of
the draw. -/
def vineUpBound : Nat := 838861

/-- `VineBlock.randomTick` (the game rule `spread_vines` is on): one time in four the vine
draws a direction. To a side where it has no face it spreads if there are not too many vines
around: onto the block there, or, where there is air, around the corner of a block it lies on
or onto the block above that air. Upwards it takes the face `up` when the block above holds it,
or grows into the air above with some of its faces. Otherwise it gives some of its faces to the
air or the vine below. -/
def vineRandomTick (s : Blocks.Vine) (p : Pos) : M Unit := do
  if (← nextInt 4) != 0 then return
  let testDirection ← randomDirection
  let abovePos := p.step .up
  let l ← get
  let acceptable (l : Level) (q : Pos) (d : Direction) : Bool := canAttachTo l d q
  if testDirection.axis ≠ .y && !(vineFaces s).get testDirection then
    if vineCanSpread l p then
      let testPos := p.step testDirection
      if (l.blockAt testPos).isAir then
        let cwDirection := clockWise testDirection
        let ccwDirection := cwDirection.opposite
        let cwHasConnectingFace := (vineFaces s).get cwDirection
        let ccwHasConnectingFace := (vineFaces s).get ccwDirection
        let cwTestPos := testPos.step cwDirection
        let ccwTestPos := testPos.step ccwDirection
        if cwHasConnectingFace && acceptable l cwTestPos cwDirection then
          discard <| Level.setBlock testPos (.vine (vineSet vineDefault cwDirection true)) 2
        else if ccwHasConnectingFace && acceptable l ccwTestPos ccwDirection then
          discard <| Level.setBlock testPos (.vine (vineSet vineDefault ccwDirection true)) 2
        else
          let opposite := testDirection.opposite
          if cwHasConnectingFace && (l.blockAt cwTestPos).isAir &&
              acceptable l (p.step cwDirection) opposite then
            discard <| Level.setBlock cwTestPos (.vine (vineSet vineDefault opposite true)) 2
          else if ccwHasConnectingFace && (l.blockAt ccwTestPos).isAir &&
              acceptable l (p.step ccwDirection) opposite then
            discard <| Level.setBlock ccwTestPos (.vine (vineSet vineDefault opposite true)) 2
          else if (← nextFloat) < vineUpBound then
            if acceptable l (testPos.step .up) .up then
              discard <| Level.setBlock testPos (.vine (vineSet vineDefault .up true)) 2
      else if acceptable l testPos testDirection then
        discard <| Level.setBlock p (.vine (vineSet s testDirection true)) 2
  else
    if testDirection = .up && p.y < 319 then
      -- `canSupportAtFace(level, pos, UP)`
      if acceptable l abovePos .up then
        discard <| Level.setBlock p (.vine { s with up := true }) 2
        return
      if (l.blockAt abovePos).isAir then
        if !vineCanSpread l p then return
        let mut aboveState := s
        for direction in [Direction.north, .east, .south, .west] do
          let drop ← nextBoolean
          if drop || !acceptable l (abovePos.step direction) direction then
            aboveState := vineSet aboveState direction false
        if vineHasHorizontal aboveState then discard <| Level.setBlock abovePos (.vine aboveState) 2
        return
    if p.y > -64 then
      let belowPos := p.step .down
      let belowState := l.blockAt belowPos
      let before : Option Blocks.Vine :=
        match belowState with
        | .vine b => some b
        | _ => if belowState.isAir then some vineDefault else none
      if let some before := before then
        -- `copyRandomFaces(state, before, random)`
        let mut after := before
        for direction in [Direction.north, .east, .south, .west] do
          if ← nextBoolean then
            if (vineFaces s).get direction then after := vineSet after direction true
        if before ≠ after && vineHasHorizontal after then
          discard <| Level.setBlock belowPos (.vine after) 2

/-! ### Glow lichen: `MultifaceSpreader` -/

/-- The faces of glow lichen. -/
def lichenFaces (s : Blocks.GlowLichen) : Faces := ⟨s.down, s.east, s.north, s.south, s.up, s.west⟩

/-- Glow lichen with the faces `f`. -/
def lichenWithFaces (s : Blocks.GlowLichen) (f : Faces) : Blocks.GlowLichen :=
  { s with
    down := f.down, east := f.east, north := f.north, south := f.south, up := f.up, west := f.west }

/-- `MultifaceSpreader.SpreadType.getSpreadPos` for the types of `DEFAULT_SPREAD_ORDER`, in that
order: the same place with the face `spreadDirection` (`SAME_POSITION`), the place beside in
`spreadDirection` with the same face (`SAME_PLANE`), and around the corner of the block the
face lies on (`WRAP_AROUND`). -/
def spreadPositions (p : Pos) (spreadDirection fromFace : Direction) : List (Pos × Direction) :=
  [(p, spreadDirection), (p.step spreadDirection, fromFace),
    ((p.step spreadDirection).step fromFace, spreadDirection.opposite)]

/-- `MultifaceBlock.isValidStateForPlacement(level, oldState, placementPos, placementDirection)`
for glow lichen: the block there does not have the face yet, and the block the face would lie
on holds it. -/
def lichenValidForPlacement (l : Level) (old : Block) (q : Pos) (d : Direction) : Bool :=
  (match old with
    | .glowLichen t => !(lichenFaces t).get d
    | _ => true) && canAttachTo l d (q.step d)

/-- `DefaultSpreaderConfig.canSpreadInto`: the block at `q` is air, glow lichen or a water
source (`stateCanBeReplaced`), and glow lichen can have the face `d` there. -/
def lichenCanSpreadInto (l : Level) (q : Pos) (d : Direction) : Bool :=
  let existing := l.blockAt q
  (existing.isAir || existing.is .glow_lichen || existing.is .water && existing.fluidState.isSource)
    && lichenValidForPlacement l existing q d

/-- `MultifaceSpreader.getSpreadFromFaceTowardDirection(state, level, pos, startingFace,
spreadDirection, canSpreadInto)` for glow lichen with the faces `f`: from the face
`startingFace` towards `spreadDirection`, on another axis, where the lichen has the first and
not the second, the first spread position where the lichen can spread into. -/
def lichenSpreadPos (f : Faces) (l : Level) (p : Pos) (startingFace spreadDirection : Direction) :
    Option (Pos × Direction) :=
  if spreadDirection.axis = startingFace.axis then none
  else if f.get startingFace && !f.get spreadDirection then
    (spreadPositions p spreadDirection startingFace).find? fun (q, d) => lichenCanSpreadInto l q d
  else none

/-- `DefaultSpreaderConfig.placeBlock` with `getStateForPlacement(oldState, level, pos, face)`:
glow lichen at `q` gets the face `d` (the lichen that is there, a new waterlogged one in a
water source, a new one otherwise), set with the flags 2. Returns whether the block changed. -/
def lichenPlace (q : Pos) (d : Direction) : M Bool := do
  let l ← get
  let old := l.blockAt q
  if !lichenValidForPlacement l old q d then return false
  let base : Blocks.GlowLichen :=
    match old with
    | .glowLichen t => t
    | _ => ⟨false, false, false, false, false, old.fluidState.is .water, false⟩
  Level.setBlock q (.glowLichen (lichenWithFaces base ((lichenFaces base).set d true))) 2

/-- `MultifaceSpreader.spreadFromFaceTowardRandomDirection(state, level, pos, startingFace,
random, false)`: the six directions are shuffled (`Direction.allShuffled`), and the lichen
spreads from `startingFace` towards the first of them in which it can and the block changes. -/
def lichenSpreadFromFace (f : Faces) (p : Pos) (startingFace : Direction) : M Bool := do
  for spreadDirection in ← Supported.shuffledCopy Direction.values do
    if let some (q, d) := lichenSpreadPos f (← get) p startingFace spreadDirection then
      if ← lichenPlace q d then return true
  return false

/-- `GlowLichenBlock.performBonemeal`, which is
`MultifaceSpreader.spreadFromRandomFaceTowardRandomDirection`: the six faces are shuffled, and
for each face the lichen has, in that order, the lichen tries to spread from it, until one
spreads. The draws of the inner shuffle are made only for the faces tried, as Java's streams
are lazy. -/
def lichenBonemeal (s : Blocks.GlowLichen) (p : Pos) : M Unit := do
  let f := lichenFaces s
  for face in ← Supported.shuffledCopy Direction.values do
    if f.get face then
      if ← lichenSpreadFromFace f p face then return

/-- `GlowLichenBlock.isValidBonemealTarget`: from some face of the lichen, towards some
direction, there is a place it can spread into (`canSpreadInAnyDirection`). -/
def lichenCanSpread (s : Blocks.GlowLichen) (l : Level) (p : Pos) : Bool :=
  Direction.values.any fun startingFace => Direction.values.any fun spreadDirection =>
    (lichenSpreadPos (lichenFaces s) l p startingFace spreadDirection).isSome

/-! ### Bone meal -/

/-- `BoneMealItem.growCrop` for the block `self` of this component at `p`: whether the block is
a valid target of bone meal, having applied it if so. Glow lichen spreads through its
`MultifaceSpreader` (`lichenBonemeal`). -/
def growCrop (self : Block) (p : Pos) : M Bool := do
  match self with
  | .bambooStalk _ => bambooBonemeal p
  | .plain .bamboo_sapling =>
    -- `BambooSaplingBlock.isValidBonemealTarget`
    if ((← get).blockAt (p.step .up)).isAir && isInsideBuildHeight (p.step .up) then
      growBambooSapling p
      return true
    else return false
  | .caveVines s =>
    if s.berries then return false
    discard <| Level.setBlock p (.caveVines { s with berries := true }) 2
    return true
  | .caveVinesPlant s =>
    if s.berries then return false
    discard <| Level.setBlock p (.caveVinesPlant ⟨true⟩) 2
    return true
  | .plain .kelp_plant => bodyBonemeal kelp p
  | .plain .twisting_vines_plant => bodyBonemeal twistingVines p
  | .plain .weeping_vines_plant => bodyBonemeal weepingVines p
  | .glowLichen s =>
    if !lichenCanSpread s (← get) p then return false
    lichenBonemeal s p
    return true
  | _ =>
    match head? self with
    | some (k, age, head) => headBonemeal k age head p
    | none => return false

/-- The block is one `growCrop` knows: a `BonemealableBlock` of this component. -/
def bonemealable (self : Block) : Bool :=
  match self with
  | .bambooStalk _ | .plain .bamboo_sapling | .caveVines _ | .caveVinesPlant _
  | .plain .kelp_plant | .plain .twisting_vines_plant | .plain .weeping_vines_plant
  | .glowLichen _ => true
  | _ => (head? self).isSome

/-! ### The behaviours -/

/-- The behaviour of a block that schedules its break when it cannot stay
(`CactusBlock`, `SugarCaneBlock`). -/
def column (self : Block) (survives : Level → Pos → Bool) : Behaviour :=
  { Behaviour.inert self with
    canSurvive := survives
    updateShape := fun p _ _ _ => scheduleBreak self survives p
    tick := breakTick survives }

/-- The behaviour of the blocks of this component, before bone meal. -/
def baseBehaviour (self : Block) : Behaviour :=
  match self with
  | .cactus s =>
    { column self cactusCanSurvive with
      entityInside := fun _ i => cactusEntityInside i
      randomTick := cactusRandomTick s }
  | .sugarCane s => { column self sugarCaneCanSurvive with randomTick := sugarCaneRandomTick s }
  | .bambooStalk s =>
    { Behaviour.inert self with
      canSurvive := bambooCanSurvive
      updateShape := fun p d _ neighbour => bambooUpdateShape s p d neighbour
      tick := breakTick bambooCanSurvive
      randomTick := bambooRandomTick s }
  | .plain .bamboo_sapling =>
    { Behaviour.inert self with
      canSurvive := bambooCanSurvive
      updateShape := fun p d _ neighbour => bambooSaplingUpdateShape self p d neighbour
      randomTick := bambooSaplingRandomTick }
  | .chorusPlant s =>
    { Behaviour.inert self with
      canSurvive := chorusPlantCanSurvive
      updateShape := fun p d _ neighbour => chorusPlantUpdateShape s p d neighbour
      tick := breakTick chorusPlantCanSurvive }
  | .chorusFlower s =>
    { Behaviour.inert self with
      canSurvive := chorusFlowerCanSurvive
      updateShape := fun p d _ _ => do
        if d ≠ .up && !chorusFlowerCanSurvive (← get) p then Level.scheduleTick p .chorus_flower 1
        return self
      tick := breakTick chorusFlowerCanSurvive
      randomTick := chorusFlowerRandomTick s.age.val
      onProjectileHit := fun p _ _ i => chorusFlowerProjectileHit p i }
  | .kelp s =>
    { headBehaviour kelp self (.plain .kelp_plant) with
      randomTick := headRandomTick kelp s.age.val fun n => pure (.kelp ⟨Fin.ofNat 26 (min n 25)⟩) }
  | .plain .kelp_plant => bodyBehaviour kelp self fun age => .kelp ⟨age⟩
  | .twistingVines s =>
    { headBehaviour twistingVines self (.plain .twisting_vines_plant) with
      randomTick := headRandomTick twistingVines s.age.val fun n =>
        pure (.twistingVines ⟨Fin.ofNat 26 (min n 25)⟩) }
  | .plain .twisting_vines_plant =>
    bodyBehaviour twistingVines self fun age => .twistingVines ⟨age⟩
  | .weepingVines s =>
    { headBehaviour weepingVines self (.plain .weeping_vines_plant) with
      randomTick := headRandomTick weepingVines s.age.val fun n =>
        pure (.weepingVines ⟨Fin.ofNat 26 (min n 25)⟩) }
  | .plain .weeping_vines_plant => bodyBehaviour weepingVines self fun age => .weepingVines ⟨age⟩
  | .caveVines s =>
    { headBehaviour caveVines self (.caveVinesPlant ⟨s.berries⟩) with
      useWithoutItem := fun p _ =>
        caveVinesUse s.berries (.caveVines { s with berries := false }) p
      -- `CaveVinesBlock.getGrowIntoState`: the new head draws its berries
      randomTick := headRandomTick caveVines s.age.val fun n => do
        let berries := (← nextFloat) < caveVinesBerriesBound
        pure (.caveVines ⟨Fin.ofNat 26 (min n 25), berries⟩) }
  | .caveVinesPlant s =>
    { bodyBehaviour caveVines self (fun age => .caveVines ⟨age, s.berries⟩) with
      useWithoutItem := fun p _ => caveVinesUse s.berries (.caveVinesPlant ⟨false⟩) p }
  | .vine s =>
    { Behaviour.inert self with
      canSurvive := vineCanSurvive s
      updateShape := fun p d _ _ => vineUpdateShape s p d
      randomTick := vineRandomTick s }
  | .glowLichen s =>
    multifaceBehaviour self ⟨s.down, s.east, s.north, s.south, s.up, s.west⟩ s.waterlogged fun f =>
      .glowLichen
        { s with
          down := f.down, east := f.east, north := f.north, south := f.south, up := f.up,
          west := f.west }
  | .multiface s =>
    multifaceBehaviour self ⟨s.down, s.east, s.north, s.south, s.up, s.west⟩ s.waterlogged fun f =>
      .multiface
        { s with
          down := f.down, east := f.east, north := f.north, south := f.south, up := f.up,
          west := f.west }
  | .sculkVein s =>
    multifaceBehaviour self ⟨s.down, s.east, s.north, s.south, s.up, s.west⟩ s.waterlogged fun f =>
      .sculkVein
        { s with
          down := f.down, east := f.east, north := f.north, south := f.south, up := f.up,
          west := f.west }
  | _ => .inert self

/-- The behaviour of the blocks of this component. The plants that take bone meal take it from
a player's hand (`Growth.withBoneMeal`). -/
def behaviour (self : Block) : Behaviour :=
  if bonemealable self then
    withBoneMeal (baseBehaviour self) (growCrop self) Supported.growWaterPlant
  else baseBehaviour self

end Redstone.Component.Vine
