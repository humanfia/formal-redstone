module

public import Redstone.Mechanics.Tick
public import Redstone.Block.Generated.Tags
public import Redstone.Entity.Still
public import Redstone.Component.RandomTicked
public import Redstone.World.Light
public import Redstone.Component.Growth
public import Redstone.Component.Supported

/-!
# Ground and foliage, and the blocks that stay inert

Java classes: `FarmlandBlock`, `PathBlock`, `LeavesBlock` (with `TintedParticleLeavesBlock`,
`UntintedParticleLeavesBlock`, `MangroveLeavesBlock`), `SnowyBlock` (with `GrassBlock`,
`MyceliumBlock`, through `SpreadingSnowyBlock`), `NyliumBlock`, `HugeMushroomBlock`, `MudBlock`,
`RootedDirtBlock`; and, found by the audit below, `BeaconBlock`, `EndGatewayBlock`,
`EndPortalBlock`, `TrialSpawnerBlock`, `VaultBlock`, `AmethystBlock`, `PumpkinBlock`,
`CraftingTableBlock` (with `SmithingTableBlock`), `CartographyTableBlock`, `LoomBlock`,
`StonecutterBlock`, `EnchantingTableBlock`.

* Farmland and a dirt path turn to dirt under a solid block. A shape update from above
  schedules a tick one game tick later (`updateShape`), and the tick puts dirt there
  (`turnToBaseBlock`) and announces `block_change`. Farmland stays under the blocks of the tag
  `maintains_farmland` (crops, stems, fence gates and a moving piston), a path under a fence
  gate.
* Leaves keep in `distance` how far they are from a log (the tag
  `prevents_nearby_leaf_decay`), at most 7. A shape update schedules a tick one game tick
  later unless the neighbour is a log and the distance is already 1; the tick computes the
  distance afresh from the six neighbours. So the removal of a log runs through the leaves one
  step per game tick. Waterlogged leaves schedule the fluid tick of their water on every shape
  update. Leaves that are not persistent and at distance 7 decay on a random tick.
* Grass, podzol and mycelium are `snowy` when the block above is snow, a snow block or powder
  snow.
* A block of a huge mushroom closes the face towards a neighbour of its own kind.
* Farmland dries and gets wet on random ticks (`FarmlandBlock.randomTick`).
* Grass and mycelium turn to dirt on a random tick when the block above lets no light in or
  holds a full fluid, and otherwise spread to dirt nearby when the cell above them is bright
  enough (`SpreadingSnowyBlock.randomTick`); nylium that is covered turns to netherrack
  (`NyliumBlock.randomTick`).

## World generation is left out

Bone meal on grass, nylium, a moss block and a pale moss block scatters vegetation (or, for
moss, places a patch) through world-generation features (`ConfiguredFeature.place`), and the
same goes for the trees, huge mushrooms, azalea trees and huge nether fungi of
`Redstone.Component.Supported`. World-generation features are excluded from the model by
decision: where one would be placed the model sets `Level.overflow`.

## What is not modelled

* `Block.pushEntitiesUp` for the entities the model does not move: a mob inside the top
  sixteenth of farmland or of a path that turns to dirt is lifted by the game, and here sets
  `Level.overflow`, as does a wind charge, whose box lies below its position. (Items, falling
  blocks, experience orbs, primed TNT, minecarts, the other projectiles, lightning bolts and item
  frames are lifted: `pushEntitiesUp`.)
* `fallOn` (farmland trampled by a mob or a player, hay softening a fall): the model has no
  such hook, and no mobs or players as entities.
* Rain on farmland (`isRainingAt`): the world of the model has the biome of the test harness,
  the void, where it never rains.
* Bone meal on grass, nylium and moss (world-generation features, above): `Level.overflow`.
  For moss and netherrack, which are not blocks of this component, the bone meal of a
  dispenser reaches `growCrop`; from a player's hand (`use_item`) it does nothing in the model,
  although in the game it does the same as from a dispenser, and sets no `Level.overflow`
  either: their behaviour stays `Behaviour.inert` (see the list of inert blocks below), so no
  `useItemOn` of theirs can answer. Bone meal on rooted dirt, on mangrove leaves and on netherrack (which turns
  into a nylium found around it) is modelled (`growCrop`). Every other
  `ItemStack.useOn` (a hoe, a shovel) is left out.
* Placement (`getStateForPlacement`), particles and sounds.
* An entity inside an end portal or an end gateway would travel to another dimension:
  `Level.overflow`.
* A vault that is not `inactive` and a trial spawner that is not `inactive` or that has been
  given something to spawn: their block entities look for players, spawn mobs and eject loot.
  `Level.overflow`. An inactive vault does nothing, since no player is in the world, and an
  inactive trial spawner with nothing to spawn only writes empty spawn data on its first
  tick; that is modelled.
* Carving a pumpkin with shears (`PumpkinBlock.useItemOn`) drops seeds as an item entity with
  a random motion, from a loot table: `Level.overflow`.
* The beacon's beam, its pyramid and its effects on players: none of it changes a block or
  draws from the level's random number generator, and the block entity's data is not kept.

## The blocks that stay inert

`python3 conformance/extract/list_inert.py` lists the classes whose blocks no component covers,
computed from `formal/Redstone/Redstone/Block/Generated/families.json` and
`conformance/extract/components.json`; with `--hooks` it prints the methods each class and its
superclasses declare. This is that list for Minecraft 26.3 after this component took the classes
named above: 15 classes, 288 blocks. "Nothing" means that the class declares no method beyond the
constructor, the codec, the state definition, placement, rotation, rendering, particles, path
finding and bone meal, none of which changes the level in a game tick of the model.

Each entry gives the Java class, its blocks, what it overrides, and why inert is right.

* `Block` (182 blocks: stone, planks, ores, wool, concrete, ...). Overrides nothing: it is
  `BlockBehaviour` itself.
* `AirBlock` (air, void_air, cave_air). `getRenderShape`, `getShape`: the shape is in `Attrs`.
* `RotatedPillarBlock` (60 blocks: logs, wood, pillars, basalt, ...). `rotate`, through
  `rotatePillar`: structure rotation only.
* `HayBlock` (hay_block; a `RotatedPillarBlock`). `fallOn`: the fall damage of living entities;
  the model has no such hook and no mobs.
* `GlazedTerracottaBlock` (16 blocks; a `HorizontalDirectionalBlock`). Nothing.
* `HalfTransparentBlock` (blue_ice). `skipRendering`: client only.
* `TransparentBlock` (glass). `getVisualShape`, `getShadeBrightness`,
  `propagatesSkylightDown`: rendering and light; what the light needs is in `Attrs`.
* `StainedGlassBlock` (16 blocks; a `TransparentBlock`). `getColor` of `BeaconBeamBlock`: the
  colour of a beacon beam, which is rendering.
* `TintedGlassBlock` (tinted_glass; a `TransparentBlock`). `getLightDampening`,
  `propagatesSkylightDown`: light attributes (`Redstone.World.Light`).
* `CryingObsidianBlock` (crying_obsidian). `animateTick`: particles.
* `BonemealableFeaturePlacerBlock` (moss_block, pale_moss_block). Bone meal only. The
  dispenser's bone meal reaches `growCrop` of this file through `Redstone.Component.BoneMeal`
  and sets `Level.overflow` (a world-generation feature). Bone meal from a player's hand is
  `ItemStack.useOn`, which only the blocks of a component can answer (`Growth.withBoneMeal`):
  on these blocks it does nothing in the model. They stay inert because the lemmas of
  `formal/RedstoneProps/RedstoneProps/ShiftInvariance` take moss and netherrack as blocks whose
  behaviour is `Behaviour.inert`.
* `NetherrackBlock` (netherrack). Bone meal only: from a dispenser it is modelled
  (`growCrop`), from a player's hand it does nothing, as above.
* `StructureVoidBlock` (structure_void). `getShape`, `getRenderShape`, `getShadeBrightness`:
  the shape is in `Attrs`.
* `JigsawBlock` (jigsaw; block entity `jigsaw`, no ticker). `newBlockEntity`, `useWithoutItem`,
  `canAttach`: `useWithoutItem` opens the editing screen for a player who may use operator
  blocks and changes nothing in the level; `canAttach` is world generation.
* `TestInstanceBlock` (test_instance_block; block entity `test_instance_block`, no ticker).
  `newBlockEntity`, `useWithoutItem`: as the jigsaw, a screen for operators. Running a game
  test from it is not modelled (see `Redstone.Component.CommandBlock`).

`BaseEntityBlock`, the superclass of the blocks with a block entity, overrides `triggerEvent`
to pass a block event to the block entity (`BlockEntity.triggerEvent`, false unless the block
entity says otherwise). Of the inert blocks none queues a block event.

### What the audit found

Classes that no component covered and that override a hook the model has. They are now in this
component:

* **Block entity tickers** (`getTicker`; the list of tickers is compared with the server after
  every tick): `BeaconBlock` (`BeaconBlockEntity.tick`), `EndGatewayBlock`
  (`TheEndGatewayBlockEntity.portalTick`), `TrialSpawnerBlock` (`TrialSpawner.tickServer`),
  `VaultBlock` (`VaultBlockEntity.Server.tick`). `EnchantingTableBlock.getTicker` is null on the
  server, and `EndPortalBlock`, `JigsawBlock` and `TestInstanceBlock` have none. The other two
  classes with a ticker that the foundation had left unassigned, `ConduitBlock` and
  `SpawnerBlock`, belong to `Redstone.Component.Fluid` and `Redstone.Component.Loot`.
* **`TheEndGatewayBlockEntity.portalTick`** counts the age of the gateway and queues the block
  event `(1, 0)` every 2400 ticks of age (`triggerCooldown`), which the block entity accepts.
* **`AmethystBlock.onProjectileHit`** draws the pitch of the chime from the level's random
  number generator. The draw is made by `Redstone.Entity.Projectile.onHitBlock`, for the block
  of amethyst, the budding amethyst and the clusters alike, before it calls the hook of the
  block, so the hook stays empty here. `BuddingAmethystBlock` extends `AmethystBlock`, so the
  block reaches this component by its class chain; its behaviour is that of
  `Redstone.Component.RandomTicked`.
* **`entityInside`** of `EndPortalBlock` and `EndGatewayBlock` (portal travel, excluded).
* **`useItemOn`** of `PumpkinBlock` (shears) and of `VaultBlock` (a key in an active vault).
* **`useWithoutItem`** of the work stations (`CraftingTableBlock`, `SmithingTableBlock`,
  `CartographyTableBlock`, `LoomBlock`, `StonecutterBlock`, `EnchantingTableBlock`,
  `BeaconBlock`): the player opens a menu, nothing changes in the level, and the action is
  consumed.
-/

@[expose] public section

namespace Redstone.Component.Ground

/-! ### Farmland and paths -/

/-- The top sixteenth of the cell `p`: where the collision shape of dirt exceeds the one of
farmland and of a path. -/
def raisedBox (p : Pos) : AABB := (⟨0.0, 0.9375, 0.0, 1.0, 1.0, 1.0⟩ : AABB).atBlock p

/-- `Block.pushEntitiesUp(state, newState, level, pos)` for a block at `p` to whose collision
shape the new state adds the box `added` (in the coordinates of the block): the entities whose
box meets the part that is added are lifted out of it (`Entity.teleportRelative`,
`Level.pushEntityUp`). That is done for items, falling blocks, experience orbs, primed TNT,
minecarts, projectiles and lightning bolts, whose position is all `teleportRelative` changes.
An item frame is lifted too: its box is that of `Entity.Hanging`, and setting its position
puts it into the block that holds the new position (`BlockAttachedEntity.setPos`), from which
its position and box are computed again. A wind charge, whose box lies below its position, any
other entity there, and one whose box the model does not know set `Level.overflow`. -/
def pushEntitiesUpOutOf (p : Pos) (added : AABB) : M Unit := do
  for e in (← get).entities do
    match e.data with
    | .itemFrame glow d =>
      let box := Entity.Hanging.boundingBox d
      if box.intersects (added.atBlock p) then
        let shape : PlacedShape := ⟨Shape.ofBoxes [added], p⟩
        let offset := Phys.collideShapes .y (box.move ⟨0.0, 1.0, 0.0⟩) [shape] (-1.0)
        let pos : Vec3 := ⟨e.base.pos.x, e.base.pos.y + (1.0 + offset), e.base.pos.z⟩
        let d := { d with pos := pos.blockPos }
        Level.setEntity
          { e with base := { e.base with pos := Entity.Hanging.position d }
                   data := .itemFrame glow d }
    | _ =>
      match Entity.Still.boundingBox? e with
      | some box =>
        if box.intersects (added.atBlock p) then
          match e.data with
          | .item _ | .fallingBlock _ | .experienceOrb _ | .tnt _ | .minecart _ _
          | .lightning _ => Level.pushEntityUp e.index box p [added]
          | .projectile type _ =>
            if type.endsWith "wind_charge" then Level.setOverflow
            else Level.pushEntityUp e.index box p [added]
          | _ => Level.setOverflow
      | none => Level.setOverflow

/-- `Block.pushEntitiesUp(state, newState, level, pos)` for farmland or a path that becomes a
full block: the top sixteenth is added (`pushEntitiesUpOutOf`). -/
def pushEntitiesUp (p : Pos) : M Unit :=
  pushEntitiesUpOutOf p ⟨0.0, 0.9375, 0.0, 1.0, 1.0, 1.0⟩

/-- `turnToBaseBlock(sourceEntity, state, level, pos)` of `FarmlandBlock` and `PathBlock`, whose
base block is dirt: the block becomes dirt and `block_change` is announced. -/
def turnToBaseBlock (p : Pos) : M Unit := do
  pushEntitiesUp p
  let newState : Block := .plain .dirt
  discard <| Level.setBlock p newState
  Level.gameEvent "minecraft:block_change" p { affectedState := some newState }

/-- `FarmlandBlock.shouldMaintainFarmland(level, pos)`. -/
def shouldMaintainFarmland (l : Level) (p : Pos) : Bool :=
  BlockTag.maintains_farmland (l.blockAt (p.step .up)).id

/-- `FarmlandBlock.canSurvive`: the block above is not solid, or it is one that maintains
farmland. -/
def farmlandCanSurvive (l : Level) (p : Pos) : Bool :=
  !(l.blockAt (p.step .up)).attrs.solid || shouldMaintainFarmland l p

/-- `PathBlock.canSurvive`: the block above is not solid, or it is a fence gate. -/
def pathCanSurvive (l : Level) (p : Pos) : Bool :=
  let above := l.blockAt (p.step .up)
  !above.attrs.solid || BlockClass.fenceGateBlock above.id

/-- `updateShape` of `FarmlandBlock` and `PathBlock`: when the block above changes and the block
cannot stay, a tick is scheduled one game tick later. -/
def groundUpdateShape (self : Block) (canSurvive : Level → Pos → Bool) (p : Pos)
    (d : Direction) : M Block := do
  if d = .up && !canSurvive (← get) p then Level.scheduleTick p self.id 1
  return self

/-- `FarmlandBlock.isNearWater(level, pos)`: there is water within four blocks horizontally, at
the height of the farmland or one above. -/
def isNearWater (l : Level) (p : Pos) : Bool :=
  (List.range 9).any fun (dx : Nat) => (List.range 2).any fun (dy : Nat) => (List.range 9).any fun (dz : Nat) =>
    (l.blockAt ⟨p.x + dx - 4, p.y + dy, p.z + dz - 4⟩).fluidState.fluid.isWater

/-- `FarmlandBlock.randomTick`: farmland near water becomes wet at once; otherwise it dries by
one step, and dry farmland that no plant maintains turns to dirt. Rain is left out: it never
rains in the void. -/
def farmlandRandomTick (s : Blocks.Farmland) (p : Pos) : M Unit := do
  let l ← get
  if !isNearWater l p then
    if h : 0 < s.moisture.val then
      let moisture : Fin 8 := ⟨s.moisture.val - 1, by omega⟩
      discard <| Level.setBlock p (.farmland { s with moisture }) 2
    else if !shouldMaintainFarmland l p then turnToBaseBlock p
  else if s.moisture.val < 7 then
    discard <| Level.setBlock p (.farmland { s with moisture := 7 }) 2

/-- The behaviour of farmland. -/
def farmland (s : Blocks.Farmland) : Behaviour :=
  let self : Block := .farmland s
  { Behaviour.inert self with
    canSurvive := farmlandCanSurvive
    updateShape := fun p d _ _ => groundUpdateShape self farmlandCanSurvive p d
    tick := fun p => do
      if !farmlandCanSurvive (← get) p then turnToBaseBlock p
    randomTick := farmlandRandomTick s }

/-- The behaviour of a dirt path. Its tick does not ask again whether the path can stay. -/
def path : Behaviour :=
  let self : Block := .plain .dirt_path
  { Behaviour.inert self with
    canSurvive := pathCanSurvive
    updateShape := fun p d _ _ => groundUpdateShape self pathCanSurvive p d
    tick := turnToBaseBlock }

/-! ### Leaves -/

/-- The properties `distance`, `persistent` and `waterlogged` of leaves, of any of the four
families. -/
def leaves? : Block → Option (IntRange 1 7 × Bool × Bool)
  | .leaves s => some (s.distance, s.persistent, s.waterlogged)
  | .tintedParticleLeaves _ s => some (s.distance, s.persistent, s.waterlogged)
  | .untintedParticleLeaves _ s => some (s.distance, s.persistent, s.waterlogged)
  | .mangroveLeaves s => some (s.distance, s.persistent, s.waterlogged)
  | _ => none

/-- `state.setValue(DISTANCE, distance)` for leaves. -/
def setDistance (b : Block) (distance : IntRange 1 7) : Block :=
  match b with
  | .leaves s => .leaves { s with distance }
  | .tintedParticleLeaves id s => .tintedParticleLeaves id { s with distance }
  | .untintedParticleLeaves id s => .untintedParticleLeaves id { s with distance }
  | .mangroveLeaves s => .mangroveLeaves { s with distance }
  | _ => b

/-- `LeavesBlock.getDistanceAt(state)`: 0 for a log, the distance of leaves, and 7 for
anything else. (Only leaves have the property `DISTANCE`; the `distance` of scaffolding is
another property.) -/
def getDistanceAt (b : Block) : Nat :=
  if BlockTag.prevents_nearby_leaf_decay b.id then 0
  else
    match leaves? b with
    | some (distance, _, _) => distance.val
    | none => 7

/-- The distance `LeavesBlock.updateDistance(state, level, pos)` gives: one more than the least
distance among the six neighbours, at most 7. -/
def newDistance (l : Level) (p : Pos) : Nat :=
  Direction.values.foldl (fun n d => min n (getDistanceAt (l.blockAt (p.step d)) + 1)) 7

/-- `LeavesBlock.updateDistance(state, level, pos)`. -/
def updateDistance (self : Block) (l : Level) (p : Pos) : Block :=
  match IntRange.ofNat? 1 7 (newDistance l p) with
  | some distance => setDistance self distance
  | none => self

/-- `Fluids.WATER.getTickDelay(level)`. -/
def waterTickDelay : Nat := 5

/-- The behaviour of leaves with the given properties. -/
def leaves (self : Block) (distance : IntRange 1 7) (persistent waterlogged : Bool) :
    Behaviour :=
  { Behaviour.inert self with
    updateShape := fun p _ _ neighbour => do
      if waterlogged then Level.scheduleFluidTick p .water waterTickDelay
      let distanceFromNeighbor := getDistanceAt neighbour + 1
      if distanceFromNeighbor != 1 || distance.val != distanceFromNeighbor then
        Level.scheduleTick p self.id 1
      return self
    tick := fun p => do
      discard <| Level.setBlock p (updateDistance self (← get) p)
    -- `decaying(state)`; the game only gives the random tick to such leaves.
    randomTick := fun p => do
      if !persistent && distance.val == 7 then
        Level.dropResources self p
        discard <| Level.removeBlock p false }

/-! ### Snowy ground and huge mushrooms -/

/-- `SnowyBlock.updateShape`: the block above decides `snowy`. `setSnowy` gives the state with
that property. -/
def snowy (self : Block) (setSnowy : Bool → Block) : Behaviour :=
  { Behaviour.inert self with
    updateShape := fun _ d _ neighbour =>
      return if d = .up then setSnowy (BlockTag.snow neighbour.id) else self }

/-- `LightEngine.getLightDampeningInto(state, aboveState, Direction.UP,
aboveState.getLightDampening())`: 16 where the face between the block and the block above it is
closed to light, and what the block above takes from light otherwise. -/
def lightDampeningIntoAbove (self above : Block) : Nat :=
  if Light.shapeOccludes self above .up then 16 else Light.lightDampening above

/-- `SpreadingSnowyBlock.canStayAlive(state, level, pos)`: under a single layer of snow always;
never under a full fluid; otherwise where light can enter from above. -/
def canStayAlive (self : Block) (l : Level) (p : Pos) : Bool :=
  let above := l.blockAt (p.step .up)
  let singleLayer := match above with
    | .snowLayer s => s.layers.val == 1
    | _ => false
  if singleLayer then true
  else if above.fluidState.isFull then false
  else lightDampeningIntoAbove self above < 15

/-- `SpreadingSnowyBlock.canPropagate(state, level, pos)`. -/
def canPropagate (self : Block) (l : Level) (p : Pos) : Bool :=
  canStayAlive self l p && !(l.blockAt (p.step .up)).fluidState.fluid.isWater

/-- `SpreadingSnowyBlock.randomTick` of grass and mycelium, whose base block is dirt: a block
that cannot stay alive becomes dirt; otherwise, where the cell above is bright enough, it tries
four cells nearby and turns the dirt it finds there into its own kind. `setSnowy` gives the
state of the block with that property. -/
def spreadingRandomTick (self : Block) (setSnowy : Bool → Block) (p : Pos) : M Unit := do
  if !canStayAlive self (← get) p then
    discard <| Level.setBlock p (.plain .dirt) 3
  else if 9 ≤ (← get).maxLocalRawBrightness (p.step .up) then
    (List.range 4).forM fun _ => do
      let dx ← RandomTicked.nextInt 3
      let dy ← RandomTicked.nextInt 5
      let dz ← RandomTicked.nextInt 3
      let testPos : Pos := ⟨p.x + dx - 1, p.y + dy - 3, p.z + dz - 1⟩
      let l ← get
      if (l.blockAt testPos).is .dirt && canPropagate (setSnowy false) l testPos then
        let snowy := BlockTag.snow (l.blockAt (testPos.step .up)).id
        discard <| Level.setBlock testPos (setSnowy snowy) 3

/-- The behaviour of grass and of mycelium: snowy ground that dies and spreads. -/
def spreading (self : Block) (setSnowy : Bool → Block) : Behaviour :=
  { snowy self setSnowy with randomTick := spreadingRandomTick self setSnowy }

/-- `NyliumBlock.randomTick`: nylium under a block that lets no light in becomes netherrack. -/
def nylium (self : Block) : Behaviour :=
  { Behaviour.inert self with
    randomTick := fun p => do
      let above := (← get).blockAt (p.step .up)
      if 15 ≤ lightDampeningIntoAbove self above then
        discard <| Level.setBlock p (.plain .netherrack) 3 }

/-- `state.setValue(PROPERTY_BY_DIRECTION.get(d), value)` for a block of a huge mushroom. -/
def setFace (s : Blocks.HugeMushroom) (d : Direction) (value : Bool) : Blocks.HugeMushroom :=
  match d with
  | .down => { s with down := value }
  | .up => { s with up := value }
  | .north => { s with north := value }
  | .south => { s with south := value }
  | .west => { s with west := value }
  | .east => { s with east := value }

/-- The behaviour of a block of a huge mushroom (`HugeMushroomBlock.updateShape`). -/
def hugeMushroom (id : Blocks.HugeMushroom.Id) (s : Blocks.HugeMushroom) : Behaviour :=
  let self : Block := .hugeMushroom id s
  { Behaviour.inert self with
    updateShape := fun _ d _ neighbour =>
      return if neighbour.id == self.id then .hugeMushroom id (setFace s d false) else self }

/-! ### Blocks found by the audit -/

/-- A block whose `useWithoutItem` opens a menu: nothing changes in the level, and the action
is consumed (`InteractionResult.SUCCESS`). -/
def menu (self : Block) : Behaviour :=
  { Behaviour.inert self with useWithoutItem := fun _ _ => return true }

/-- The behaviour of a beacon. `BeaconBlockEntity.tick` follows the beam and the pyramid and
gives effects to players; none of this is kept, but the ticker is part of the level. -/
def beacon : Behaviour :=
  { menu (.plain .beacon) with ticksBlockEntity := true }

/-- `BlockEntity.setChanged(level, pos, state)` for the gateway at `p`: the comparators around
are told. -/
def gatewaySetChanged (p : Pos) : M Unit := Level.updateNeighbourForOutputSignal p .end_gateway

/-- `TheEndGatewayBlockEntity.portalTick`: the gateway grows older, and every 2400 ticks of age
it starts its cooldown of 40 ticks, which queues a block event (`triggerCooldown`). The block
entity is marked as changed (`setChanged`) when the beam of its first 200 ticks ends, when the
cooldown starts (once by `triggerCooldown` and once by the tick) and when it ends.

The cooldown counter is not saved: a gateway that is loaded with an age just past a multiple of
2400 has no cooldown (the scenario `ground/gateway-loaded-mid-cooldown`). -/
def gatewayTick (p : Pos) : M Unit := do
  let some (.endGateway data) ← Level.peekBlockEntity p | return
  let spawning : Bool := data.age < 200
  let coolingDown : Bool := data.teleportCooldown > 0
  let age := data.age + 1
  let start : Bool := !coolingDown && age % 2400 == 0
  let teleportCooldown := if start then 40 else data.teleportCooldown - 1
  Level.setBlockEntity p (.endGateway { data with age, teleportCooldown })
  if start then
    -- `triggerCooldown`
    Level.blockEvent p .end_gateway 1 0
    gatewaySetChanged p
  if spawning != decide (age < 200) || coolingDown != decide (teleportCooldown > 0) then
    gatewaySetChanged p

/-- The data of the block entity that the game saves: the cooldown of an end gateway is not
saved. The test runner compares this with a trace. -/
def savedData (be : BlockEntity) : BlockEntity :=
  match be with
  | .endGateway data => .endGateway { data with teleportCooldown := 0 }
  | _ => be

/-- The behaviour of an end gateway. -/
def endGateway : Behaviour :=
  { Behaviour.inert (.plain .end_gateway) with
    ticksBlockEntity := true
    blockEntityTick := gatewayTick
    -- `TheEndGatewayBlockEntity.triggerEvent`: the event 1 starts the cooldown.
    triggerEvent := fun p a _ => do
      match ← Level.getBlockEntity p with
      | some (.endGateway data) =>
        if a == 1 then Level.setBlockEntity p (.endGateway { data with teleportCooldown := 40 })
        return a == 1
      | some _ => return a == 1
      | none => return false
    -- `setAsInsidePortal`: travel to another place, not modelled.
    entityInside := fun _ _ => Level.setOverflow }

/-- The behaviour of an end portal: an entity inside would travel to the End. -/
def endPortal : Behaviour :=
  { Behaviour.inert (.plain .end_portal) with entityInside := fun _ _ => Level.setOverflow }

/-- The behaviour of a trial spawner. `TrialSpawner.tickServer`: an inactive spawner that has
nothing to spawn stays as it is (`TrialSpawnerState.tickAndGetNext`: no display entity can be
made); every other state looks for players and spawns mobs, which is not modelled.

Looking for the display entity asks for the next spawn data
(`TrialSpawnerStateData.getOrCreateNextSpawnData`). A spawner that has none yet, as every
freshly placed one, gets empty spawn data on its first tick and is marked as changed
(`TrialSpawnerBlockEntity.markUpdated`, which is `setChanged`): the comparators around are
told, once. -/
def trialSpawner (s : Blocks.TrialSpawner) : Behaviour :=
  { Behaviour.inert (.trialSpawner s) with
    ticksBlockEntity := true
    blockEntityTick := fun p => do
      let some (.trialSpawner data) ← Level.peekBlockEntity p | Level.setOverflow
      if s.trial_spawner_state != .inactive || data.hasSpawnData then Level.setOverflow
      else if !data.nextSpawnData then
        Level.setBlockEntity p (.trialSpawner { data with nextSpawnData := true })
        Level.updateNeighbourForOutputSignal p .trial_spawner }

/-- The behaviour of a vault. `VaultBlockEntity.Server.tick`: an inactive vault looks for
players, finds none and stays inactive; the other states end in a change of state, a new
display item or ejected loot, which is not modelled. `useItemOn` on an active vault tries the
item as a key. -/
def vault (s : Blocks.Vault) : Behaviour :=
  { Behaviour.inert (.vault s) with
    ticksBlockEntity := true
    blockEntityTick := fun _ => do
      if s.vault_state != .inactive then Level.setOverflow
    useItemOn := fun _ _ _ => do
      if s.vault_state == .active then
        Level.setOverflow
        return true
      else return false }

/-- The behaviour of a pumpkin: shears carve it (`PumpkinBlock.useItemOn`), which drops seeds
as an item entity; that is not modelled. -/
def pumpkin : Behaviour :=
  { Behaviour.inert (.plain .pumpkin) with
    useItemOn := fun _ _ item => do
      if item == "minecraft:shears" then
        Level.setOverflow
        return true
      else return false }

/-! ### Bone meal -/

/-- `BoneMealItem.growCrop` for the block `self` of this component at `p`: whether the block is
a valid target of bone meal, having applied it if so. Rooted dirt grows hanging roots below it
and mangrove leaves a hanging propagule, where there is air. Netherrack beside nylium turns into
that nylium (`NetherrackBlock.performBonemeal`; with both kinds around, a `nextBoolean()` of the
level picks one). Grass, nylium and moss place world-generation features: `Level.overflow`,
where they are valid targets.

`propagatesSkylightDown` of the block above netherrack is read as a light dampening of 0: the
default `getLightDampening` is 0 exactly for a block that propagates sky light down and is not
`isSolidRender`, and the only override with another value (`LeavesBlock`, 1) is for blocks that
do not propagate it. -/
def growCrop (self : Block) (p : Pos) : M Bool := do
  let below := p.step .down
  match self with
  | .plain .rooted_dirt =>
    if ((← get).blockAt below).isAir && Growth.isInsideBuildHeight below then
      discard <| Level.setBlock below (.hangingRoots ⟨false⟩)
      return true
    else return false
  | .mangroveLeaves _ =>
    if ((← get).blockAt below).isAir then
      -- `MangrovePropaguleBlock.createNewHangingPropagule()`
      discard <| Level.setBlock below
        (.mangrovePropagule { age := 0, hanging := true, stage := 0, waterlogged := false }) 2
      return true
    else return false
  | .grass _ | .plain .warped_nylium | .plain .crimson_nylium | .plain .moss_block
  | .plain .pale_moss_block =>
    -- `isValidBonemealTarget` of `GrassBlock`, `NyliumBlock` and
    -- `BonemealableFeaturePlacerBlock`: air above
    if ((← get).blockAt (p.step .up)).isAir then
      Level.setOverflow
      return true
    else return false
  | .plain .netherrack =>
    -- `NetherrackBlock.isValidBonemealTarget`: a block above that lets the light of the sky
    -- through (`propagatesSkylightDown`, read as in the docstring) and nylium among the 27
    -- blocks around
    let l ← get
    if (l.blockAt (p.step .up)).attrs.lightDampening != 0 then return false
    let offsets : List Int := [-1, 0, 1]
    let around := offsets.flatMap fun dx => offsets.flatMap fun dy => offsets.map fun dz =>
      (l.blockAt ⟨p.x + dx, p.y + dy, p.z + dz⟩).id
    let foundBlue := around.contains .warped_nylium
    let foundRed := around.contains .crimson_nylium
    if !foundBlue && !foundRed then return false
    -- `isBonemealSuccess` is always true; `performBonemeal`
    let warped ← if foundBlue && foundRed then Growth.nextBoolean else pure foundBlue
    discard <| Level.setBlock p (.plain (if warped then .warped_nylium else .crimson_nylium))
    return true
  | _ => return false

/-- The block is one `growCrop` knows: a `BonemealableBlock` of this component, or moss or
netherrack, which no component has. -/
def bonemealable (self : Block) : Bool :=
  match self with
  | .plain .rooted_dirt | .mangroveLeaves _ | .grass _ | .plain .warped_nylium
  | .plain .crimson_nylium | .plain .moss_block | .plain .pale_moss_block
  | .plain .netherrack => true
  | _ => false

/-! ### The behaviours -/

/-- The behaviour of the blocks of this component, before bone meal. Mud does nothing outside
`PointedDripstoneBlock.maybeTransferFluid`. -/
def baseBehaviour (self : Block) : Behaviour :=
  match self with
  | .farmland s => farmland s
  | .leaves s => leaves self s.distance s.persistent s.waterlogged
  | .tintedParticleLeaves _ s => leaves self s.distance s.persistent s.waterlogged
  | .untintedParticleLeaves _ s => leaves self s.distance s.persistent s.waterlogged
  | .mangroveLeaves s => leaves self s.distance s.persistent s.waterlogged
  | .grass s => spreading self fun snowy => .grass { s with snowy }
  | .mycelium s => spreading self fun snowy => .mycelium { s with snowy }
  | .snowy s => snowy self fun snowy => .snowy { s with snowy }
  | .hugeMushroom id s => hugeMushroom id s
  | .trialSpawner s => trialSpawner s
  | .vault s => vault s
  | .loom _ | .stonecutter _ => menu self
  | .plain id =>
    match id with
    | .dirt_path => path
    | .warped_nylium | .crimson_nylium => nylium self
    | .beacon => beacon
    | .end_gateway => endGateway
    | .end_portal => endPortal
    | .budding_amethyst => RandomTicked.behaviour self
    | .pumpkin => pumpkin
    | .crafting_table | .smithing_table | .cartography_table | .enchanting_table => menu self
    | _ => .inert self
  | _ => .inert self

/-- The behaviour of the blocks of this component. The blocks that take bone meal take it from
a player's hand (`Growth.withBoneMeal`). -/
def behaviour (self : Block) : Behaviour :=
  if bonemealable self then
    Growth.withBoneMeal (baseBehaviour self) (growCrop self) Supported.growWaterPlant
  else baseBehaviour self

end Redstone.Component.Ground
