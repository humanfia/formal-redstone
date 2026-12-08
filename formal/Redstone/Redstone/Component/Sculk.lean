module

public import Redstone.Mechanics.Tick

/-!
# Sculk sensors and shriekers

Java classes: `SculkSensorBlock`, `CalibratedSculkSensorBlock`, `SculkSensorBlockEntity`,
`CalibratedSculkSensorBlockEntity`, `SculkShriekerBlock`, `SculkShriekerBlockEntity`,
`SculkCatalystBlock`, and the vibration system they share: `VibrationSystem`,
`VibrationSelector`, `GameEventDispatcher`.

A sculk sensor hears the game events around it. An event it accepts becomes a vibration, which
travels one block per game tick; when it arrives the sensor is active for 30 game ticks (a
calibrated sensor for 10), with a signal that is stronger the nearer the event was, and then
cools down for 10 game ticks. A comparator reads the frequency of the event. A calibrated
sensor only accepts the frequency given by the signal at its back. A shrieker hears the
clicking of activated sensors, and shrieks when a player caused it.

`onGameEvent` is the hook that `Level.gameEvent` calls: an event of a block, heard at the centre
of the block. An event of an entity happens at the exact position of the entity
(`Entity.gameEvent(event)`, `Level.gameEvent(event, Vec3, context)`): the entity modules call
`entityGameEvent` and `onGameEventAt` for those, with the entity as the source of the event
where the game names one.

## The source of a vibration

A vibration keeps the entity that caused its event, and the game saves it as the UUID of that
entity. The model's entities have no UUID, but the game draws it from the generator of the
entity, which the test harness seeds from the id of the entity (`Entity.randomOfId`), so the
UUID is a function of the index of the entity (`entityUuid`, under the assumption of
`Entity.id`). `savedData`, which gives a block entity the form in which a trace shows it, puts
it in.

## Tests

`conformance/data/scenarios/sculk`. The scenarios `entity-*` have an entity make the event (an item,
a minecart, primed TNT or a falling block lands, a minecart rolls, an item frame falls off, an
entity presses a plate, an arrow presses a button), with wool in the way of some;
`calibrated-negative-back*` put a comparator with a stored output below zero behind a
calibrated sensor; `saved-source-*` start from a saved vibration that names an entity by its
UUID. Sensors that hear projectiles, explosions, lightning and a suspicious block are in the
scenarios of those units (`projectile/sculk-*`, `minecart/tnt-*-sculk`, `lightning/sculk-hears`,
`falling-structure/suspicious-lands-by-sensor`).

## What is left out

* Of the source entity of an event the following is used: whether it is a player (for the
  shrieker), that it is kept in the vibration, and that an item entity of wool, or of a carpet
  of wool, makes no vibration (`Entity.dampensVibrations`). An entity that is no longer in the
  world when its event is heard is taken not to dampen. Sneaking and spectators are not
  modelled, nor is the owner of a projectile (`projectile_owner` of a saved vibration, and the
  player behind a projectile or a thrown item for the shrieker).
  A vibration read from saved data only has the UUID of its source, which the game looks up
  when the vibration arrives (`resolveSource`); the UUID of the tests' player finds nothing,
  because that player is not an entity of the server's world.
* An entity that was given a UUID of its own (`UUID` in the data of a summoned entity): the
  model takes the UUID the constructor of the entity draws.
* The shrieker never warns and never summons a warden (`canRespond` is false): the tests run
  with the game rule `spawn_wardens` off, and the warning level of a player is not part of the
  model. With that, `tryRespond` and `preRemoveSideEffects` do nothing.
* The catalyst does not react to deaths (mobs are not modelled) and its charge cursors do not
  spread; a catalyst that has cursors sets `Level.overflow`.
* `requiresAdjacentChunksToBeTicking`: every chunk is loaded and ticking.
* Sounds, particles and advancement triggers. The pitch of the sensor's sounds is drawn from the
  level's random generator, which is modelled.
-/

@[expose] public section

namespace Redstone.Component.Sculk

open BlockEntities (VibrationInfo VibrationData)

/-! ### Block tags -/

/-- The sixteen dye colours, as they appear in block names. -/
def dyeColors : List String :=
  ["white", "orange", "magenta", "light_blue", "yellow", "lime", "pink", "gray", "light_gray",
    "cyan", "purple", "blue", "brown", "green", "red", "black"]

/-- The names of the sixteen blocks `minecraft:<colour><suffix>`. -/
def coloredNames (suffix : String) : List String :=
  dyeColors.map fun c => "minecraft:" ++ c ++ suffix

/-- The names of the blocks of the tag `minecraft:occludes_vibration_signals`: wool. -/
def occludingNames : List String := coloredNames "_wool"

/-- The names of the blocks of the tag `minecraft:dampens_vibrations`: wool, and the carpets,
slabs and stairs made of it. -/
def dampeningNames : List String :=
  coloredNames "_wool" ++ coloredNames "_carpet" ++ coloredNames "_wool_slab" ++
    coloredNames "_wool_stairs"

/-- The block tag `minecraft:occludes_vibration_signals`. -/
def occludesVibrationSignals (b : Block) : Bool := occludingNames.contains b.id.name

/-- The block tag `minecraft:dampens_vibrations`. -/
def dampensVibrations (b : Block) : Bool := dampeningNames.contains b.id.name

/-- The block tag `minecraft:vibration_resonators`: the block of amethyst. -/
def isVibrationResonator (b : Block) : Bool := b.is .amethyst_block

/-! ### Game events -/

/-- `VibrationSystem.getResonanceEventByFrequency`. -/
def resonanceEvent (frequency : Nat) : String := s!"minecraft:resonate_{frequency}"

/-- `VibrationSystem.getGameEventFrequency`: the frequency of a game event, from 1 to 15, or 0
for an event that is not a vibration. -/
def gameEventFrequency (event : String) : Nat :=
  match event with
  | "minecraft:step" | "minecraft:swim" | "minecraft:flap" => 1
  | "minecraft:projectile_land" | "minecraft:hit_ground" | "minecraft:splash"
  | "minecraft:bounce" => 2
  | "minecraft:item_interact_finish" | "minecraft:projectile_shoot"
  | "minecraft:instrument_play" => 3
  | "minecraft:entity_action" | "minecraft:elytra_glide" | "minecraft:unequip" => 4
  | "minecraft:entity_dismount" | "minecraft:equip" => 5
  | "minecraft:entity_interact" | "minecraft:shear" | "minecraft:entity_mount" => 6
  | "minecraft:entity_damage" => 7
  | "minecraft:drink" | "minecraft:eat" => 8
  | "minecraft:container_close" | "minecraft:block_close" | "minecraft:block_deactivate"
  | "minecraft:block_detach" => 9
  | "minecraft:container_open" | "minecraft:block_open" | "minecraft:block_activate"
  | "minecraft:block_attach" | "minecraft:prime_fuse" | "minecraft:note_block_play" => 10
  | "minecraft:block_change" => 11
  | "minecraft:block_destroy" | "minecraft:fluid_pickup" => 12
  | "minecraft:block_place" | "minecraft:fluid_place" => 13
  | "minecraft:entity_place" | "minecraft:lightning_strike" | "minecraft:teleport" => 14
  | "minecraft:entity_die" | "minecraft:explode" => 15
  | _ => ((List.range 16).find? fun f => 0 < f && event == resonanceEvent f).getD 0

/-- The game event tag `minecraft:vibrations`. It lists exactly the events that have a
frequency. -/
def isVibration (event : String) : Bool := gameEventFrequency event != 0

/-- The game event tag `minecraft:shrieker_can_listen`. -/
def shriekerCanListen (event : String) : Bool :=
  event == "minecraft:sculk_sensor_tendrils_clicking"

/-! ### Points of space

Vibrations are computed in `double` and `float` arithmetic as the game does; Lean's `Float`
and `Float32` are these types. -/

/-- `Mth.floor`. -/
def floorInt (x : Float) : Int := x.floor.toInt64.toInt

/-- `Vec3.atCenterOf(pos)`. -/
def centerOf (p : Pos) : Vec3 :=
  ⟨Float.ofInt p.x + 0.5, Float.ofInt p.y + 0.5, Float.ofInt p.z + 0.5⟩

/-- `BlockPos.containing(vec)`. -/
def blockContaining (v : Vec3) : Pos := ⟨floorInt v.x, floorInt v.y, floorInt v.z⟩

/-- `Vec3.distanceTo`. -/
def distanceTo (a b : Vec3) : Float :=
  let xd := b.x - a.x
  let yd := b.y - a.y
  let zd := b.z - a.z
  Float.sqrt (xd * xd + yd * yd + zd * zd)

/-- `Vec3i.distSqr`, as an integer. -/
def distSqr (a b : Pos) : Int :=
  (a.x - b.x) * (a.x - b.x) + (a.y - b.y) * (a.y - b.y) + (a.z - b.z) * (a.z - b.z)

/-- `VibrationSystem.Listener.distanceBetweenInBlocks`. -/
def distanceBetweenInBlocks (origin dest : Pos) : Float32 :=
  (Float.sqrt (Float.ofInt (distSqr origin dest))).toFloat32

/-- The vibration of the event `event` at `origin`, for a listener at `dest`
(`new VibrationInfo(event, (float) origin.distanceTo(dest), origin, sourceEntity)`). -/
def vibrationInfo (event : String) (origin dest : Vec3) (source : Option GameEventSource) :
    VibrationInfo :=
  ⟨event, (distanceTo origin dest).toFloat32.toBits.toNat, origin.x.toBits.toNat,
    origin.y.toBits.toNat, origin.z.toBits.toNat, source⟩

/-- `VibrationInfo.distance`. -/
def distanceOf (v : VibrationInfo) : Float32 := Float32.ofBits (UInt32.ofNat v.distance)

/-- `VibrationInfo.pos`. -/
def posOf (v : VibrationInfo) : Vec3 :=
  ⟨Float.ofBits (UInt64.ofNat v.x), Float.ofBits (UInt64.ofNat v.y),
    Float.ofBits (UInt64.ofNat v.z)⟩

/-- `User.calculateTravelTimeInTicks`: one game tick per block, rounded down. -/
def travelTime (v : VibrationInfo) : Nat := (floorInt (distanceOf v).toFloat).toNat

/-- `VibrationSystem.getRedstoneStrengthForDistance(distance, listenerRadius)`: 15 next to the
listener, falling to 1 at the edge of its range. -/
def redstoneStrengthForDistance (distance : Float32) (listenerRadius : Nat) : Nat :=
  let powerScale := 15.0 / Float.ofNat listenerRadius
  (max 1 (15 - floorInt (powerScale * distance.toFloat))).toNat

/-! ### Occlusion -/

/-- `Mth.lerp`. -/
def lerp (alpha p0 p1 : Float) : Float := p0 + alpha * (p1 - p0)

/-- `Mth.frac`. -/
def frac (x : Float) : Float := x - x.floor

/-- `Mth.sign`. -/
def sign (x : Float) : Int := if x == 0.0 then 0 else if x > 0.0 then 1 else -1

/-- `Double.MAX_VALUE`. -/
def maxDouble : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF

/-- The `double` `-1.0E-7`, by which `traverseBlocks` moves the two ends of the line apart. -/
def nudgeEnds : Float := Float.ofBits 0xBE7AD7F29ABCAF48

/-- The loop of `BlockGetter.traverseBlocks`, bounded by `fuel` steps: walks from block to
block along the line, and tells whether a block satisfying `hit` is reached before the end. -/
def traverseLoop (hit : Pos → Bool) (signX signY signZ : Int) (tDeltaX tDeltaY tDeltaZ : Float) :
    Nat → Pos → Float → Float → Float → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, cur, tX, tY, tZ =>
    if tX ≤ 1.0 ∨ tY ≤ 1.0 ∨ tZ ≤ 1.0 then
      let (cur, tX, tY, tZ) :=
        if tX < tY then
          if tX < tZ then ({ cur with x := cur.x + signX }, tX + tDeltaX, tY, tZ)
          else ({ cur with z := cur.z + signZ }, tX, tY, tZ + tDeltaZ)
        else if tY < tZ then ({ cur with y := cur.y + signY }, tX, tY + tDeltaY, tZ)
        else ({ cur with z := cur.z + signZ }, tX, tY, tZ + tDeltaZ)
      if hit cur then true
      else traverseLoop hit signX signY signZ tDeltaX tDeltaY tDeltaZ fuel cur tX tY tZ
    else false

/-- `BlockGetter.traverseBlocks(from, to, ...)` for a visitor that stops at the blocks
satisfying `hit`: some block on the line from `start` to `stop` satisfies `hit`. The line is
at most `fuel` blocks long. -/
def traverseBlocks (hit : Pos → Bool) (start stop : Vec3) (fuel : Nat) : Bool :=
  if start == stop then false
  else
    let toX := lerp nudgeEnds stop.x start.x
    let toY := lerp nudgeEnds stop.y start.y
    let toZ := lerp nudgeEnds stop.z start.z
    let fromX := lerp nudgeEnds start.x stop.x
    let fromY := lerp nudgeEnds start.y stop.y
    let fromZ := lerp nudgeEnds start.z stop.z
    let cur : Pos := ⟨floorInt fromX, floorInt fromY, floorInt fromZ⟩
    if hit cur then true
    else
      let dx := toX - fromX
      let dy := toY - fromY
      let dz := toZ - fromZ
      let signX := sign dx
      let signY := sign dy
      let signZ := sign dz
      let tDeltaX := if signX = 0 then maxDouble else Float.ofInt signX / dx
      let tDeltaY := if signY = 0 then maxDouble else Float.ofInt signY / dy
      let tDeltaZ := if signZ = 0 then maxDouble else Float.ofInt signZ / dz
      let tX := tDeltaX * (if signX > 0 then 1.0 - frac fromX else frac fromX)
      let tY := tDeltaY * (if signY > 0 then 1.0 - frac fromY else frac fromY)
      let tZ := tDeltaZ * (if signZ > 0 then 1.0 - frac fromZ else frac fromZ)
      traverseLoop hit signX signY signZ tDeltaX tDeltaY tDeltaZ fuel cur tX tY tZ

/-- The `float` `1.0E-5F`, as a `double`. -/
def nudge : Float := (Float32.ofBits 0x3727C5AC).toFloat

/-- `Vec3.relative(direction, distance)`. -/
def relative (v : Vec3) (d : Direction) (distance : Float) : Vec3 :=
  match d with
  | .down => { v with y := v.y - distance }
  | .up => { v with y := v.y + distance }
  | .north => { v with z := v.z - distance }
  | .south => { v with z := v.z + distance }
  | .west => { v with x := v.x - distance }
  | .east => { v with x := v.x + distance }

/-- `VibrationSystem.Listener.isOccluded`: wool lies between the block of the event and the
block of the listener. Six lines are tried, from points next to the centre of the first block
to the centre of the second; the vibration is occluded when each of them meets wool. -/
def isOccluded (l : Level) (origin dest : Vec3) : Bool :=
  let a := blockContaining origin
  let b := blockContaining dest
  let fuel := ((a.x - b.x).natAbs + (a.y - b.y).natAbs + (a.z - b.z).natAbs) + 8
  Direction.values.all fun d =>
    traverseBlocks (fun p => occludesVibrationSignals (l.blockAt p))
      (relative (centerOf a) d nudge) (centerOf b) fuel

/-! ### Block states -/

/-- The properties of a sculk sensor, calibrated or not. -/
structure SensorState where
  /-- `PHASE`. -/
  phase : SculkSensorPhase
  /-- `POWER`. -/
  power : Fin 16
  /-- `WATERLOGGED`. -/
  waterlogged : Bool
  /-- `FACING`, for a calibrated sensor. -/
  facing : Option Direction

/-- The properties of the block, if it is a sculk sensor (`SculkSensorBlock`). -/
def sensorState? : Block → Option SensorState
  | .sculkSensor s => some ⟨s.sculk_sensor_phase, s.power, s.waterlogged, none⟩
  | .calibratedSculkSensor s =>
    some ⟨s.sculk_sensor_phase, s.power, s.waterlogged, some s.facing.toDirection⟩
  | _ => none

/-- `state.setValue(PHASE, phase)`. -/
def withPhase (b : Block) (phase : SculkSensorPhase) : Block :=
  match b with
  | .sculkSensor s => .sculkSensor { s with sculk_sensor_phase := phase }
  | .calibratedSculkSensor s => .calibratedSculkSensor { s with sculk_sensor_phase := phase }
  | b => b

/-- `state.setValue(POWER, power)`. -/
def withPower (b : Block) (power : Nat) : Block :=
  let power : Fin 16 := ⟨min power 15, by omega⟩
  match b with
  | .sculkSensor s => .sculkSensor { s with power := power }
  | .calibratedSculkSensor s => .calibratedSculkSensor { s with power := power }
  | b => b

/-- `getActiveTicks`: how long a sensor stays active. -/
def activeTicks (b : Block) : Nat := if b.is .calibrated_sculk_sensor then 10 else 30

/-! ### Listeners -/

/-- The vibration data of a block entity that listens to vibrations
(`VibrationSystem.getVibrationData`). -/
def vibrationData? : BlockEntity → Option VibrationData
  | .sculkSensor d => some d.listener
  | .calibratedSculkSensor d => some d.listener
  | .sculkShrieker d => some d.listener
  | _ => none

/-- Replaces the vibration data of a block entity. -/
def setVibrationData (be : BlockEntity) (v : VibrationData) : BlockEntity :=
  match be with
  | .sculkSensor d => .sculkSensor { d with listener := v }
  | .calibratedSculkSensor d => .calibratedSculkSensor { d with listener := v }
  | .sculkShrieker d => .sculkShrieker { d with listener := v }
  | be => be

/-- `Mth.createInsecureUUID(random)` for the generator of the entity with the given index, as
the four ints of the NBT form of a UUID: the UUID of that entity (`Entity.getUUID`). The
constructor of `Entity` draws it first of all, as two `nextLong`, from the generator that the
test harness seeds with the id of the entity times `0x9E3779B97F4A7C15`; the id of the entity
with index `i` is `i + 2` (`Entity.id` and `Entity.randomOfId`, which are defined above this
module, with what they assume). -/
def entityUuid (index : Nat) : List Int :=
  let r := JavaRandom.ofSeed (((index + 2) * 0x9E3779B97F4A7C15) % 2 ^ 64)
  -- `nextLong()`: `((long) next(32) << 32) + next(32)`, the second as a signed `int`
  let nextLong (r : JavaRandom) : Nat × JavaRandom :=
    let (upper, r) := r.next 32
    let (lower, r) := r.next 32
    ((upper * 2 ^ 32 + lower + (if lower ≥ 2 ^ 31 then 2 ^ 64 - 2 ^ 32 else 0)) % 2 ^ 64, r)
  let (most, r) := nextLong r
  let (least, _) := nextLong r
  let most := (most &&& 0xFFFFFFFFFFFF0FFF) ||| 0x4000
  let least := (least &&& 0x3FFFFFFFFFFFFFFF) ||| 2 ^ 63
  let int (n : Nat) : Int := if n ≥ 2 ^ 31 then (n : Int) - 2 ^ 32 else n
  [int (most >>> 32), int (most % 2 ^ 32), int (least >>> 32), int (least % 2 ^ 32)]

/-- A vibration as the game saves it: of the entity that caused it only the UUID is written
(`VibrationInfo.CODEC`): that of the player (`VibrationInfo.saved`) or of an entity of the
model (`entityUuid`). -/
def savedInfo (v : VibrationInfo) : VibrationInfo :=
  match v.source with
  | some (.entity i) => { v with source := some (.saved (entityUuid i)) }
  | _ => v.saved

/-- The block entity as the game saves it, as far as vibrations go: a vibration caused by a
player or by an entity is written with the UUID of its source (`savedInfo`). A trace shows
saved data only, so this is what the tests compare with it. -/
def savedData (be : BlockEntity) : BlockEntity :=
  match vibrationData? be with
  | some d =>
    setVibrationData be
      { d with
        currentVibration := d.currentVibration.map savedInfo
        selector := d.selector.map fun (v, tick) => (savedInfo v, tick) }
  | none => be

/-- `User.getListenerRadius`. -/
def listenerRadius : BlockEntity → Nat
  | .calibratedSculkSensor _ => 16
  | _ => 8

/-- The block of the block entity's cached state (`BlockEntity.getBlockState().getBlock()`). -/
def listenerBlock : BlockEntity → BlockId
  | .calibratedSculkSensor _ => .calibrated_sculk_sensor
  | .sculkShrieker _ => .sculk_shrieker
  | _ => .sculk_sensor

/-- Changes the vibration data of the listener at `q`. In the game the data belongs to the
block entity object, which can be changed even after it was removed from the world; this is
not modelled, and sets `Level.overflow`. -/
def modifyData (q : Pos) (f : VibrationData → VibrationData) : M Unit := do
  match ← Level.getBlockEntity q with
  | some be =>
    match vibrationData? be with
    | some d => Level.setBlockEntity q (setVibrationData be (f d))
    | none => Level.setOverflow
  | none => Level.setOverflow

/-- `User.onDataChanged`, which is `BlockEntity.setChanged`: the comparators that read the
block are updated. -/
def onDataChanged (q : Pos) (block : BlockId) : M Unit :=
  Level.updateNeighbourForOutputSignal q block

/-- `level.getRandom().nextFloat()`, for the pitch of a sound. -/
def nextFloat : M Unit := modify fun l => { l with random := l.random.nextFloat24.2 }

/-! ### Hearing a game event -/

/-- `Entity.dampensVibrations()` for the source of an event: an item entity whose stack is in
the item tag `minecraft:dampens_vibrations`, which holds the items of the blocks of the block
tag of that name (`ItemEntity.dampensVibrations`). No other entity of the model dampens. -/
def sourceDampensVibrations (l : Level) : Option GameEventSource → Bool
  | some (.entity i) =>
    match l.entity? i with
    | some e =>
      match e.data with
      | .item d => dampeningNames.contains d.item
      | _ => false
    | none => false
  | _ => false

/-- `User.isValidVibration(event, context)`: the listener listens to events of this kind, the
entity that caused the event does not dampen vibrations, and the event is not about a block
that dampens vibrations. -/
def isValidVibration (l : Level) (be : BlockEntity) (event : String)
    (context : GameEventContext) : Bool :=
  let listenable :=
    match be with
    | .sculkShrieker _ => shriekerCanListen event
    | _ => isVibration event
  listenable && !sourceDampensVibrations l context.sourceEntity &&
    !context.affectedState.any dampensVibrations

/-- `SculkSensorBlockEntity.VibrationUser.canReceiveVibration`: the event is not the placing or
breaking of the sensor itself, it has a frequency, and the sensor is inactive. -/
def sensorCanReceiveVibration (state : Block) (q src : Pos) (event : String) : Bool :=
  if src = q ∧ (event == "minecraft:block_destroy" || event == "minecraft:block_place") then
    false
  else if gameEventFrequency event = 0 then false
  else (sensorState? state).any (·.phase = .inactive)

/-- The signal that the block at `p` gives in the direction `back.opposite` is below zero: it
is a powered comparator that points its output that way and whose stored output is negative
(`BlockEntities.Comparator.below`, see `Redstone.Component.Comparator`). `Level.getSignal`
gives 0 for it. -/
def signalBelowZero (l : Level) (p : Pos) (back : Direction) : Bool :=
  match l.blockAt p, l.blockEntities p with
  | .comparator s, some (.comparator d) =>
    s.powered && s.facing.toDirection = back && d.below > 0
  | _, _ => false

/-- `User.canReceiveVibration(level, pos, event, context)` for the listener `be` at `q`, whose
block state is `state`; `src` is the block of the event. A calibrated sensor that receives a
signal at its back only accepts the events whose frequency is that signal
(`CalibratedSculkSensorBlockEntity.getBackSignal`, which takes the signal as it is: a signal
below zero is the frequency of no event). A shrieker accepts the events caused by a player
while it is not shrieking. -/
def canReceiveVibration (be : BlockEntity) (state : Block) (q src : Pos) (event : String)
    (context : GameEventContext) : M Bool := do
  match be with
  | .sculkSensor _ => return sensorCanReceiveVibration state q src event
  | .calibratedSculkSensor _ =>
    let some facing := (sensorState? state).bind (·.facing) | return false
    let back := facing.opposite
    if signalBelowZero (← get) (q.step back) back then return false
    let comparisonType ← Level.getSignal (q.step back) back
    if comparisonType ≠ 0 ∧ gameEventFrequency event ≠ comparisonType then return false
    else return sensorCanReceiveVibration state q src event
  | .sculkShrieker _ =>
    let .sculkShrieker s := state | return false
    return !s.shrieking && context.sourceEntity = some .player
  | _ => return false

/-- `VibrationSelector.shouldReplaceVibration`: among the events heard in one game tick the
nearest wins, and among equally near ones the one of highest frequency. A candidate left from
an earlier game tick is kept. -/
def shouldReplaceVibration (selector : Option (VibrationInfo × Int)) (new : VibrationInfo)
    (now : Int) : Bool :=
  match selector with
  | none => true
  | some (previous, tick) =>
    if now ≠ tick then false
    else if distanceOf new < distanceOf previous then true
    else if distanceOf new > distanceOf previous then false
    else gameEventFrequency new.gameEvent > gameEventFrequency previous.gameEvent

/-- `VibrationSystem.Listener.scheduleVibration`: proposes the event as the vibration of the
listener at `q` (`VibrationSelector.addCandidate`). -/
def scheduleVibration (q : Pos) (event : String) (source : Option GameEventSource)
    (origin : Vec3) : M Unit := do
  let now : Int := (← get).gameTime
  let new := vibrationInfo event origin (centerOf q) source
  modifyData q fun d =>
    if shouldReplaceVibration d.selector new now then { d with selector := some (new, now) }
    else d

/-- `VibrationSystem.Listener.handleGameEvent`: the listener at `q` hears the event `event`
that happened at `origin`. -/
def handleGameEvent (q : Pos) (event : String) (context : GameEventContext) (origin : Vec3) :
    M Unit := do
  let some be ← Level.getBlockEntity q | return
  let some data := vibrationData? be | return
  if data.currentVibration.isSome then return
  if !isValidVibration (← get) be event context then return
  let state ← Level.getBlock q
  if !(← canReceiveVibration be state q (blockContaining origin) event context) then return
  if isOccluded (← get) origin (centerOf q) then return
  scheduleVibration q event context.sourceEntity origin

/-- `GameEventDispatcher.post(event, position, context)`: every listener hears the event if
the block of the event is within its radius (`getPostableListenerPosition`).

The listeners are the block entities of sensors and shriekers. They are registered when the
block entity is added to the world, at the same time as its ticker, and removed with it, so
they are found in the list of ticking block entities. The order in which they hear the event
does not matter, because hearing only changes the listener's own data. The game only looks in
the chunk sections within the notification radius of the event, which is 16 for every event
these listeners accept and covers their radius. The catalyst also listens, but only for the
death of a mob. -/
def onGameEventAt (event : String) (origin : Vec3) (context : GameEventContext) : M Unit := do
  let l ← get
  let src := blockContaining origin
  (l.blockEntityTickers ++ l.pendingBlockEntityTickers).forM fun q => do
    let some be ← Level.getBlockEntity q | return
    if (vibrationData? be).isSome then
      let r : Int := listenerRadius be
      if distSqr q src ≤ r * r then handleGameEvent q event context origin

/-- `Level.gameEvent(event, pos, context)`: the reaction of vibration listeners to the game
event named `event` at the centre of the block `p`. -/
def onGameEvent (event : String) (p : Pos) (context : GameEventContext) : M Unit :=
  onGameEventAt event (centerOf p) context

/-- `Entity.gameEvent(event)`, and `Level.gameEvent(event, entity.position(), Context.of(entity,
state))`: the entity with index `i`, which is at `pos`, announces the event `event` where it
is, as its own; `affectedState` is the block state the event is about, if any. -/
def entityGameEvent (event : String) (i : Nat) (pos : Vec3) (affectedState : Option Block := none) :
    M Unit :=
  onGameEventAt event pos { sourceEntity := some (.entity i), affectedState }

/-! ### The sensor -/

/-- `SculkSensorBlock.updateNeighbours`: neighbour updates around the sensor and around the
block below it. -/
def updateNeighbours (q : Pos) (block : BlockId) : M Unit := do
  Level.updateNeighborsAt q block
  Level.updateNeighborsAt (q.step .down) block

/-- `SculkSensorBlock.tryResonateVibration`: every block of amethyst next to the sensor repeats
the vibration, as the resonance event of its frequency. -/
def tryResonateVibration (source : Option GameEventSource) (q : Pos) (frequency : Nat) :
    M Unit :=
  Direction.values.forM fun d => do
    let relativePos := q.step d
    let blockState ← Level.getBlock relativePos
    if isVibrationResonator blockState then
      Level.gameEvent (resonanceEvent frequency) relativePos
        { sourceEntity := source, affectedState := some blockState }

/-- `SculkSensorBlock.activate`. -/
def activate (source : Option GameEventSource) (q : Pos) (state : Block) (st : SensorState)
    (calculatedPower vibrationFrequency : Nat) : M Unit := do
  discard <| Level.setBlock q (withPower (withPhase state .active) calculatedPower)
  Level.scheduleTick q state.id (activeTicks state)
  updateNeighbours q state.id
  tryResonateVibration source q vibrationFrequency
  Level.gameEvent "minecraft:sculk_sensor_tendrils_clicking" q { sourceEntity := source }
  if !st.waterlogged then nextFloat

/-- `SculkSensorBlock.deactivate`. -/
def deactivate (q : Pos) (state : Block) : M Unit := do
  discard <| Level.setBlock q (withPower (withPhase state .cooldown) 0)
  Level.scheduleTick q state.id 10
  updateNeighbours q state.id

/-- `SculkSensorBlockEntity.setLastVibrationFrequency`, for the sensor at `q`. -/
def setLastVibrationFrequency (q : Pos) (frequency : Nat) : M Unit := do
  match ← Level.getBlockEntity q with
  | some (.sculkSensor d) =>
    Level.setBlockEntity q (.sculkSensor { d with lastVibrationFrequency := frequency })
  | some (.calibratedSculkSensor d) =>
    Level.setBlockEntity q (.calibratedSculkSensor { d with lastVibrationFrequency := frequency })
  | _ => pure ()

/-- `SculkSensorBlockEntity.VibrationUser.onReceiveVibration`: a vibration that started at the
block `origin` arrives at the sensor at `q`. -/
def sensorOnReceiveVibration (be : BlockEntity) (q origin : Pos) (event : String)
    (source : Option GameEventSource) : M Unit := do
  let state ← Level.getBlock q
  let some st := sensorState? state | return
  if st.phase = .inactive then
    let eventFrequency := gameEventFrequency event
    setLastVibrationFrequency q eventFrequency
    let calculatedPower :=
      redstoneStrengthForDistance (distanceBetweenInBlocks origin q) (listenerRadius be)
    activate source q state st calculatedPower eventFrequency

/-! ### The shrieker -/

/-- `SculkShriekerBlockEntity.tryShriek(level, tryGetPlayer(sourceEntity))`: the shrieker at
`q` shrieks if a player set it off. `canRespond` is taken to be false, so no warning is given
(see the module docstring). -/
def tryShriek (q : Pos) (source : Option GameEventSource) : M Unit := do
  if source ≠ some .player then return
  let .sculkShrieker s ← Level.getBlock q | return
  if !s.shrieking then
    if let some (.sculkShrieker d) ← Level.getBlockEntity q then
      Level.setBlockEntity q (.sculkShrieker { d with warningLevel := 0 })
    -- `shriek`
    discard <| Level.setBlock q (.sculkShrieker { s with shrieking := true }) 2
    Level.scheduleTick q .sculk_shrieker 90
    Level.gameEvent "minecraft:shriek" q { sourceEntity := source }

/-! ### The vibration ticker -/

/-- `VibrationInfo.getEntity(level)`: the entity behind a vibration when it arrives. A vibration
made in this run keeps its entity. One read from saved data only has a UUID, which the game
looks up among the entities of the world (`level.getEntity(uuid)`): it is found if an entity of
the model has that UUID (`entityUuid`). The player of the tests is not in the world, so the
UUID of a player finds nothing (`GameEventSource.resolve`). -/
def resolveSource (l : Level) : Option GameEventSource → Option GameEventSource
  | some (.saved uuid) =>
    (l.entities.find? fun e => entityUuid e.index == uuid).map fun e => .entity e.index
  | s => s

/-- `VibrationSystem.Ticker.receiveVibration`: the vibration arrives at the listener at `q`. -/
def receiveVibration (q : Pos) (be : BlockEntity) (vibration : VibrationInfo) : M Bool := do
  let origin := blockContaining (posOf vibration)
  -- `currentVibration.getEntity(serverLevel).orElse(null)`
  let source := resolveSource (← get) vibration.source
  match be with
  | .sculkShrieker _ => tryShriek q source
  | _ => sensorOnReceiveVibration be q origin vibration.gameEvent source
  -- `data.setCurrentVibration(null)`, which changes nothing in the world if the listener was
  -- removed meanwhile
  if let some be ← Level.getBlockEntity q then
    if let some d := vibrationData? be then
      Level.setBlockEntity q (setVibrationData be { d with currentVibration := none })
  return true

/-- `VibrationSystem.Ticker.tick`, the ticker of the block entities of sensors and shriekers.
If no vibration is travelling, the candidate heard before this game tick starts travelling
(`trySelectAndScheduleVibration`). A travelling vibration comes one block nearer, and is
received when it arrives. -/
def vibrationTick (q : Pos) : M Unit := do
  let some be ← Level.getBlockEntity q | return
  let some data := vibrationData? be | return
  let block := listenerBlock be
  let now : Int := (← get).gameTime
  if data.currentVibration.isNone then
    if let some (info, tick) := data.selector then
      if tick < now then
        modifyData q fun _ => ⟨some info, travelTime info, none⟩
        onDataChanged q block
  let some be ← Level.getBlockEntity q | Level.setOverflow
  let some data := vibrationData? be | Level.setOverflow
  let some vibration := data.currentVibration | return
  let mut hasChanged : Bool := data.travelTimeInTicks > 0
  let travelTimeInTicks := data.travelTimeInTicks - 1
  modifyData q fun d => { d with travelTimeInTicks := travelTimeInTicks }
  if travelTimeInTicks = 0 then hasChanged ← receiveVibration q be vibration
  if hasChanged then onDataChanged q block

/-! ### Behaviours -/

/-- The behaviour of a sculk sensor, calibrated or not (`SculkSensorBlock`,
`CalibratedSculkSensorBlock`). -/
def sensor (self : Block) (st : SensorState) : Behaviour :=
  let signal (d : Direction) : Nat := if st.facing = some d then 0 else st.power
  { Behaviour.inert self with
    updateShape := fun p _ _ _ => do
      if st.waterlogged then Level.scheduleFluidTick p .water Fluid.water.tickDelay
      return self
    signal := fun _ _ d => signal d
    ownSignal := fun _ _ => st.power
    directSignal := fun _ _ d => if d = .up then signal d else 0
    analogSignal := fun l p _ =>
      let frequency :=
        match l.blockEntities p with
        | some (.sculkSensor d) => d.lastVibrationFrequency
        | some (.calibratedSculkSensor d) => d.lastVibrationFrequency
        | _ => 0
      if st.phase = .active then frequency else 0
    ticksBlockEntity := true
    blockEntityTick := vibrationTick
    tick := fun p => do
      match st.phase with
      | .active => deactivate p self
      | .cooldown =>
        discard <| Level.setBlock p (withPhase self .inactive)
        if !st.waterlogged then nextFloat
      | .inactive => pure ()
    stepOn := fun p i => do
      if st.phase = .inactive then
        let some e := (← get).entity? i | return
        if e.data.typeName == "minecraft:warden" then return
        let some be ← Level.getBlockEntity p | return
        let step := "minecraft:step"
        match be with
        | .sculkSensor _ | .calibratedSculkSensor _ =>
          if ← canReceiveVibration be self p p step { affectedState := some self } then
            -- `forceScheduleVibration`
            scheduleVibration p step (some (.entity i)) e.base.pos
        | _ => pure ()
    onPlace := fun p oldState _ => do
      if !self.is oldState.id then
        if st.power.val > 0 && !(← get).hasScheduledTick p self.id then
          discard <| Level.setBlock p (withPower self 0) 18
    affectNeighborsAfterRemoval := fun p _ => do
      if st.phase = .active then updateNeighbours p self.id }

/-- The behaviour of a sculk shrieker (`SculkShriekerBlock`). `stepOn` does nothing: only a
player sets off the shrieker, and players do not walk in the model. -/
def shrieker (s : Blocks.SculkShrieker) : Behaviour :=
  let self : Block := .sculkShrieker s
  { Behaviour.inert self with
    updateShape := fun p _ _ _ => do
      if s.waterlogged then Level.scheduleFluidTick p .water Fluid.water.tickDelay
      return self
    ticksBlockEntity := true
    blockEntityTick := vibrationTick
    tick := fun p => do
      if s.shrieking then
        discard <| Level.setBlock p (.sculkShrieker { s with shrieking := false }) }

/-- The behaviour of a sculk catalyst (`SculkCatalystBlock`). Its block entity ticks the charge
cursors of the `SculkSpreader`, which does nothing while there are none. -/
def catalyst (s : Blocks.SculkCatalyst) : Behaviour :=
  let self : Block := .sculkCatalyst s
  { Behaviour.inert self with
    ticksBlockEntity := true
    blockEntityTick := fun p => do
      if let some (.sculkCatalyst d) ← Level.getBlockEntity p then
        if d.cursors ≠ 0 then Level.setOverflow
    tick := fun p => do
      if s.bloom then discard <| Level.setBlock p (.sculkCatalyst { s with bloom := false }) }

/-- The behaviour of the blocks of this component. -/
def behaviour (self : Block) : Behaviour :=
  match self with
  | .sculkShrieker s => shrieker s
  | .sculkCatalyst s => catalyst s
  | _ =>
    match sensorState? self with
    | some st => sensor self st
    | none => .inert self

end Redstone.Component.Sculk
