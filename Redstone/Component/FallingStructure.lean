module

public import Redstone.Entity.FallingBlock
public import Redstone.Entity.Still
public import Redstone.Block.FaceShape
public import Redstone.Component.Growth

/-!
# Structures that fall apart

Java classes: `ScaffoldingBlock`, `SpeleothemBlock` with `PointedDripstoneBlock` and
`SulfurSpikeBlock`, `BrushableBlock` (suspicious sand and gravel), with
`FallingBlockEntity.fall` for the way they turn into falling blocks.

* **Scaffolding** keeps its distance from a supported column in its state. A shape update or
  its placement schedules a tick one game tick later; on that tick it computes the distance
  again (`getDistance`). At distance 7 it has no support: it breaks if its state did not say 7
  yet, and falls as a falling block if it did. A scaffolding that lands is put back with the
  state it fell with and corrects it one tick later.
* A **speleothem** (pointed dripstone, sulfur spike) points up (a stalagmite) or down (a
  stalactite). A shape update from above or below either gives it its thickness again
  (`calculateSpeleothemThickness`), or, if it comes from its base and the base no longer holds
  it, schedules a tick: one tick later a stalagmite breaks, so a column breaks from the bottom
  up one segment per tick; two ticks later a stalactite falls, and with it the whole column
  below it down to the tip, each segment as a falling block of its own. The tip is set to hurt
  entities.
* **Suspicious sand and gravel** fall like sand, two ticks after a shape update, but the
  falling block is set to vanish when it lands (`FallingBlockEntity.disableDrop`).

A waterlogged scaffolding or speleothem schedules the tick of its water on every shape update
(`Level.scheduleFluidTick`), before anything else, as the game does.

On a random tick a stalactite grows (`SpeleothemBlock.randomTick`): one that hangs from a
dripstone block with a water source above it (a sulfur spike: from a block of sulfur) draws
whether its tip gets longer or the stalagmite below it does, up to ten blocks down, and two
tips that meet merge. A pointed dripstone under water, mud or lava also passes the fluid on
(`PointedDripstoneBlock.maybeTransferFluid`): mud dries to clay, and a cauldron below the tip
gets a scheduled tick, in which it takes one level of water or becomes a lava cauldron
(`AbstractCauldronBlock.tick`, here `cauldronTick`). The draws come from the level's random
number generator in the order of the game.

## What is left out

* An entity in the top eighth of mud that a stalactite dries to clay is lifted by the game
  (`Block.pushEntitiesUp`); here that sets `Level.overflow`.
* The shift of a pointed dripstone within its cell (`BlockState.getOffset`) where a drop looks
  for its way to a cauldron (`canDripThrough`): the collision shape of the block state is
  used.
* A trident that hits a speleothem breaks it (`SpeleothemBlock.onProjectileHit`). Tridents are
  not modelled: a trident that hits one sets `Level.overflow`.
* What a stalagmite does to an entity that falls on it (`PointedDripstoneBlock.fallOn`) and
  what a falling stalactite does to the living entities it lands on: `Redstone.Entity.Physics`
  and `Redstone.Entity.FallingBlock` set `Level.overflow` there.
* The collision shape of scaffolding, which depends on the entity that asks:
  `Redstone.Entity.Physics` sets `Level.overflow` when an entity comes next to scaffolding. So
  a scaffolding that falls past another one is not followed: `scaffolding-bridge-built`,
  `scaffolding-falls-beside-column` and `scaffolding-stack-falls` wait in
  `tests/pending/scenarios/falling-structure` for that. (The shape of a speleothem, shifted by
  its position, and that of a block a piston is moving are modelled there.)
* A suspicious block that breaks on landing announces it (`BrushableBlock.onBrokenAfterFall`,
  in `Redstone.Entity.FallingBlock`). `Redstone.Component.Sculk` hears a game event at the
  centre of a block and without the UUID of its entity, where the game takes the centre of the
  falling block: `suspicious-lands-by-sensor` waits in `tests/pending` for that.
* Brushing. The brush is an item used by a player, so the block entity of a suspicious block
  never counts a brush, and `BrushableBlockEntity.checkReset`, which the tick of the block
  calls first, has nothing to take back. The loot of the block entity is not kept.
* Placement (`getStateForPlacement`), climbing and sneaking through scaffolding, and
  particles.
-/

@[expose] public section

namespace Redstone.Component.FallingStructure

open Entity.FallingBlock (isFree)

/-! ### Falling -/

/-- `FallingBlockEntity.fall(level, pos, state)`: the block at `p` is replaced by the fluid it
holds, and a falling block entity with the state, without its water, is added. `g` is what the
caller does to the entity it gets back (`disableDrop`, `setHurtsEntities`). The game creates
the entity before it removes the block and adds it afterwards; the model numbers entities when
they are added. -/
def fall (state : Block) (p : Pos) (g : Entities.FallingBlock → Entities.FallingBlock := id) :
    M Unit := do
  let pos : Vec3 := ⟨Phys.ofInt p.x + 0.5, Phys.ofInt p.y, Phys.ofInt p.z + 0.5⟩
  discard <| Level.setBlock p state.fluidBlock
  let entry := ((← get).gameTime, 0)
  let data : Entities.FallingBlock :=
    g { blockState := state.clearWaterlogged, phys := { sectionEntry := entry } }
  discard <| Level.addEntity ⟨pos, .zero, false⟩ (.fallingBlock data)

/-- `Fluids.WATER.getTickDelay(level)`. -/
def waterTickDelay : ℕ := 5

/-! ### Scaffolding -/

/-- `ScaffoldingBlock.STABILITY_MAX_DISTANCE`. -/
def stabilityMaxDistance : ℕ := 7

/-- The distance of the scaffolding at `p`, if there is one. -/
def scaffoldingDistance? (l : Level) (p : Pos) : Option ℕ :=
  match l.blockAt p with
  | .scaffolding s => some s.distance.val
  | _ => none

/-- `ScaffoldingBlock.getDistance(level, pos)`: 0 on a sturdy top face; otherwise the distance
of the scaffolding below, or one more than the least distance of the scaffolding at the four
sides, and at most 7. The game stops looking at the sides when it has reached 1, which is the
least a side can give. -/
def getDistance (l : Level) (p : Pos) : ℕ :=
  let q := p.step .down
  let fromBelow : Option ℕ :=
    match scaffoldingDistance? l q with
    | some d => some d
    | none => if (l.supportAttrs q).isFaceSturdy .up then none else some stabilityMaxDistance
  match fromBelow with
  | none => 0
  | some d =>
    Direction.horizontals.foldl
      (fun distance dir =>
        match scaffoldingDistance? l (p.step dir) with
        | some side => min distance (side + 1)
        | none => distance)
      d

/-- `ScaffoldingBlock.isBottom(level, pos, distance)`: the scaffolding is not on the ground and
has no scaffolding below it. -/
def isBottom (l : Level) (p : Pos) (distance : ℕ) : Bool :=
  distance > 0 && (scaffoldingDistance? l (p.step .down)).isNone

/-- The state of a scaffolding with the distance and the flag `bottom` computed again. -/
def scaffoldingState (s : Blocks.Scaffolding) (l : Level) (p : Pos) : Blocks.Scaffolding :=
  let distance := getDistance l p
  { s with
    distance := ⟨min distance stabilityMaxDistance, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    bottom := isBottom l p distance }

/-- `ScaffoldingBlock.tick`: the scaffolding takes its distance. At distance 7 it falls if it
was at 7 before, and breaks if it was not. -/
def scaffoldingTick (s : Blocks.Scaffolding) (p : Pos) : M Unit := do
  let newState := scaffoldingState s (← get) p
  if newState.distance.val = stabilityMaxDistance then
    if s.distance.val = stabilityMaxDistance then fall (.scaffolding newState) p
    else discard <| Level.destroyBlock p true
  else if s ≠ newState then discard <| Level.setBlock p (.scaffolding newState)

/-- The behaviour of scaffolding. -/
def scaffolding (s : Blocks.Scaffolding) : Behaviour :=
  { Behaviour.inert (.scaffolding s) with
    canSurvive := fun l p => getDistance l p < stabilityMaxDistance
    onPlace := fun p _ _ => Level.scheduleTick p .scaffolding 1
    updateShape := fun p _ _ _ => do
      if s.waterlogged then Level.scheduleFluidTick p .water waterTickDelay
      Level.scheduleTick p .scaffolding 1
      return .scaffolding s
    tick := scaffoldingTick s }

/-! ### Speleothems -/

/-- A block state of `SpeleothemBlock`: a pointed dripstone, or a sulfur spike if `sulfur`. -/
structure Speleothem where
  /-- The block is a sulfur spike, not a pointed dripstone. -/
  sulfur : Bool
  /-- `THICKNESS`. -/
  thickness : SpeleothemThickness
  /-- `TIP_DIRECTION`. -/
  tipDirection : DirectionUpDown
  /-- `WATERLOGGED`. -/
  waterlogged : Bool
  deriving DecidableEq, Repr

namespace Speleothem

/-- The block state as a speleothem, if it is in the tag `minecraft:speleothems` (pointed
dripstone and sulfur spike). -/
def of? : Block → Option Speleothem
  | .pointedDripstone s => some ⟨false, s.thickness, s.vertical_direction, s.waterlogged⟩
  | .sulfurSpike s => some ⟨true, s.thickness, s.vertical_direction, s.waterlogged⟩
  | _ => none

/-- The block state of the speleothem. -/
def toBlock (s : Speleothem) : Block :=
  if s.sulfur then .sulfurSpike ⟨s.thickness, s.tipDirection, s.waterlogged⟩
  else .pointedDripstone ⟨s.thickness, s.tipDirection, s.waterlogged⟩

/-- The block of the speleothem. -/
def blockId (s : Speleothem) : BlockId := if s.sulfur then .sulfur_spike else .pointed_dripstone

/-- The direction the speleothem points in. -/
def tip (s : Speleothem) : Direction := s.tipDirection.toDirection

/-- `isTip(state, includeMergedTip)`. -/
def isTip (s : Speleothem) (includeMergedTip : Bool) : Bool :=
  s.thickness = .tip || (includeMergedTip && s.thickness = .tip_merge)

end Speleothem

/-- `SpeleothemBlock.isSpeleothemWithDirection(state, tipDirection)`: the block is a speleothem
of either kind that points in the direction. -/
def isSpeleothemWithDirection (b : Block) (tipDirection : Direction) : Bool :=
  match Speleothem.of? b with
  | some s => s.tip = tipDirection
  | none => false

/-- `isSpeleothemWithDirection(state, tipDirection) && state.is(this)`: the block is a
speleothem of the same kind as `self` that points in the direction. -/
def isOwnWithDirection (self : Speleothem) (b : Block) (tipDirection : Direction) : Bool :=
  match Speleothem.of? b with
  | some s => s.tip = tipDirection && s.sulfur = self.sulfur
  | none => false

/-- `SpeleothemBlock.isValidSpeleothemPlacement(level, pos, tipDirection)`: behind the
speleothem is a sturdy face, or a speleothem of its kind that points the same way. -/
def isValidSpeleothemPlacement (self : Speleothem) (l : Level) (p : Pos)
    (tipDirection : Direction) : Bool :=
  let behindPos := p.step tipDirection.opposite
  (l.supportAttrs behindPos).isFaceSturdy tipDirection ||
    isOwnWithDirection self (l.blockAt behindPos) tipDirection

/-- `SpeleothemBlock.canSurvive`. -/
def speleothemCanSurvive (self : Speleothem) (l : Level) (p : Pos) : Bool :=
  isValidSpeleothemPlacement self l p self.tip

/-- `SpeleothemBlock.calculateSpeleothemThickness(level, pos, tipDirection, mergeOpposingTips)`:
the thickness follows from the block in front of the tip and the block behind the base. -/
def calculateSpeleothemThickness (self : Speleothem) (l : Level) (p : Pos)
    (mergeOpposingTips : Bool) : SpeleothemThickness :=
  let tipDirection := self.tip
  let baseDirection := tipDirection.opposite
  match Speleothem.of? (l.blockAt (p.step tipDirection)) with
  | none => .tip
  | some inFront =>
    if inFront.tip = baseDirection && inFront.sulfur = self.sulfur then
      if !mergeOpposingTips && inFront.thickness ≠ .tip_merge then .tip else .tip_merge
    else if inFront.tip ≠ tipDirection then .tip
    else if inFront.thickness = .tip || inFront.thickness = .tip_merge then .frustum
    else if !isSpeleothemWithDirection (l.blockAt (p.step baseDirection)) tipDirection then .base
    else .middle

/-- `SpeleothemBlock.DELAY_BEFORE_FALLING`. -/
def delayBeforeFalling : ℕ := 2

/-- `SpeleothemBlock.updateShape`. An update from the side changes nothing. A stalactite that
is about to fall stays as it is. A speleothem whose base no longer holds it schedules its tick.
Otherwise the speleothem takes its thickness. -/
def speleothemUpdateShape (self : Speleothem) (p : Pos) (directionToNeighbour : Direction) :
    M Block := do
  if self.waterlogged then Level.scheduleFluidTick p .water waterTickDelay
  if directionToNeighbour ≠ .up && directionToNeighbour ≠ .down then return self.toBlock
  let l ← get
  if self.tipDirection = .down && l.hasScheduledTick p self.blockId then return self.toBlock
  if directionToNeighbour = self.tip.opposite && !speleothemCanSurvive self l p then
    Level.scheduleTick p self.blockId (if self.tipDirection = .down then delayBeforeFalling else 1)
    return self.toBlock
  let mergeOpposingTips := self.thickness = .tip_merge
  return { self with
    thickness := calculateSpeleothemThickness self l p mergeOpposingTips }.toBlock

/-- `SpeleothemBlock.MAX_STALACTITE_HEIGHT_FOR_DAMAGE_CALCULATION`. -/
def maxStalactiteHeightForDamageCalculation : ℕ := 6

/-- `STALACTITE_MAX_DAMAGE`. -/
def stalactiteMaxDamage : ℤ := 40

/-- `SpeleothemBlock.spawnFallingStalactite(state, level, pos)`, from the segment `depth`
blocks below the one that was ticked: every stalactite segment from `p` down falls, down to
and including the first tip, which is set to hurt entities by the length of the column that
fell, counted as at least 6. `fuel` bounds the walk; the build height does. -/
def spawnFallingStalactite : ℕ → ℕ → Block → Pos → M Unit
  | 0, _, _, _ => pure ()
  | fuel + 1, depth, fallState, fallPos => do
    match Speleothem.of? fallState with
    | some s =>
      if s.tipDirection = .down then
        if s.isTip true then
          let size := max (1 + depth) maxStalactiteHeightForDamageCalculation
          fall fallState fallPos fun dt =>
            { dt with
              hurtEntities := true
              fallDamagePerDistance := (Float32.ofNat size).toBits.toNat
              fallDamageMax := stalactiteMaxDamage }
        else
          fall fallState fallPos
          let below := fallPos.step .down
          spawnFallingStalactite fuel (depth + 1) ((← get).blockAt below) below
    | none => pure ()

/-- `SpeleothemBlock.tick`: a stalagmite that lost its base breaks; anything else falls as a
stalactite does, which leaves a stalagmite alone. -/
def speleothemTick (self : Speleothem) (p : Pos) : M Unit := do
  if self.tipDirection = .up && !speleothemCanSurvive self (← get) p then
    discard <| Level.destroyBlock p true
  else spawnFallingStalactite (p.y + 65).toNat 0 self.toBlock p

/-! ### Speleothems: growth and dripping -/

open Growth

/-- `SpeleothemBlock.findBlockVertical(level, pos, axisDirection, pathPredicate,
targetPredicate, maxSteps)`, with `maxSteps - 1` for the first argument: the first block from
`p` in the direction `d`, `p` excluded, that is a target, if the blocks before it are on the
path and inside the build height. -/
def findBlockVertical (l : Level) (d : Direction) (path target : Block → Bool) :
    ℕ → Pos → Option Pos
  | 0, _ => none
  | steps + 1, p =>
    let q := p.step d
    let state := l.blockAt q
    if target state then some q
    else if !isInsideBuildHeight q || !path state then none
    else findBlockVertical l d path target steps q

/-- `SpeleothemBlock.isFreeHangingStalactite(state)`: the tip of a stalactite, not merged and
not waterlogged. -/
def isFreeHangingStalactite (b : Block) : Bool :=
  match Speleothem.of? b with
  | some s => s.tipDirection = .down && s.thickness = .tip && !s.waterlogged
  | none => false

/-- `SpeleothemBlock.isStalactiteStartPos(state, level, pos)`: a stalactite whose block above
is not of its kind. -/
def isStalactiteStartPos (self : Speleothem) (l : Level) (p : Pos) : Bool :=
  self.tipDirection = .down && (l.blockAt (p.step .up)).id != self.blockId

/-- `SpeleothemBlock.findTip(state, level, pos, maxSearchLength, includeMergedTip)`: the tip of
the column the speleothem `self` at `p` belongs to, at most `maxSearchLength - 1` blocks on. -/
def findTip (self : Speleothem) (l : Level) (p : Pos) (maxSearchLength : ℕ)
    (includeMergedTip : Bool) : Option Pos :=
  if self.isTip includeMergedTip then some p
  else
    findBlockVertical l self.tip
      (fun b => isOwnWithDirection self b self.tip)
      (fun b => match Speleothem.of? b with
        | some s => s.isTip includeMergedTip
        | none => false)
      (maxSearchLength - 1) p

/-- `SpeleothemBlock.isUnmergedTipWithDirection(state, tipDirection)`. -/
def isUnmergedTipWithDirection (self : Speleothem) (b : Block) (tipDirection : Direction) :
    Bool :=
  match Speleothem.of? b with
  | some s => s.isTip false && s.tip = tipDirection && s.sulfur = self.sulfur
  | none => false

/-- `SpeleothemBlock.canTipGrow(tipState, level, tipPos)`: in front of the tip is air, or a tip
of the same kind that points at it; no fluid. -/
def canTipGrow (self tip : Speleothem) (l : Level) (tipPos : Pos) : Bool :=
  let stateAtGrowPos := l.blockAt (tipPos.step tip.tip)
  stateAtGrowPos.fluidState.isEmpty &&
    (stateAtGrowPos.isAir || isUnmergedTipWithDirection self stateAtGrowPos tip.tip.opposite)

/-- `SpeleothemBlock.createSpeleothem(level, pos, direction, thickness)`: a speleothem of the
kind of `self`, waterlogged where there is a water source. -/
def createSpeleothem (self : Speleothem) (p : Pos) (direction : DirectionUpDown)
    (thickness : SpeleothemThickness) : M Unit := do
  let waterlogged := ((← get).fluidStateAt p).fluid == .water
  discard <| Level.setBlock p
    ({ self with tipDirection := direction, thickness, waterlogged } : Speleothem).toBlock

/-- `SpeleothemBlock.grow(level, growFromPos, growToDirection)`: where a tip of the kind points
back, the two tips merge (`createMergedTips`, the stalactite first); into air or a water block
a new tip grows. -/
def grow (self : Speleothem) (growFromPos : Pos) (growToDirection : DirectionUpDown) :
    M Unit := do
  let targetPos := growFromPos.step growToDirection.toDirection
  let existing := (← get).blockAt targetPos
  if isUnmergedTipWithDirection self existing growToDirection.toDirection.opposite then
    -- the tip at `targetPos` points against the direction of growth
    let (stalactitePos, stalagmitePos) :=
      if growToDirection = .down then (targetPos.step .up, targetPos)
      else (targetPos, targetPos.step .down)
    createSpeleothem self stalactitePos .down .tip_merge
    createSpeleothem self stalagmitePos .up .tip_merge
  else if existing.isAir || existing.is .water then
    createSpeleothem self targetPos growToDirection .tip

/-- `PointedDripstoneBlock.canDripThrough(level, pos, state)`: air, or a block that is not
solid for rendering, holds no fluid and whose collision shape leaves the column in the middle
of the cell free (4 by 4 sixteenths). The shape is that of the block state; the shift of a
pointed dripstone or of bamboo within its cell is not applied. -/
def canDripThrough (state : Block) : Bool :=
  if state.isAir then true
  else if state.attrs.solidRender then false
  else if !state.fluidState.isEmpty then false
  else
    !(FaceShape.ofIndex state.attrs.collision).boxes.any fun b =>
      b.minX < 10 / 16 && b.maxX > 6 / 16 && b.minZ < 10 / 16 && b.maxZ > 6 / 16 &&
        b.minY < b.maxY

/-- `SpeleothemBlock.growStalagmiteBelow(level, posAboveStalagmite)`: up to ten blocks below
the tip of the stalactite, a stalagmite tip that can grow grows, or a new one starts on a block
that carries it; a fluid ends the search, and so does, for pointed dripstone, a block that a
drop does not pass (`blocksStalagmiteScan`). -/
def growStalagmiteBelow (self : Speleothem) : ℕ → Pos → M Unit
  | 0, _ => pure ()
  | fuel + 1, posAbove => do
    let pos := posAbove.step .down
    let l ← get
    let state := l.blockAt pos
    if !state.fluidState.isEmpty then return
    match Speleothem.of? state with
    | some tip =>
      if isUnmergedTipWithDirection self state .up && canTipGrow self tip l pos then
        grow self pos .up
        return
    | none => pure ()
    if isValidSpeleothemPlacement self l pos .up &&
        !(l.fluidStateAt (pos.step .down)).fluid.isWater then
      grow self (pos.step .down) .up
      return
    if !self.sulfur && !canDripThrough state then return
    growStalagmiteBelow self fuel pos

/-- `getMaxGrowthLength()`: 7 for pointed dripstone, 2 for a sulfur spike. -/
def maxGrowthLength (self : Speleothem) : ℕ := if self.sulfur then 2 else 7

/-- `canGrow(level, pos)`: the stalactite hangs from the block its kind grows on (a dripstone
block, a block of sulfur); for pointed dripstone there has to be a water source above that
block as well. -/
def canGrow (self : Speleothem) (l : Level) (p : Pos) : Bool :=
  let above := l.blockAt (p.step .up)
  if self.sulfur then above.is .sulfur
  else above.is .dripstone_block && (l.fluidStateAt ((p.step .up).step .up)).fluid == .water

/-- `SpeleothemBlock.growStalactiteOrStalagmiteIfPossible`: the tip of the stalactite that
starts at `p` grows, or the stalagmite below it, one or the other by a draw. -/
def growStalactiteOrStalagmiteIfPossible (self : Speleothem) (p : Pos) : M Unit := do
  let l ← get
  if canGrow self l p then
    if let some tipPos := findTip self l p (maxGrowthLength self) false then
      let tipState := l.blockAt tipPos
      if let some tip := Speleothem.of? tipState then
        if isFreeHangingStalactite tipState && canTipGrow self tip l tipPos then
          if ← nextBoolean then grow self tipPos .down
          else growStalagmiteBelow self 10 tipPos

/-- `random.nextFloat() < 0.011377778F`: the bound for the numerator of the draw. -/
def growthBound : ℕ := 190888

/-- `SpeleothemBlock.randomTick`. -/
def speleothemRandomTick (self : Speleothem) (p : Pos) : M Unit := do
  if (← nextFloat) < growthBound then
    if isStalactiteStartPos self (← get) p then growStalactiteOrStalagmiteIfPossible self p

/-- What `PointedDripstoneBlock.getFluidAboveStalactite` finds: the position above the block the
stalactite hangs from, the fluid there (water for mud), and the block. -/
structure FluidInfo where
  pos : Pos
  fluid : Fluid
  sourceState : Block

/-- `PointedDripstoneBlock.getFluidAboveStalactite(level, stalactitePos, stalactiteState)`: from
a segment of a stalactite up to the block it hangs from (`findRootBlock`, at most ten blocks
up), and the fluid of the block above that one. Mud counts as water (water does not evaporate
in the overworld). -/
def getFluidAboveStalactite (l : Level) (p : Pos) : Option FluidInfo :=
  match Speleothem.of? (l.blockAt p) with
  | some s =>
    if s.tipDirection = .down then
      (findBlockVertical l .up (fun b => isOwnWithDirection s b .down)
          (fun b => b.id != s.blockId) 10 p).map fun rootPos =>
        let abovePos := rootPos.step .up
        let aboveState := l.blockAt abovePos
        ⟨abovePos, if aboveState.is .mud then .water else aboveState.fluidState.fluid, aboveState⟩
    else none
  | none => none

/-- `canReceiveStalactiteDrip(fluid)` of the cauldrons: an empty cauldron takes water and lava,
a water cauldron takes water (also when it is full), the others nothing. -/
def canReceiveStalactiteDrip (cauldron : Block) (fluid : Fluid) : Bool :=
  match cauldron with
  | .plain .cauldron => true
  | .layeredCauldron .water_cauldron _ => fluid == .water
  | _ => false

/-- The top sixteenths of the cell `p` by which clay is higher than mud. -/
def mudRaisedBox (p : Pos) : AABB := (⟨0.0, 0.875, 0.0, 1.0, 1.0, 1.0⟩ : AABB).atBlock p

/-- `0.17578125F` and `0.05859375F`, the chances that a stalactite passes on water and lava, as
bounds for the numerator of `random.nextFloat()`: the draw is below the chance when the
numerator is below the bound. -/
def waterTransferBound : ℕ := 2949120

@[inherit_doc waterTransferBound]
def lavaTransferBound : ℕ := 983040

/-- `PointedDripstoneBlock.maybeTransferFluid(state, level, pos, randomValue)` for the draw
`randomValue` (a numerator over `2 ^ 24`): a stalactite under water, mud or lava passes the
fluid on with the chance of the fluid. Mud above it dries to clay; otherwise a cauldron that
takes the fluid, up to ten blocks below the tip with nothing in the way, gets a scheduled tick
after the time the drop falls. -/
def maybeTransferFluid (self : Speleothem) (p : Pos) (randomValue : ℕ) : M Unit := do
  -- `!(randomValue > 0.17578125F) || !(randomValue > 0.05859375F)`
  if randomValue > waterTransferBound then return
  let l ← get
  if !isStalactiteStartPos self l p then return
  let some info := getFluidAboveStalactite l p | return
  let transferBound? : Option ℕ :=
    if info.fluid == .water then some waterTransferBound
    else if info.fluid == .lava then some lavaTransferBound
    else none
  let some transferBound := transferBound? | return
  if randomValue ≥ transferBound then return
  let some tipPos := findTip self l p 11 false | return
  if info.sourceState.is .mud && info.fluid == .water then
    let newState : Block := .plain .clay
    discard <| Level.setBlock info.pos newState
    -- `Block.pushEntitiesUp(mud, clay, level, pos)`
    let touched := (← get).entities.any fun e =>
      match Entity.Still.boundingBox? e with
      | some box => box.intersects (mudRaisedBox info.pos)
      | none => true
    if touched then Level.setOverflow
    Level.gameEvent "minecraft:block_change" info.pos { affectedState := some newState }
  else
    let cauldron := findBlockVertical l .down canDripThrough
      (fun b => canReceiveStalactiteDrip b info.fluid) 10 tipPos
    if let some cauldronPos := cauldron then
      let fallDistance := (tipPos.y - cauldronPos.y).toNat
      Level.scheduleTick cauldronPos (l.blockAt cauldronPos).id (50 + fallDistance)

/-- `PointedDripstoneBlock.randomTick`: one draw for the fluid the stalactite passes on, then
the growth of every speleothem. A sulfur spike only grows. -/
def randomTick (self : Speleothem) (p : Pos) : M Unit := do
  if !self.sulfur then maybeTransferFluid self p (← nextFloat)
  speleothemRandomTick self p

/-- `AbstractCauldronBlock.tick` for the cauldron `self` at `p`, the tick a stalactite schedules
(`maybeTransferFluid`): the free tip of a stalactite up to ten blocks above, with nothing in the
way, under water, mud or lava, fills the cauldron by one step (`receiveStalactiteDrip`). An
empty cauldron becomes a water cauldron of level 1 or a lava cauldron, a water cauldron that is
not full rises by one level. -/
def cauldronTick (self : Block) (p : Pos) : M Unit := do
  let l ← get
  let some stalactitePos := findBlockVertical l .up canDripThrough isFreeHangingStalactite 10 p
    | return
  -- `getCauldronFillFluidType`
  let some info := getFluidAboveStalactite l stalactitePos | return
  let fluid := info.fluid
  if !(fluid == .water || fluid == .lava) then return
  if !canReceiveStalactiteDrip self fluid then return
  let newState : Option Block :=
    match self with
    | .plain .cauldron =>
      if fluid == .water then some (Block.default .water_cauldron) else some (.plain .lava_cauldron)
    | .layeredCauldron id s =>
      (IntRange.ofNat? 1 3 (s.level.val + 1)).map fun level => .layeredCauldron id ⟨level⟩
    | _ => none
  if let some newState := newState then
    discard <| Level.setBlock p newState
    Level.gameEvent "minecraft:block_change" p { affectedState := some newState }

/-- The behaviour of a pointed dripstone or a sulfur spike. -/
def speleothem (self : Speleothem) : Behaviour :=
  { Behaviour.inert self.toBlock with
    canSurvive := speleothemCanSurvive self
    updateShape := fun p d _ _ => speleothemUpdateShape self p d
    tick := speleothemTick self
    randomTick := randomTick self
    onProjectileHit := fun _ _ _ i => do
      -- a trident that is fast enough breaks the block; tridents are not modelled
      match (← get).entity? i with
      | some ⟨_, _, .projectile "minecraft:trident" _⟩ => Level.setOverflow
      | _ => pure () }

/-! ### Suspicious sand and gravel -/

/-- `BrushableBlock.TICK_DELAY`. -/
def brushableTickDelay : ℕ := 2

/-- `BrushableBlock.tick`: the block falls if the block below is free, as a falling block that
vanishes when it lands. The block entity has no brush to take back (`checkReset`). -/
def brushableTick (self : Block) (p : Pos) : M Unit := do
  if isFree ((← get).blockAt (p.step .down)) && p.y ≥ -64 then
    fall self p fun dt => { dt with cancelDrop := true }

/-- The behaviour of suspicious sand and suspicious gravel. -/
def brushable (self : Block) : Behaviour :=
  { Behaviour.inert self with
    onPlace := fun p _ _ => Level.scheduleTick p self.id brushableTickDelay
    updateShape := fun p _ _ _ => do
      Level.scheduleTick p self.id brushableTickDelay
      return self
    tick := brushableTick self }

/-! ### The behaviours -/

/-- The behaviour of scaffolding, of a speleothem, of a suspicious block. -/
def behaviour (self : Block) : Behaviour :=
  match self with
  | .scaffolding s => scaffolding s
  | .brushable _ _ => brushable self
  | _ =>
    match Speleothem.of? self with
    | some s => speleothem s
    | none => .inert self

end Redstone.Component.FallingStructure
