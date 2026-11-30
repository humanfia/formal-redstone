module

public import Redstone.Mechanics.Tick
public import Redstone.World.Light
public import Redstone.Block.FaceShape
public import Redstone.Block.Generated.Tags
public import Redstone.Component.Growth

/-!
# Blocks that need support: carpets, snow layers, torches, plants, beds

Java classes: `CarpetBlock` (with `WoolCarpetBlock`), `SnowLayerBlock`, `TorchBlock` and
`WallTorchBlock` (with `BaseTorchBlock`; the redstone torches are in
`Redstone.Component.Torch`), `VegetationBlock` with
its subclasses `TallGrassBlock`, `BushBlock`, `FireflyBushBlock`, `FlowerBlock`,
`WitherRoseBlock`, `EyeblossomBlock`, `FlowerBedBlock`, `SaplingBlock`, `SweetBerryBushBlock`,
`DryVegetationBlock` (`ShortDryGrassBlock`, `TallDryGrassBlock`), `AzaleaBlock`,
`NetherFungusBlock`, `NetherRootsBlock`, `NetherSproutsBlock`, `NetherWartBlock`, `StemBlock`,
`AttachedStemBlock`, `CactusFlowerBlock`, `LilyPadBlock`, `SeagrassBlock`, `SeaPickleBlock`,
`LeafLitterBlock`, `MangrovePropaguleBlock`, `CropBlock` (`CarrotBlock`, `PotatoBlock`,
`BeetrootBlock`, `TorchflowerCropBlock`), `MushroomBlock`, `DoublePlantBlock` (`TallFlowerBlock`,
`TallSeagrassBlock`, `SmallDripleafBlock`, `PitcherCropBlock`), and `AbstractBedBlock`
(`BedBlock`, `StrawBedBlock`).

These blocks stay only where `canSurvive` holds: a carpet on anything but air, a snow layer on
a block whose top is full, a torch on a block that supports the centre of its top or on a
sturdy wall, a plant on the blocks its tag names. A shape update makes them check
again, and a block that cannot stay becomes air (`updateShape`), which breaks it
(`Block.updateOrDestroy`). The two halves of a double plant and of a bed go together.

## Growth

The plants grow on random ticks, with draws from the level's random number generator in the
order of the game:

* A crop (`CropBlock.randomTick`; beetroots and the torchflower crop on two random ticks in
  three) grows by one age where the light is 9 or more, with one chance in
  `⌊25 / speed⌋ + 1`, where the speed counts the farmland around it, wet or dry, and is halved
  by crops of its kind beside it (`getGrowthSpeed`). A stem grows the same way and, full-grown,
  puts its fruit on a free side and attaches to it (`StemBlock.randomTick`). The lower half of
  a pitcher crop grows without asking for light and puts its upper half above from age 3.
* A sweet berry bush, nether wart, a hanging mangrove propagule and a sapling of stage 0 take
  their next age or stage.
* A mushroom spreads to a place nearby where it can stand, unless five of its kind are close
  (`MushroomBlock.randomTick`).

Bone meal (`BonemealableBlock`, through `growCrop`) makes crops, stems, pitcher crops, sweet
berry bushes and hanging propagules older, turns short grass, a fern and seagrass into their
tall forms and short dry grass into tall dry grass, adds a flower to a flower bed and drops a
tall flower or a full flower bed as an item. A player applies it with `useItemOn`
(`Growth.withBoneMeal`), a dispenser through `Redstone.Component.BoneMeal`.

## Light

Three kinds of plants also ask for light (`getRawBrightness(pos, 0)`, here
`Level.rawBrightness`): a crop (wheat, carrots, potatoes, beetroots, torchflower crop) and the
lower half of a pitcher crop need 8 or more, and a mushroom needs less than 13 unless it stands
on mycelium, podzol or nylium (the tag `overrides_mushroom_light_requirement`).

## What is not modelled

* What a ravager does to crops (`CropBlock.entityInside`).
* What grows from world generation: a sapling or a standing mangrove propagule of stage 1
  that would grow a tree (on a random tick or with bone meal), a mushroom, an azalea or a
  nether fungus that bone meal would turn into its huge form. `Level.overflow`. Bone meal on a
  sapling sets it in any case (`TreeGrower.canGrow`).
* Bone meal on a bush, a firefly bush and tall dry grass, which spread to a side taken from a
  shuffled list, on a sea pickle and on a small dripleaf: `Level.overflow`.
* Every other use of an item (`ItemStack.useOn`), and what the plants do to entities inside
  them (`entityInside`: sweet berry bushes, wither roses, lily pads under boats, eyeblossoms).
* `EyeblossomBlock.tick` and `randomTick`, which open and close an eyeblossom with the time of
  day: the random tick sets `Level.overflow`.
* Picking sweet berries (`SweetBerryBushBlock.useWithoutItem` at age 2 and 3) and using a bed
  (`AbstractBedBlock.useWithoutItem`: sleeping, the explosion outside the overworld) set
  `Level.overflow`.
* Collision shapes that come from a block entity (a moving piston, a shulker box), where a
  snow layer or a sea pickle reads the shape of the block below: the shape of the block state
  is used.
* Placement (`getStateForPlacement`), and `playerWillDestroy`: players do not break blocks.
* Drops. A block that breaks drops nothing, and `Level.dropResources` only advances the
  level's random generator by the stacks of its loot. Where the loot is a matter of chance
  (short grass, ferns, dead bushes, stems, ripe crops and berry bushes) the number of stacks
  comes from the loot table's own random sequence (`Level.lootSequences`). The upper or lower
  half of tall grass and of a large fern still sets `Level.overflow`: its loot table reads the
  other half of the plant.
-/

@[expose] public section

namespace Redstone.Component.Supported

/-! ### Fluids -/

/-- `getFluidState().isSourceOfType(Fluids.WATER)`: the block holds a water source. This is
also `getFluidState().is(FluidTags.SUPPORTS_LILY_PAD)`, a fluid tag that holds `minecraft:water`
and not `minecraft:flowing_water`. -/
def isWaterSource (b : Block) : Bool := b.attrs.fluid == "minecraft:water[level=0]"

/-- `getFluidState().is(FluidTags.WATER) && getFluidState().isFull()`: the block holds water
of amount 8, that is a source or falling water. -/
def isFullWater (b : Block) : Bool :=
  b.attrs.fluid == "minecraft:water[level=0]" || b.attrs.fluid == "minecraft:water[level=8]"

/-! ### What plants grow on -/

/-- The half of a block of class `DoublePlantBlock`. -/
def doubleHalf? : Block → Option DoubleBlockHalf
  | .doublePlant _ s => some s.half
  | .tallFlower _ s => some s.half
  | .tallSeagrass s => some s.half
  | .smallDripleaf s => some s.half
  | .pitcherCrop s => some s.half
  | _ => none

/-- `mayPlaceOn(state, level, pos)` of the plant `self`: the block at `q` is one the plant
grows on. -/
def mayPlaceOn (self : Block) (l : Level) (q : Pos) : Bool :=
  let below := l.blockAt q
  let sturdy := (l.supportAttrs q).isFaceSturdy .up
  match self with
  | .plain .brown_mushroom | .plain .red_mushroom => below.attrs.solidRender
  | .plain id =>
    match id with
    | .dead_bush | .short_dry_grass | .tall_dry_grass => BlockTag.supports_dry_vegetation below.id
    | .wither_rose => BlockTag.supports_wither_rose below.id
    | .azalea | .flowering_azalea => BlockTag.supports_azalea below.id
    | .warped_fungus => BlockTag.supports_warped_fungus below.id
    | .crimson_fungus => BlockTag.supports_crimson_fungus below.id
    | .warped_roots => BlockTag.supports_warped_roots below.id
    | .crimson_roots => BlockTag.supports_crimson_roots below.id
    | .nether_sprouts => BlockTag.supports_nether_sprouts below.id
    | .cactus_flower =>
      BlockTag.support_override_cactus_flower below.id ||
        (l.supportAttrs q).isFaceSturdyCenter .up
    | .lily_pad =>
      (isWaterSource below || BlockTag.supports_lily_pad below.id) &&
        (l.blockAt (q.step .up)).attrs.fluid == ""
    | .seagrass => sturdy && !BlockTag.cannot_support_seagrass below.id
    | _ => BlockTag.supports_vegetation below.id
  | .crop _ | .carrot _ | .potato _ | .beetroot _ | .torchflowerCrop _ | .pitcherCrop _ =>
    BlockTag.supports_crops below.id
  | .netherWart _ => BlockTag.supports_nether_wart below.id
  | .stem .pumpkin_stem _ | .attachedStem .attached_pumpkin_stem _ =>
    BlockTag.supports_pumpkin_stem below.id
  | .stem .melon_stem _ | .attachedStem .attached_melon_stem _ =>
    BlockTag.supports_melon_stem below.id
  | .mangrovePropagule _ => BlockTag.supports_mangrove_propagule below.id
  | .tallSeagrass _ => sturdy && !BlockTag.cannot_support_seagrass below.id
  | .smallDripleaf _ =>
    BlockTag.supports_small_dripleaf below.id ||
      isWaterSource (l.blockAt (q.step .up)) && BlockTag.supports_vegetation below.id
  | .seaPickle _ =>
    !((FaceShape.ofIndex below.attrs.collision).faceShape .up).isEmpty || sturdy
  | _ => BlockTag.supports_vegetation below.id

/-! ### Survival -/

/-- `SnowLayerBlock.canSurvive`: the block below is not one that never holds snow, and it is
one that always does, or the top of its collision shape is full, or it is a full snow layer. -/
def snowCanSurvive (l : Level) (p : Pos) : Bool :=
  let below := l.blockAt (p.step .down)
  if BlockTag.cannot_support_snow_layer below.id then false
  else if BlockTag.support_override_snow_layer below.id then true
  else
    (FaceShape.ofIndex below.attrs.collision).isFaceFull .up ||
      match below with
      | .snowLayer s => s.layers.val == 8
      | _ => false

/-- `CropBlock.hasSufficientLight(level, pos)`. -/
def hasSufficientLight (l : Level) (p : Pos) : Bool := 8 ≤ l.rawBrightness p

/-- `canSurvive(state, level, pos)` of the block `self` of this component at `p`. A torch needs
the block below to support the centre of its top face (`Block.canSupportCenter`), a wall torch
a sturdy face behind it (`WallTorchBlock.canSurvive`). A crop and the lower half of a pitcher
crop need light (`CropBlock.canSurvive`, `PitcherCropBlock.canSurvive`), a mushroom the lack of
it or a block that makes up for it (`MushroomBlock.canSurvive`). -/
def canSurvive (self : Block) (l : Level) (p : Pos) : Bool :=
  let q := p.step .down
  let below := l.blockAt q
  match self with
  | .crop _ | .carrot _ | .potato _ | .beetroot _ | .torchflowerCrop _ =>
    hasSufficientLight l p && mayPlaceOn self l q
  | .plain .brown_mushroom | .plain .red_mushroom =>
    BlockTag.overrides_mushroom_light_requirement below.id ||
      (l.rawBrightness p < 13 && mayPlaceOn self l q)
  | .pitcherCrop s =>
    match s.half with
    | .lower => hasSufficientLight l p && mayPlaceOn self l q
    | .upper => below.id == self.id && doubleHalf? below == some .lower
  | .snowLayer _ => snowCanSurvive l p
  | .plain .torch | .plain .soul_torch | .plain .copper_torch =>
    (l.supportAttrs q).isFaceSturdyCenter .up
  | .wallTorch _ s =>
    let d := s.facing.toDirection
    (l.supportAttrs (p.step d.opposite)).isFaceSturdy d
  | .leafLitter _ => (l.supportAttrs q).isFaceSturdy .up
  | .mangrovePropagule s =>
    if s.hanging then BlockTag.supports_hanging_mangrove_propagule (l.blockAt (p.step .up)).id
    else mayPlaceOn self l q
  | _ =>
    if BlockClass.carpetBlock self.id then !below.isAir
    else
      match doubleHalf? self with
      | some .upper => below.id == self.id && doubleHalf? below == some .lower
      | some .lower =>
        mayPlaceOn self l q && (!self.is .tall_seagrass || isFullWater (l.blockAt p))
      | none => mayPlaceOn self l q

/-! ### Shape updates -/

/-- `updateShape` of `CarpetBlock`, `SnowLayerBlock`, `VegetationBlock`, `SeaPickleBlock` and
`MangrovePropaguleBlock`: a block that cannot stay becomes air. A waterlogged sea pickle that
stays asks for a tick of its water, and so does seagrass, which always holds water
(`SeagrassBlock.updateShape`); a waterlogged propagule does so in any case. -/
def updateShape (self : Block) (p : Pos) : M Block := do
  let logged := self.waterlogged? = some true
  if logged && self.is .mangrove_propagule then
    Level.scheduleFluidTick p .water Fluid.water.tickDelay
  if canSurvive self (← get) p then
    if (logged && self.is .sea_pickle) || self.is .seagrass then
      Level.scheduleFluidTick p .water Fluid.water.tickDelay
    return self
  else return .AIR

/-- `BaseTorchBlock.updateShape` and `WallTorchBlock.updateShape`: the torch checks its support
only when the update comes from the block it is attached to, in direction `attachment`. -/
def torchUpdateShape (self : Block) (attachment : Direction) (p : Pos) (d : Direction) :
    M Block := do
  if d = attachment then updateShape self p else return self

/-- `DoublePlantBlock.updateShape`: a half whose other half, above or below it, is gone
becomes air; otherwise the plant stays if it can. -/
def doubleUpdateShape (self : Block) (half : DoubleBlockHalf) (p : Pos) (d : Direction)
    (neighbour : Block) : M Block := do
  if d.axis ≠ .y || (half == .lower) != (d == .up) ||
      (neighbour.id == self.id && doubleHalf? neighbour != some half) then
    updateShape self p
  else return .AIR

/-- `AttachedStemBlock.updateShape`: a stem whose fruit is gone becomes a full-grown stem
that is not attached. -/
def attachedStemUpdateShape (id : Blocks.AttachedStem.Id) (s : Blocks.AttachedStem) (p : Pos)
    (d : Direction) (neighbour : Block) : M Block := do
  let (fruit, stem) : BlockId × Blocks.Stem.Id :=
    match id with
    | .attached_pumpkin_stem => (.pumpkin, .pumpkin_stem)
    | .attached_melon_stem => (.melon, .melon_stem)
  if !neighbour.is fruit && d = s.facing.toDirection then return .stem stem { age := 7 }
  else updateShape (.attachedStem id s) p

/-! ### Beds -/

/-- The properties of a bed of either class. -/
def bed? : Block → Option (HorizontalDirection × Bool × BedPart)
  | .bed _ s => some (s.facing, s.occupied, s.part)
  | .strawBed s => some (s.facing, s.occupied, s.part)
  | _ => none

/-- `AbstractBedBlock.getNeighbourDirection(part, facing)`: the direction from one half of a bed
to the other. The foot points at the head. -/
def bedNeighbourDirection (part : BedPart) (facing : HorizontalDirection) : Direction :=
  if part = .foot then facing.toDirection else facing.toDirection.opposite

/-- `AbstractBedBlock.updateShape`: a half whose other half is gone becomes air; otherwise it
takes `occupied` from the other half. `setOccupied` gives the state with that property. -/
def bedUpdateShape (self : Block) (facing : HorizontalDirection) (part : BedPart)
    (setOccupied : Bool → Block) (d : Direction) (neighbour : Block) : Block :=
  if d = bedNeighbourDirection part facing then
    match bed? neighbour with
    | some (_, occupied, part') =>
      if neighbour.id == self.id && part' ≠ part then setOccupied occupied else .AIR
    | none => .AIR
  else self

/-- `AbstractBedBlock.useWithoutItem`: with the other half missing nothing happens and the
action is consumed. Otherwise the player would sleep, which is not modelled. -/
def bedUse (self : Block) (facing : HorizontalDirection) (part : BedPart) (p : Pos) : M Bool := do
  let other ← Level.getBlock (p.step (bedNeighbourDirection part facing))
  match bed? other with
  | some (_, _, part') => if other.id == self.id && part' ≠ part then Level.setOverflow
  | none => pure ()
  return true

/-- The behaviour of a bed. -/
def bedBehaviour (self : Block) (facing : HorizontalDirection) (part : BedPart)
    (setOccupied : Bool → Block) : Behaviour :=
  { Behaviour.inert self with
    updateShape := fun _ d _ neighbour =>
      return bedUpdateShape self facing part setOccupied d neighbour
    useWithoutItem := fun p _ => bedUse self facing part p }

/-! ### Growth -/

open Growth

/-- `CropBlock.getGrowthSpeed(type, level, pos)`, in eighths. The game adds, in `float`, 1 for
the crop, then for each of the nine blocks below and around it 1 if it grows crops (farmland)
and 3 if it is wet farmland, a quarter of that for the eight blocks around; and it halves the
sum when the crop has its own kind on both axes beside it, or else on a diagonal. Every one of
these numbers is a multiple of an eighth, so the sum is exact. -/
def getGrowthSpeed (type : BlockId) (l : Level) (p : Pos) : ℕ :=
  let offsets : List ℤ := [-1, 0, 1]
  let speed := offsets.foldl (init := 8) fun speed xx =>
    offsets.foldl (init := speed) fun speed zz =>
      let b := l.blockAt ⟨p.x + xx, p.y - 1, p.z + zz⟩
      let blockSpeed :=
        if BlockTag.grows_crops b.id then
          match b with
          | .farmland s => if s.moisture.val > 0 then 3 else 1
          | _ => 1
        else 0
      speed + (if xx = 0 ∧ zz = 0 then 8 * blockSpeed else 2 * blockSpeed)
  let isType (q : Pos) : Bool := (l.blockAt q).id == type
  let north := p.step .north
  let south := p.step .south
  let west := p.step .west
  let east := p.step .east
  let horizontal := isType west || isType east
  let vertical := isType north || isType south
  if horizontal && vertical then speed / 2
  else if isType (west.step .north) || isType (east.step .north) || isType (east.step .south) ||
      isType (west.step .south) then speed / 2
  else speed

/-- `(int)(25.0F / growthSpeed) + 1` for a growth speed given in eighths: the bound of the draw
that decides whether a crop grows. The quotient `200 / speed` is at most 50 and, when it is not
whole, differs from a whole number by more than the rounding of a `float`, so the integer part
is that of the exact quotient. -/
def growthBound (speed : ℕ) : ℕ := 200 / speed + 1

/-- A block of `CropBlock`: its age, `getMaxAge()`, and `getStateForAge`. -/
structure CropKind where
  age : ℕ
  maxAge : ℕ
  withAge : ℕ → Block

/-- The crop a block is: wheat, carrots, potatoes, beetroots (four ages), and the torchflower
crop, which becomes a torchflower at age 2 (`TorchflowerCropBlock.getStateForAge`). -/
def crop? : Block → Option CropKind
  | .crop s => some ⟨s.age.val, 7, fun n => .crop ⟨finOr n s.age⟩⟩
  | .carrot s => some ⟨s.age.val, 7, fun n => .carrot ⟨finOr n s.age⟩⟩
  | .potato s => some ⟨s.age.val, 7, fun n => .potato ⟨finOr n s.age⟩⟩
  | .beetroot s => some ⟨s.age.val, 3, fun n => .beetroot ⟨finOr n s.age⟩⟩
  | .torchflowerCrop s =>
    some ⟨s.age.val, 2, fun n =>
      if n ≥ 2 then .plain .torchflower else .torchflowerCrop ⟨finOr n s.age⟩⟩
  | _ => none

/-- `CropBlock.randomTick`: where the light is 9 or more, a crop that is not ripe grows by one
age with a chance that its surroundings set. -/
def cropRandomTick (self : Block) (k : CropKind) (p : Pos) : M Unit := do
  if 9 ≤ (← get).rawBrightness p then
    if k.age < k.maxAge then
      let growthSpeed := getGrowthSpeed self.id (← get) p
      if (← nextInt (growthBound growthSpeed)) == 0 then
        discard <| Level.setBlock p (k.withAge (k.age + 1)) 2

/-- `randomTick` of a crop: `BeetrootBlock` and `TorchflowerCropBlock` skip one random tick in
three (`random.nextInt(3) != 0`). -/
def cropFamilyRandomTick (self : Block) (k : CropKind) (p : Pos) : M Unit := do
  match self with
  | .beetroot _ | .torchflowerCrop _ =>
    if (← nextInt 3) != 0 then cropRandomTick self k p
  | _ => cropRandomTick self k p

/-- Bone meal on a crop (`CropBlock.isValidBonemealTarget`, `growCrops`): a crop that is not
ripe grows by `getBonemealAgeIncrease`, which is 2 to 5, a third of that for beetroots, and 1
for the torchflower crop. -/
def cropBonemeal (self : Block) (k : CropKind) (p : Pos) : M Bool := do
  if k.age ≥ k.maxAge then return false
  let increase ←
    match self with
    | .beetroot _ => do pure ((← nextIntBetween 2 5) / 3)
    | .torchflowerCrop _ => pure 1
    | _ => nextIntBetween 2 5
  discard <| Level.setBlock p (k.withAge (min k.maxAge (k.age + increase))) 2
  return true

/-- The stem with the given age. -/
def stemWithAge (id : Blocks.Stem.Id) (s : Blocks.Stem) (age : ℕ) : Block :=
  .stem id ⟨finOr age s.age⟩

/-- `StemBlock.randomTick`: where the light is 9 or more and the chance of the crops allows it,
a stem grows by one age; a full-grown stem picks a side, and if there is air on that side over
a block that carries its fruit, it puts the fruit there and attaches itself to it. -/
def stemRandomTick (id : Blocks.Stem.Id) (s : Blocks.Stem) (p : Pos) : M Unit := do
  let self : Block := .stem id s
  if 9 ≤ (← get).rawBrightness p then
    let growthSpeed := getGrowthSpeed self.id (← get) p
    if (← nextInt (growthBound growthSpeed)) == 0 then
      if s.age.val < 7 then
        discard <| Level.setBlock p (stemWithAge id s (s.age.val + 1)) 2
      else
        let direction ← nextInt 4
        let (facing, d) : HorizontalDirection × Direction :=
          match direction with
          | 0 => (.north, .north)
          | 1 => (.east, .east)
          | 2 => (.south, .south)
          | _ => (.west, .west)
        let relative := p.step d
        let l ← get
        let (fruit, attached, supports) :
            BlockId × Blocks.AttachedStem.Id × (BlockId → Bool) :=
          match id with
          | .pumpkin_stem =>
            (.pumpkin, .attached_pumpkin_stem, BlockTag.supports_pumpkin_stem_fruit)
          | .melon_stem => (.melon, .attached_melon_stem, BlockTag.supports_melon_stem_fruit)
        if (l.blockAt relative).isAir && supports (l.blockAt (relative.step .down)).id then
          discard <| Level.setBlock relative (Block.default fruit)
          discard <| Level.setBlock p (.attachedStem attached ⟨facing⟩)

/-- Bone meal on a stem (`StemBlock.performBonemeal`): a stem that is not full-grown grows by 2
to 5 ages, and one that becomes full-grown gets a random tick at once. -/
def stemBonemeal (id : Blocks.Stem.Id) (s : Blocks.Stem) (p : Pos) : M Bool := do
  if s.age.val == 7 then return false
  let age := min 7 (s.age.val + (← nextIntBetween 2 5))
  let newState : Blocks.Stem := ⟨finOr age s.age⟩
  discard <| Level.setBlock p (.stem id newState) 2
  if age == 7 then stemRandomTick id newState p
  return true

/-- `PitcherCropBlock.canGrow(level, lowerPos, lowerState, newAge)`. -/
def pitcherCanGrow (l : Level) (lowerPos : Pos) (lower : Blocks.PitcherCrop) (newAge : ℕ) : Bool :=
  let above := lowerPos.step .up
  let aboveState := l.blockAt above
  lower.age.val < 4 && hasSufficientLight l lowerPos && isInsideBuildHeight above &&
    (newAge < 3 || aboveState.isAir || aboveState.is .pitcher_crop)

/-- `PitcherCropBlock.grow(level, lowerState, lowerPos, 1)`: the lower half takes the next age,
and from age 3 on the upper half is put above it. -/
def pitcherGrow (lower : Blocks.PitcherCrop) (lowerPos : Pos) : M Unit := do
  let updatedAge := min (lower.age.val + 1) 4
  if pitcherCanGrow (← get) lowerPos lower updatedAge then
    let newLower : Blocks.PitcherCrop := { lower with age := finOr updatedAge lower.age }
    discard <| Level.setBlock lowerPos (.pitcherCrop newLower) 2
    if updatedAge ≥ 3 then
      discard <| Level.setBlock (lowerPos.step .up) (.pitcherCrop { newLower with half := .upper })

/-- `PitcherCropBlock.randomTick`, which the game gives to a lower half that is not full-grown
(`isRandomlyTicking`). It does not ask for light before the draw. -/
def pitcherRandomTick (s : Blocks.PitcherCrop) (p : Pos) : M Unit := do
  let growthSpeed := getGrowthSpeed .pitcher_crop (← get) p
  if (← nextInt (growthBound growthSpeed)) == 0 then pitcherGrow s p

/-- Bone meal on either half of a pitcher crop: the lower half grows by one age if it can
(`getLowerHalf`, `isValidBonemealTarget`, `performBonemeal`). -/
def pitcherBonemeal (s : Blocks.PitcherCrop) (p : Pos) : M Bool := do
  let l ← get
  let lowerHalf : Option (Pos × Blocks.PitcherCrop) :=
    if s.half = .lower then some (p, s)
    else
      match l.blockAt (p.step .down) with
      | .pitcherCrop t => if t.half = .lower then some (p.step .down, t) else none
      | _ => none
  match lowerHalf with
  | none => return false
  | some (lowerPos, lower) =>
    if pitcherCanGrow l lowerPos lower (lower.age.val + 1) then
      pitcherGrow lower lowerPos
      return true
    else return false

/-- `MushroomBlock.canSpread`: at most four mushrooms of the kind within four blocks
horizontally and one vertically, the mushroom itself among them. -/
def mushroomCanSpread (self : Block) (l : Level) (p : Pos) : Bool :=
  let count := (List.range 9).foldl (init := 0) fun n dx =>
    (List.range 3).foldl (init := n) fun n dy =>
      (List.range 9).foldl (init := n) fun n dz =>
        if (l.blockAt ⟨p.x + dx - 4, p.y + dy - 1, p.z + dz - 4⟩).id == self.id then n + 1 else n
  count ≤ 4

/-- `pos.offset(random.nextInt(3) - 1, random.nextInt(2) - random.nextInt(2),
random.nextInt(3) - 1)`. -/
def mushroomOffset (p : Pos) : M Pos := do
  let dx ← nextInt 3
  let up ← nextInt 2
  let down ← nextInt 2
  let dz ← nextInt 3
  return ⟨p.x + dx - 1, p.y + up - down, p.z + dz - 1⟩

/-- `MushroomBlock.randomTick`: one time in 25, a mushroom that has few of its kind around it
walks up to four steps over places where it could stand, and puts a mushroom on the last place
it tries if that is free. -/
def mushroomRandomTick (self : Block) (p : Pos) : M Unit := do
  if (← nextInt 25) == 0 then
    if !mushroomCanSpread self (← get) p then return
    let free (l : Level) (q : Pos) : Bool := (l.blockAt q).isAir && canSurvive self l q
    let mut pos := p
    let mut offset ← mushroomOffset pos
    for _ in [0:4] do
      if free (← get) offset then pos := offset
      offset ← mushroomOffset pos
    if free (← get) offset then discard <| Level.setBlock offset self 2

/-- `SaplingBlock.advanceTree`: a sapling of stage 0 goes to stage 1; one of stage 1 would grow
a tree, which is world generation and not modelled. `next` is the state of stage 1. -/
def advanceTree (stage : Fin 2) (next : Block) (p : Pos) : M Unit := do
  if stage.val == 0 then discard <| Level.setBlock p next 260
  else Level.setOverflow

/-- `nextFloat() < 0.45` and `nextFloat() < 0.4`, where the game compares the `float` with a
`double`: the bounds for the numerator of the draw. -/
def saplingBonemealBound : ℕ := 7549748

@[inherit_doc saplingBonemealBound]
def mushroomBonemealBound : ℕ := 6710887

/-- `BoneMealItem.growCrop` for the block `self` of this component at `p`: whether the block is
a valid target of bone meal, having applied it if so. What bone meal would grow from world
generation (a tree, a huge mushroom or fungus), what spreads to a shuffled neighbour (bushes,
tall dry grass) and what the model does not follow (sea pickles, small dripleaf) sets
`Level.overflow`, where the block is a valid target. -/
def growCrop (self : Block) (p : Pos) : M Bool := do
  match self with
  | .stem id s => stemBonemeal id s p
  | .pitcherCrop s => pitcherBonemeal s p
  | .sweetBerryBush s =>
    if s.age.val < 3 then
      discard <| Level.setBlock p (.sweetBerryBush ⟨finOr (s.age.val + 1) s.age⟩) 2
      return true
    else return false
  | .sapling _ _ =>
    Level.setOverflow
    return true
  | .mangrovePropagule s =>
    if s.hanging then
      if s.age.val == 4 then return false
      discard <| Level.setBlock p
        (.mangrovePropagule { s with age := finOr (s.age.val + 1) s.age }) 2
      return true
    else
      -- `SaplingBlock.isBonemealSuccess`, then `advanceTree`
      if (← nextFloat) < saplingBonemealBound then
        advanceTree s.stage (.mangrovePropagule { s with stage := 1 }) p
      return true
  | .plain .brown_mushroom | .plain .red_mushroom =>
    if (← nextFloat) < mushroomBonemealBound then Level.setOverflow
    return true
  | .plain .short_grass | .plain .fern =>
    let grown : Blocks.DoublePlant.Id := if self.is .fern then .large_fern else .tall_grass
    let l ← get
    let above := p.step .up
    if canSurvive (.doublePlant grown ⟨.lower⟩) l p && (l.blockAt above).isAir &&
        isInsideBuildHeight above then
      -- `DoublePlantBlock.placeAt(level, state, pos, 2)`
      discard <| Level.setBlock p (.doublePlant grown ⟨.lower⟩) 2
      discard <| Level.setBlock above (.doublePlant grown ⟨.upper⟩) 2
      return true
    else return false
  | .plain .seagrass =>
    if ((← get).blockAt (p.step .up)).is .water then
      discard <| Level.setBlock p (.tallSeagrass ⟨.lower⟩) 2
      discard <| Level.setBlock (p.step .up) (.tallSeagrass ⟨.upper⟩) 2
      return true
    else return false
  | .plain .short_dry_grass =>
    discard <| Level.setBlock p (.plain .tall_dry_grass)
    return true
  | .tallFlower _ _ =>
    Level.popResource p self.id.name 1
    return true
  | .flowerBed id s =>
    match IntRange.ofNat? 1 4 (s.flower_amount.val + 1) with
    | some amount =>
      discard <| Level.setBlock p (.flowerBed id { s with flower_amount := amount }) 2
    | none => Level.popResource p self.id.name 1
    return true
  | .plain .bush | .plain .firefly_bush | .plain .tall_dry_grass =>
    -- `BonemealableBlock.hasSpreadableNeighbourPos`; the spreading takes a shuffled side
    let toPlace : Block := if self.is .tall_dry_grass then .plain .short_dry_grass else self
    let l ← get
    if Direction.horizontals.any fun d =>
        (l.blockAt (p.step d)).isAir && canSurvive toPlace l (p.step d) then
      Level.setOverflow
      return true
    else return false
  | .plain .azalea | .plain .flowering_azalea =>
    -- `AzaleaBlock.isValidBonemealTarget`; then a tree
    if ((← get).fluidStateAt (p.step .up)).isEmpty then
      Level.setOverflow
      return true
    else return false
  | .plain .warped_fungus | .plain .crimson_fungus =>
    -- `NetherFungusBlock.isValidBonemealTarget`: the fungus stands on its own nylium
    let below := (← get).blockAt (p.step .down)
    if below.is (if self.is .warped_fungus then .warped_nylium else .crimson_nylium) then
      Level.setOverflow
      return true
    else return false
  | .seaPickle s =>
    -- `SeaPickleBlock.isValidBonemealTarget`: alive, on a coral block
    if s.waterlogged && BlockTag.coral_blocks ((← get).blockAt (p.step .down)).id then
      Level.setOverflow
      return true
    else return false
  | .smallDripleaf _ =>
    Level.setOverflow
    return true
  | _ =>
    match crop? self with
    | some k => cropBonemeal self k p
    | none => return false

/-- The block at `p` is a block of water with a full fluid: a source or falling water. -/
def isFullWaterBlock (l : Level) (p : Pos) : Bool :=
  (l.blockAt p).is .water && (l.fluidStateAt p).isFull

/-- One of the 128 attempts of `BoneMealItem.growWaterPlant`, the attempt `j`: from `p` a walk
of `j / 16` random steps, given up at a block with a full collision shape; where seagrass can
stand at its end, a full block of water becomes seagrass, and seagrass with water above it
becomes tall seagrass one time in ten. -/
def growWaterPlantAttempt (p : Pos) (j : ℕ) : M Unit := do
  let mut testPos := p
  for _ in [0:j / 16] do
    let dx ← nextInt 3
    let a ← nextInt 3
    let b ← nextInt 3
    let dz ← nextInt 3
    -- `(random.nextInt(3) - 1) * random.nextInt(3) / 2` in `int` arithmetic
    let dy : ℤ := (((a : ℤ) - 1) * b).tdiv 2
    testPos := ⟨testPos.x + dx - 1, testPos.y + dy, testPos.z + dz - 1⟩
    -- `isCollisionShapeFullBlock`
    if (FaceShape.ofIndex ((← get).blockAt testPos).attrs.collision).isFullBlock then return
  let l ← get
  let seagrass : Block := .plain .seagrass
  if canSurvive seagrass l testPos then
    if isFullWaterBlock l testPos then discard <| Level.setBlock testPos seagrass
    else if (l.blockAt testPos).is .seagrass && (l.blockAt (testPos.step .up)).is .water then
      if (← nextInt 10) == 0 then discard <| growCrop seagrass testPos

/-- `BoneMealItem.growWaterPlant(itemStack, level, pos, clickedFace)`: whether the block at `p`
is a full block of water; if it is, seagrass has grown in and around it. Corals, which the game
grows in the biomes of the tag `produces_corals_from_bonemeal` (the only use of the face that
was clicked), are left out: the world of the test harness has the biome `the_void`. -/
def growWaterPlant (p : Pos) : M Bool := do
  if isFullWaterBlock (← get) p then
    for j in [0:128] do growWaterPlantAttempt p j
    return true
  else return false

/-- The block is one `growCrop` knows: a `BonemealableBlock` of this component. -/
def bonemealable (self : Block) : Bool :=
  match self with
  | .stem _ _ | .pitcherCrop _ | .sweetBerryBush _ | .sapling _ _ | .mangrovePropagule _
  | .plain .brown_mushroom | .plain .red_mushroom | .plain .short_grass | .plain .fern
  | .plain .seagrass | .plain .short_dry_grass | .tallFlower _ _ | .flowerBed _ _
  | .plain .bush | .plain .firefly_bush | .plain .tall_dry_grass | .plain .azalea
  | .plain .flowering_azalea | .plain .warped_fungus | .plain .crimson_fungus | .seaPickle _
  | .smallDripleaf _ => true
  | _ => (crop? self).isSome

/-! ### The behaviours -/

/-- The behaviour of a block that becomes air when it cannot stay. -/
def supported (self : Block) : Behaviour :=
  { Behaviour.inert self with
    canSurvive := canSurvive self
    updateShape := fun p _ _ _ => updateShape self p }

/-- The behaviour of a double plant. -/
def doublePlant (self : Block) (half : DoubleBlockHalf) : Behaviour :=
  { Behaviour.inert self with
    canSurvive := canSurvive self
    updateShape := fun p d _ neighbour => doubleUpdateShape self half p d neighbour }

/-- The behaviour of a carpet, a snow layer, a torch, a plant or a bed, before bone meal. A
pitcher crop is a double plant from age 3 on (`PitcherCropBlock.updateShape`). -/
def baseBehaviour (self : Block) : Behaviour :=
  match self with
  | .bed id s => bedBehaviour self s.facing s.part fun o => .bed id { s with occupied := o }
  | .strawBed s => bedBehaviour self s.facing s.part fun o => .strawBed { s with occupied := o }
  | .snowLayer _ =>
    -- `SnowLayerBlock.randomTick`: under block light above 11 the snow melts away. Block light
    -- is `Level.blockLight` (`Redstone.World.Light`); snow in the dark, and a full layer, which
    -- lets no light in, stay.
    { supported self with
      randomTick := fun p => do
        if (← get).blockLight p > 11 then
          Level.dropResources self p
          discard <| Level.removeBlock p false
          Level.gameEvent "minecraft:block_destroy" p { affectedState := some self } }
  | .leafLitter _ | .seaPickle _ | .flowerBed _ _ => supported self
  | .sapling id s =>
    -- `SaplingBlock.randomTick`
    { supported self with
      randomTick := fun p => do
        if 9 ≤ (← get).maxLocalRawBrightness (p.step .up) then
          if (← nextInt 7) == 0 then advanceTree s.stage (.sapling id { s with stage := 1 }) p }
  | .mangrovePropagule s =>
    -- `MangrovePropaguleBlock.randomTick`: a propagule on the ground is a sapling without the
    -- test of the light, a hanging one ripens.
    { supported self with
      randomTick := fun p => do
        if !s.hanging then
          if (← nextInt 7) == 0 then
            advanceTree s.stage (.mangrovePropagule { s with stage := 1 }) p
        else if s.age.val < 4 then
          discard <| Level.setBlock p
            (.mangrovePropagule { s with age := finOr (s.age.val + 1) s.age }) 2 }
  | .netherWart s =>
    -- `NetherWartBlock.randomTick`
    { supported self with
      randomTick := fun p => do
        if s.age.val < 3 then
          if (← nextInt 10) == 0 then
            discard <| Level.setBlock p (.netherWart ⟨finOr (s.age.val + 1) s.age⟩) 2 }
  | .stem id s => { supported self with randomTick := stemRandomTick id s }
  | .crop _ | .carrot _ | .potato _ | .beetroot _ | .torchflowerCrop _ =>
    match crop? self with
    | some k => { supported self with randomTick := cropFamilyRandomTick self k }
    | none => supported self
  | .pitcherCrop s =>
    { (if 3 ≤ s.age.val then doublePlant self s.half else supported self) with
      randomTick := pitcherRandomTick s }
  | .plain .brown_mushroom | .plain .red_mushroom =>
    { supported self with randomTick := mushroomRandomTick self }
  | .sweetBerryBush s =>
    { supported self with
      -- `SweetBerryBushBlock.randomTick`
      randomTick := fun p => do
        if s.age.val < 3 then
          if (← nextInt 5) == 0 then
            if 9 ≤ (← get).rawBrightness (p.step .up) then
              let newState : Block := .sweetBerryBush ⟨finOr (s.age.val + 1) s.age⟩
              discard <| Level.setBlock p newState 2
              Level.gameEvent "minecraft:block_change" p { affectedState := some newState }
      -- `SweetBerryBushBlock.useItemOn`: bone meal on a bush that is not full-grown passes,
      -- so the berries are not picked and the bone meal is applied.
      tryEmptyHand := fun _ item => !(s.age.val != 3 && item == boneMeal)
      useWithoutItem := fun _ _ => do
        if s.age.val > 1 then
          Level.setOverflow
          return true
        else return false }
  | .attachedStem id s =>
    { supported self with
      updateShape := fun p d _ neighbour => attachedStemUpdateShape id s p d neighbour }
  | .plain .torch | .plain .soul_torch | .plain .copper_torch =>
    { supported self with updateShape := fun p d _ _ => torchUpdateShape self .down p d }
  | .wallTorch _ s =>
    { supported self with
      updateShape := fun p d _ _ => torchUpdateShape self s.facing.toDirection.opposite p d }
  | .doublePlant _ s => doublePlant self s.half
  | .tallFlower _ s => doublePlant self s.half
  | .tallSeagrass s => doublePlant self s.half
  | .smallDripleaf s =>
    { doublePlant self s.half with
      updateShape := fun p d _ neighbour => do
        if s.waterlogged then Level.scheduleFluidTick p .water Fluid.water.tickDelay
        doubleUpdateShape self s.half p d neighbour }
  | .plain _ =>
    if BlockClass.carpetBlock self.id || BlockClass.vegetationBlock self.id then supported self
    else .inert self
  | _ => .inert self

/-- The behaviour of a carpet, a snow layer, a torch, a plant or a bed. The plants that take
bone meal take it from a player's hand (`Growth.withBoneMeal`). -/
def behaviour (self : Block) : Behaviour :=
  if bonemealable self then withBoneMeal (baseBehaviour self) (growCrop self) growWaterPlant
  else baseBehaviour self

end Redstone.Component.Supported
