module

public import Redstone.Defs.Component.Supported
public import Redstone.Defs.Component.Vine
public import Redstone.Defs.Component.Ground
public import Redstone.Defs.Component.Attached
public import Redstone.Defs.Component.Dripleaf

/-!
# Bone meal on any block

Java class: `BoneMealItem` (`growCrop`, `growWaterPlant`), as the dispenser calls it
(`DispenseItemBehavior.bootStrap`, the behaviour of `Items.BONE_MEAL`).

`growCrop` asks the block for `BonemealableBlock`: it is the `growCrop` of the component the
block belongs to (`Redstone.Component.Supported`, `Vine`, `Ground`, `Attached`, `Dripleaf`).
`growWaterPlant` grows seagrass in and around a block of water
(`Redstone.Component.Supported.growWaterPlant`).

## Left out

* What the components leave out: see their module docstrings (world-generation features:
  `Level.overflow`). Netherrack, which turns into a nylium found around it, is modelled
  (`Redstone.Component.Ground.growCrop`).
* Particles (`levelEvent(1505)`).
-/

@[expose] public section

namespace Redstone.Component.BoneMeal

open Growth

/-- `BoneMealItem.growCrop(itemStack, level, pos)`: whether the block at `p` is a valid target
of bone meal; if it is, the bone meal has been applied (`isBonemealSuccess`,
`performBonemeal`). -/
def growCrop (p : Pos) : M Bool := do
  let self ← Level.getBlock p
  if Supported.bonemealable self then Supported.growCrop self p
  else if Vine.bonemealable self then Vine.growCrop self p
  else if Ground.bonemealable self then Ground.growCrop self p
  else if Attached.bonemealable self then Attached.growCrop self p
  else
    match self with
    | .bigDripleaf _ | .bigDripleafStem _ => Dripleaf.growCrop p
    | _ => return false

/-- `BoneMealItem.growWaterPlant(itemStack, level, pos, null)`: see
`Supported.growWaterPlant`. -/
def growWaterPlant (p : Pos) : M Bool := Supported.growWaterPlant p

end Redstone.Component.BoneMeal
