module

public import Redstone.Mechanics.Tick

/-!
# What the growing blocks share: random numbers and bone meal

Java classes: `RandomSource` (as the growth code uses the level's generator), `Mth.nextInt`,
`Direction.getRandom`, `Direction.Plane.getRandomDirection`, `BoneMealItem.useOn`,
`BonemealableBlock`.

The random ticks of the plants draw from the level's random number generator
(`level.getRandom()`, which is the `random` every `randomTick` gets). A `float` or `double` draw
is kept as the numerator of a fraction, so a comparison with a constant of the game is a
comparison of natural numbers: `nextFloat() < c` is `n < ⌈c · 2 ^ 24⌉` for the `float` `c`, and
the constants below are those bounds, computed from the bits of the constants.

## Bone meal by hand

`use_item` with bone meal goes through `BlockState.useItemOn`, then (when the block asks for it)
`useWithoutItem`, then `ItemStack.useOn`, which is `BoneMealItem.useOn`: `growCrop` on the block
that was clicked, and `growWaterPlant` on the block in front of a sturdy face when that
fails. `withBoneMeal` puts that sequence into the `useItemOn` of a behaviour, given the
`growCrop` of the block: whether the block is a valid target, having grown it if it is
(`isValidBonemealTarget`, `isBonemealSuccess`, `performBonemeal`).

## Left out

* Bone meal used on a block that is not a `BonemealableBlock`: `ItemStack.useOn` is not
  modelled in general (`Level.useItemOn`), so bone meal on a sturdy face of such a block next
  to water, which grows seagrass in the game (`BoneMealItem.growWaterPlant`), does nothing
  here. On the blocks that take bone meal, and from a dispenser, it is modelled.
* Bone meal from a hand on a moss block, a pale moss block and netherrack, whose behaviour is
  `Behaviour.inert` (`Redstone.Component.Ground`): nothing happens, where the game would place
  a feature. The dispenser sets `Level.overflow` there.
* The game event `item_interact_finish` of a player who holds more than one bone meal
  (`ItemStack.causeUseVibration`): the player of the test harness holds one, and an empty stack
  announces nothing (see `useOn`).
* Particles (`levelEvent(1505)`) and the bone meal that is used up.
-/

@[expose] public section

namespace Redstone.Component.Growth

/-! ### Random numbers -/

/-- `random.nextInt(bound)`. -/
def nextInt (bound : Nat) : M Nat :=
  modifyGet fun (l : Level) =>
    let (v, r) := l.random.nextInt bound
    (v, { l with random := r })

/-- `random.nextFloat()`, as the numerator of a fraction with denominator `2 ^ 24`. -/
def nextFloat : M Nat :=
  modifyGet fun (l : Level) =>
    let (v, r) := l.random.nextFloat24
    (v, { l with random := r })

/-- `random.nextDouble()`, as the numerator of a fraction with denominator `2 ^ 53`. -/
def nextDouble : M Nat :=
  modifyGet fun (l : Level) =>
    let (v, r) := l.random.nextDouble53
    (v, { l with random := r })

/-- `random.nextBoolean()`. -/
def nextBoolean : M Bool :=
  modifyGet fun (l : Level) =>
    let (v, r) := l.random.nextBool
    (v, { l with random := r })

/-- `Mth.nextInt(random, min, max)` for `min < max`. -/
def nextIntBetween (min max : Nat) : M Nat := do return min + (← nextInt (max - min + 1))

/-- `Direction.Plane.HORIZONTAL.getRandomDirection(random)`: the plane lists north, east, south,
west. -/
def randomHorizontal : M Direction := do
  match ← nextInt 4 with
  | 0 => return .north
  | 1 => return .east
  | 2 => return .south
  | _ => return .west

/-- `Direction.getRandom(random)`: the directions in the order of the enum. -/
def randomDirection : M Direction := do
  match ← nextInt 6 with
  | 0 => return .down
  | 1 => return .up
  | 2 => return .north
  | 3 => return .south
  | 4 => return .west
  | _ => return .east

/-- The value `n` of a property with `k` values, or `d` when there is no such value. -/
def finOr {k : Nat} (n : Nat) (d : Fin k) : Fin k := if h : n < k then ⟨n, h⟩ else d

/-- `level.isInsideBuildHeight(y)` in the overworld. -/
def isInsideBuildHeight (p : Pos) : Bool := -64 ≤ p.y && p.y ≤ 319

/-! ### Bone meal -/

/-- The item. -/
def boneMeal : String := "minecraft:bone_meal"

/-- `BoneMealItem.useOn` for a block whose `growCrop` is `grow`: when the block was a valid
target the action is consumed. Otherwise, when the face that was clicked is sturdy, the bone
meal is tried on the water in front of it (`water` is `BoneMealItem.growWaterPlant`).

No game event is announced: `causeUseVibration` asks the stack for its component
`use_effects` after the bone meal was used up, and the stack of the test harness, which holds
one item (`conformance/data/FORMAT.md`), is empty by then. -/
def useOn (grow water : Pos → M Bool) (p : Pos) (face : Direction) : M Bool := do
  if ← grow p then return true
  else if ((← get).supportAttrs p).isFaceSturdy face then water (p.step face)
  else return false

/-- The behaviour `b` with bone meal: `useItemOn` with bone meal runs what the game runs for
`use_item`, the block's own `useItemOn`, then `useWithoutItem` if the block asks for it, then
`BoneMealItem.useOn`. `grow` is `BoneMealItem.growCrop` for this block and `water` is
`BoneMealItem.growWaterPlant`. -/
def withBoneMeal (b : Behaviour) (grow water : Pos → M Bool) : Behaviour :=
  { b with
    useItemOn := fun p face item => do
      if ← b.useItemOn p face item then return true
      if item != boneMeal then return false
      if b.tryEmptyHand face item then
        if ← b.useWithoutItem p face then return true
      useOn grow water p face
    tryEmptyHand := fun face item => item != boneMeal && b.tryEmptyHand face item }

end Redstone.Component.Growth
