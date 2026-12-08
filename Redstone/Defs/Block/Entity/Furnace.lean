module

public import Redstone.Defs.Block.Entity.Inventory

/-!
# Block entity `minecraft:furnace`

The data that the model keeps of the block entity `AbstractFurnaceBlockEntity`: the three
slots (ingredient, fuel, result) and the burning and cooking counters.

The map `RecipesUsed` (how often each recipe was used since a player last took the results)
decides how much experience the furnace releases when it is removed.
-/

@[expose] public section

namespace Redstone.BlockEntities

/-- The data of a `minecraft:furnace` block entity. Blast furnaces and smokers keep the same
data. -/
structure Furnace where
  /-- `items`: ingredient (slot 0), fuel (slot 1), result (slot 2). -/
  items : Inventory := Inventory.empty 3
  /-- `litTimeRemaining` (`lit_time_remaining`): for how many more ticks the fuel burns. -/
  litTimeRemaining : Int := 0
  /-- `litTotalTime` (`lit_total_time`): the burn time of the fuel item that is burning. -/
  litTotalTime : Int := 0
  /-- `cookingTimer` (`cooking_time_spent`). -/
  cookingTimer : Int := 0
  /-- `cookingTotalTime` (`cooking_total_time`). -/
  cookingTotalTime : Int := 0
  /-- `speedMultiplier` (`speed_multiplier`), a `float` in the game; it is 1 or 2. -/
  speedMultiplier : Nat := 1
  /-- `recipesUsed` (`RecipesUsed`): the recipes that were used, by name, each with the number
  of times, in the order of the names. -/
  recipesUsed : List (String × Nat) := []
  deriving DecidableEq, Repr

namespace Furnace

/-- The data of a freshly created furnace. -/
instance : Inhabited Furnace := ⟨{}⟩

/-- `recipesUsed.addTo(recipe, count)`: counts `count` more uses of the recipe named `name`.
The list stays in the order of the names. -/
def addRecipe : List (String × Nat) → String → Nat → List (String × Nat)
  | [], name, count => [(name, count)]
  | (n, c) :: rest, name, count =>
    if n == name then (n, c + count) :: rest
    else if name < n then (name, count) :: (n, c) :: rest
    else (n, c) :: addRecipe rest name count

/-- Reads the data from the block entity's saved NBT (`loadAdditional`). Fields the model does
not keep are ignored. -/
def ofNbt? (t : Nbt) : Option Furnace := do
  if !t.plainContainer then none
  let items := Inventory.ofNbt 3 t
  let recipes : List (String × Nat) :=
    match t.get? "RecipesUsed" with
    | some (.compound entries) =>
      entries.foldl (fun acc (name, count) => addRecipe acc name ((count.toInt?.getD 0).toNat)) []
    | _ => []
  return {
    items := items
    litTimeRemaining := t.intD "lit_time_remaining" 0
    litTotalTime := t.intD "lit_total_time" 0
    cookingTimer := t.intD "cooking_time_spent" 0
    cookingTotalTime := t.intD "cooking_total_time" 0
    speedMultiplier := ← t.speedMultiplier? "speed_multiplier"
    recipesUsed := recipes }

end Furnace

end Redstone.BlockEntities
