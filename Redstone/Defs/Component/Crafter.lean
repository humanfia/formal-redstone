module

public import Redstone.Defs.Component.Container
public import Redstone.Defs.Component.Crafter.Data

/-!
# Crafter

Java classes: `CrafterBlock`, `CrafterBlockEntity`.

A crafter is triggered by a rising edge of the signal it receives and acts four game ticks
later: if its nine slots form a crafting recipe, it sends out the result (into the container in
front of it, or as an item entity) and takes one item from each slot. The block then shows
`crafting=true` for six game ticks. A comparator reads the number of slots that are filled or
disabled.

## What is not modelled

* Some recipes. The shaped and shapeless recipes of the game are modelled (`Data.recipes`
  and, for suspicious stew, whose result has components, `Data.componentRecipes`; generated
  from the server's data pack), and so are these recipes with code of their own
  (`Data.special`, `Special.craft`): firework rockets, firework stars and their fade colours,
  item repair, shulker box and bundle dyeing, map cloning, armour dyeing, tipped arrows and
  decorated pots, banner copying, book cloning and shield decoration. Map extending is not: it
  asks for the saved data of the map, so a grid of eight sheets of paper around a map that has
  `minecraft:map_id` sets `Level.overflow` (`Special.craftMapExtending`).
* Which recipe the game picks when several match the same grid: unless they all give the same
  stack, the model sets `Level.overflow`. No two of the plain recipes match the same grid (the
  generator of `Data` checks this).
* What `Special.craft` cannot tell (see `Redstone.Component.Crafter.Recipe`): the model sets
  `Level.overflow`.
* The containers a crafter pushes its results into are those of
  `Redstone.Component.Container`.
* `setPlacedBy` (a player places an already powered crafter) and menus: using the block opens
  its menu, which closes the menu the player had open (`Container.closeContainer`) and changes
  nothing else in the level. Players change `disabled` through the menu only.
* Sounds, particles and advancements.
-/

@[expose] public section

namespace Redstone.Component.Crafter

open Container ItemDrop

/-- `FrontAndTop.front`: the direction a crafter faces. -/
def front : FrontAndTop → Direction
  | .down_east | .down_north | .down_south | .down_west => .down
  | .up_east | .up_north | .up_south | .up_west => .up
  | .west_up => .west
  | .east_up => .east
  | .north_up => .north
  | .south_up => .south

/-- What `CrafterBlock.getPotentialResults` finds for a crafting grid, with what the recipe
assembles from it. -/
inductive Potential
  /-- No recipe matches. -/
  | none
  /-- The recipes that match all assemble this stack and leave `remaining` behind
  (`getRemainingItems`, one entry per cell of the grid). -/
  | found (result : ItemStack) (remaining : List ItemStack)
  /-- Several recipes match and differ, or the model cannot tell what a recipe gives. -/
  | unmodelled

/-- `CrafterBlock.getPotentialResults(level, input)` and `assemble(input)` of the recipe it
finds. The cache of the game (`RecipeCache`) does not change the answer. The order in which the
game tries recipes is not modelled: when several recipes match, a result is only returned if
they all assemble the same stack and leave the same items behind (a rocket without a star is
both a shapeless recipe and a `FireworkRocketRecipe`). -/
def getPotentialResults (input : CraftingInput) : Potential :=
  if input.ingredientCount == 0 then .none
  else
    let default := Special.defaultRemainingItems input
    let plain : List (Crafted × List ItemStack) :=
      (Data.recipes.filter (·.matches Data.tags input)).map fun r =>
        (.result (.of r.result r.count), default)
    let withComponents : List (Crafted × List ItemStack) :=
      (Data.componentRecipes.filter (·.1.matches Data.tags input)).map fun (r, components) =>
        (.result { id := r.result, count := r.count, components }, default)
    let special : List (Crafted × List ItemStack) :=
      (Data.special.map fun (_, r) =>
        (r.craft Data.tables input, r.remainingItems Data.tables input)).filter
        (!·.1 matches .noMatch)
    match plain ++ withComponents ++ special with
    | [] => .none
    | (.result stack, remaining) :: rest =>
      let same (c : Crafted × List ItemStack) : Bool :=
        match c.1 with
        | .result s => s == stack && c.2 == remaining
        | _ => false
      if rest.all same then .found stack remaining else .unmodelled
    | _ => .unmodelled

/-- `CrafterBlockEntity.getRedstoneSignal`: the number of slots that are filled or disabled. -/
def redstoneSignal (c : BlockEntities.Crafter) : Nat :=
  (List.range 9).countP fun i => !(c.items.getItem i).isEmpty || c.isSlotDisabled i

/-- The first loop of `CrafterBlock.dispenseItem`: pushes the stack into the container `into`
through the face `face`, one item at a time, until an item does not fit. Returns what is
left. -/
def pushOneByOne (into : ContainerRef) (face : Direction) : Nat → ItemStack → M ItemStack
  | 0, s => pure s
  | fuel + 1, s => do
    if s.isEmpty then return s
    if !(← addItem none into (s.withCount 1) (some face)).isEmpty then return s
    pushOneByOne into face fuel (s.withCount (s.count - 1))

/-- The second loop of `CrafterBlock.dispenseItem`: pushes the whole stack into the container
`into` through the face `face`, again and again until nothing more goes in. Returns what is
left. -/
def pushStack (into : ContainerRef) (face : Direction) : Nat → ItemStack → M ItemStack
  | 0, s => pure s
  | fuel + 1, s => do
    if s.isEmpty then return s
    let left ← addItem none into s (some face)
    if left.count == s.count then return left
    pushStack into face fuel left

/-- `CrafterBlock.dispenseItem(level, pos, blockEntity, results, blockState, recipe)`: sends a
stack out of the crafter at `p` in direction `d`: into the container in front as far as it
fits, the rest as an item entity. -/
def dispenseItem (p : Pos) (d : Direction) (results : ItemStack) : M Unit := do
  let front := p.step d
  let left ←
    match ← getContainerAt front with
    | none => pure results
    | some into =>
      let intoCrafter := (← Level.getBlockEntity front) matches some (.crafter _)
      if intoCrafter || results.count > results.containerMaxStackSize (← into.maxStackSize) then
        pushOneByOne into d.opposite results.count results
      else pushStack into d.opposite results.count results
  if !left.isEmpty then spawnItem left 6 d (centerRelative p d 0.7)

/-- `CrafterBlock.dispenseFrom(state, level, pos)` for the crafter `s` at `p`. -/
def dispenseFrom (s : Blocks.Crafter) (p : Pos) : M Unit := do
  let some (.crafter be) ← Level.getBlockEntity p | return
  let input := CraftingInput.ofPositioned 3 3 be.items
  match getPotentialResults input with
  | .none => pure ()
  | .unmodelled => Level.setOverflow
  | .found results remaining =>
    if results.isEmpty then return
    Level.setBlockEntity p (.crafter { be with craftingTicksRemaining := 6 })
    discard <| Level.setBlock p (.crafter { s with crafting := true }) 2
    let d := front s.orientation
    dispenseItem p d results
    for remainder in remaining do
      if !remainder.isEmpty then dispenseItem p d remainder
    if let some (.crafter be) ← Level.getBlockEntity p then
      let items := be.items.map fun stack => stack.withCount (stack.count - 1)
      Level.setBlockEntity p (.crafter { be with items })
    blockEntityChanged p

/-- `CrafterBlock.setBlockEntityTriggered`: records in the block entity at `p` whether the
crafter is triggered. -/
def setBlockEntityTriggered (p : Pos) (triggered : Bool) : M Unit := do
  if let some (.crafter be) ← Level.getBlockEntity p then
    Level.setBlockEntity p (.crafter { be with triggered := if triggered then 1 else 0 })

/-- `CrafterBlockEntity.serverTick`: counts down the game ticks for which the crafter `s` at `p`
shows `crafting=true`, and resets the property at the end. -/
def serverTick (s : Blocks.Crafter) (p : Pos) : M Unit := do
  let some (.crafter be) ← Level.getBlockEntity p | return
  let remaining := be.craftingTicksRemaining - 1
  if remaining ≥ 0 then
    Level.setBlockEntity p (.crafter { be with craftingTicksRemaining := remaining })
    if remaining == 0 then
      discard <| Level.setBlock p (.crafter { s with crafting := false })

/-- The behaviour of a crafter. -/
def crafter (s : Blocks.Crafter) : Behaviour :=
  let self : Block := .crafter s
  { Behaviour.inert self with
    analogSignal := fun l p _ =>
      match l.blockEntities p with
      | some (.crafter be) => redstoneSignal be
      | _ => 0
    newBlockEntity := some (.crafter { triggered := if s.triggered then 1 else 0 })
    ticksBlockEntity := true
    blockEntityTick := serverTick s
    neighborChanged := fun p _ _ => do
      let shouldTrigger ← Level.hasNeighborSignal p
      if shouldTrigger && !s.triggered then
        Level.scheduleTick p .crafter 4
        discard <| Level.setBlock p (.crafter { s with triggered := true }) 2
        setBlockEntityTriggered p true
      else if !shouldTrigger && s.triggered then
        discard <| Level.setBlock p (.crafter { s with triggered := false, crafting := false }) 2
        setBlockEntityTriggered p false
    tick := dispenseFrom s
    affectNeighborsAfterRemoval := fun p _ => Level.updateNeighbourForOutputSignal p .crafter
    preRemoveSideEffects := dropContents
    useWithoutItem := fun p _ => do
      -- `player.openMenu(crafter)`, which first closes the menu the player had open.
      if (← Level.getBlockEntity p) matches some (.crafter _) then Container.closeContainer
      return true }

/-- The behaviour of the blocks of this component. -/
def behaviour (self : Block) : Behaviour :=
  match self with
  | .crafter s => crafter s
  | _ => .inert self

end Redstone.Component.Crafter
