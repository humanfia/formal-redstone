module

public import Redstone.Defs.Basic.Xoroshiro
public import Redstone.Defs.Basic.Iterate

/-!
# Loot that depends on chance

What is left of a block's loot table (`LootTable`) once everything that does not depend on
chance has been decided, for a block that is broken without a tool, and how the game evaluates
it. The tables themselves are generated (`Entity.Tnt.brokenChanceLoot`); they are written in
the types of this file.

Every loot table draws from a random sequence of its own, a `Xoroshiro` generator that the
server keeps under the key of the table (`LootContext.Builder.create`,
`MinecraftServer.getRandomSequence`), in the order of `LootTable.getRandomItemsRaw`: pool by
pool, and in a pool, roll by roll, first the conditions of the entries and then the functions
of the entry that was chosen.

The tables are evaluated in two ways that draw the same numbers: `ChanceLoot.stackCount` gives
only the number of stacks, which is all the level's own generator depends on while the game
rule `block_drops` is off (`Block.popResource` draws three numbers for each stack), and
`ChanceLoot.drops` gives the stacks themselves (`LootStack`).

What a table reads besides the block state and the random sequence is in `LootContext`: the
radius of an explosion that lets drops decay (`survives_explosion`, `explosion_decay`), the
blocks around (`location_check`), the properties of the block state where a function is
applied by property (`LootFunction.whenState`), and the stacks of a dynamic drop
(`DynamicLoot`). What a table copies onto a stack from the block entity or the block state
(`LootCopy`) does not change the count: the stack carries it, and `Level.getDrops` reads the
block entity.

The forms of loot table that are not expressible here are listed at
`Entity.Tnt.brokenChanceLoot`.
-/

@[expose] public section

namespace Redstone

/-- A number provider (`ContextIntProvider`). -/
inductive LootNumber
  /-- `ConstantValue`. -/
  | const (n : Int)
  /-- `UniformGenerator`: `Mth.nextInt(random, min, max)`. -/
  | uniform (min max : Int)
  /-- `BinomialDistributionGenerator`: `n` draws of `nextFloat() < p`, the probability given as
  the least `threshold` with `p ≤ threshold / 2 ^ 24`. -/
  | binomial (n threshold : Nat)
  deriving DecidableEq, Repr

/-- What a loot function copies onto a stack. -/
inductive LootCopy
  /-- `CopyComponentsFunction` with the source `block_entity`: the listed components of the
  block entity (`BlockEntity.collectComponents`). -/
  | components (names : List String)
  /-- `CopyBlockState`: the listed properties of the block state, as the component
  `block_state`. -/
  | state (properties : List String)
  deriving DecidableEq, Repr

/-- A loot condition (`LootItemCondition`) that the block state alone does not decide. -/
inductive LootCondition
  /-- `LootItemRandomChanceCondition`, and `BonusLevelTableCondition` for a tool without the
  enchantment: draws `nextFloat()` and holds when the draw is below the probability, given as
  the least `threshold` with `p ≤ threshold / 2 ^ 24`. -/
  | chance (threshold : Nat)
  /-- `ExplosionCondition`: without an explosion radius it holds and draws nothing; with one it
  draws `nextFloat()` and holds when the draw is at most `1 / radius`
  (`LootContext.decay`). -/
  | survivesExplosion
  /-- `LocationCheck` with a block predicate: the block `dy` above the block is `block` and has
  the given values of properties. Draws nothing. -/
  | location (dy : Int) (block : String) (state : List (String × String))
  /-- A condition that the block state decides, and that fails: it stands after conditions
  that may draw, which are tested before it. -/
  | never
  deriving DecidableEq, Repr

/-- What the evaluation of a loot table reads besides the table and its random sequence
(`LootContext`, with the parameters of `LootContextParamSets.BLOCK`). -/
structure LootContext where
  /-- `LootContextParams.EXPLOSION_RADIUS`, which only an explosion that lets drops decay
  gives: the number of values `v` of a draw `nextFloat() = v / 2 ^ 24` with
  `v / 2 ^ 24 ≤ 1.0F / radius`, so that a draw passes when it is below this number. -/
  decay : Option Nat := none
  /-- `LocationCheck`: whether the block `dy` above is the given block with the given values
  of properties. -/
  location : Int → String → List (String × String) → Bool := fun _ _ _ => false
  /-- `LootContextParams.BLOCK_STATE`: the value of a property of the block state, empty if it
  has none. -/
  state : String → String := fun _ => ""
  /-- The dynamic drop of the block (`LootParams.Builder.withDynamicDrop`): the items it gives,
  one stack of one item each. Only the decorated pot has one, its sherds. -/
  dynamic : List String := []

/-- A loot function (`LootItemFunction`) that acts on the count of a stack, or copies onto
it. -/
inductive LootFunction
  /-- `SetItemCountFunction`. -/
  | setCount (add : Bool) (count : LootNumber)
  /-- `ApplyBonusCount` with the formula `uniform_bonus_count` for a tool without the
  enchantment: `count + random.nextInt(1)`, which draws a number and adds zero. -/
  | uniformBonus
  /-- `ApplyBonusCount` with the formula `binomial_with_bonus_count` for a tool without the
  enchantment: `extra` draws of `nextFloat() < probability`, each success adding one. -/
  | binomialBonus (extra threshold : Nat)
  /-- `LimitCount`. -/
  | limit (min max : Option Int)
  /-- `ApplyExplosionDecay`: without an explosion radius nothing; with one, every item of the
  stack is kept when a draw `nextFloat()` is at most `1 / radius`. -/
  | explosionDecay
  /-- A function with the condition `MatchBlock` on one property of the block state: `f` is
  applied when the property `key` has the value `value`. -/
  | whenState (key value : String) (f : LootFunction)
  /-- A function that copies something onto the stack and leaves the count alone. -/
  | copy (c : LootCopy)
  deriving DecidableEq, Repr

/-- An item entry of a pool (`LootItem`). -/
structure LootItem where
  /-- The conditions of the entry that the block state does not decide, in order. They are
  tested until one fails. -/
  conditions : List LootCondition
  /-- The functions of the entry, then those of its pool, then those of the table. -/
  functions : List LootFunction
  /-- `ItemStack.getMaxStackSize` of the item. -/
  maxStack : Nat
  /-- The registry name of the item; for a dynamic entry the name of the drop. -/
  item : String := "minecraft:air"
  /-- The entry is a `DynamicLoot`: it gives the stacks of the dynamic drop
  (`LootContext.dynamic`), each of which goes through the functions. -/
  dynamic : Bool := false
  deriving DecidableEq, Repr

/-- A stack that a loot table gives: the item, the count, and what the functions of its entry
copy onto it. A stack whose count is zero is empty. -/
structure LootStack where
  /-- The registry name of the item. -/
  item : String
  /-- The count. -/
  count : Nat
  /-- What is copied onto the stack, in the order of the functions. -/
  copies : List LootCopy := []
  deriving DecidableEq, Repr

/-- An entry of a pool, where alternatives (`AlternativesEntry`), which may be nested, are
written as one list in the order in which the game tries them. -/
inductive LootEntry
  /-- An item entry, or a dynamic one. -/
  | item (i : LootItem)
  /-- The conditions of an `AlternativesEntry` that the block state does not decide: the
  `count` entries that follow are its alternatives, which are skipped when a condition
  fails. -/
  | guard (conditions : List LootCondition) (count : Nat)
  deriving DecidableEq, Repr

/-- A pool (`LootPool`) with a single entry: an item, or alternatives (`AlternativesEntry`). -/
structure LootPool where
  /-- The conditions of the pool that the block state does not decide, in order: the pool is
  skipped when one fails. -/
  conditions : List LootCondition
  /-- The number of rolls. -/
  rolls : Nat
  /-- The alternatives, in order: the first item whose conditions hold is the entry of the
  roll. -/
  items : List LootEntry
  deriving DecidableEq, Repr

/-- A loot table whose result the block state alone does not decide: it depends on chance, on
the block entity, on the blocks around or on the explosion that destroys the block. -/
structure ChanceLoot where
  /-- The key of the random sequence of the table, e.g. `minecraft:blocks/short_grass`. -/
  key : String
  /-- `RandomSupport.seedFromHashOf(key)`: the first eight bytes of the MD5 hash of the key. -/
  hashLo : Nat
  /-- The second eight bytes of the MD5 hash of the key. -/
  hashHi : Nat
  /-- The pools that are not excluded by a condition. -/
  pools : List LootPool
  deriving DecidableEq, Repr

/-- What a block does in `BlockBehaviour.spawnAfterBreak`, which the game calls for a block that
was broken with drops and for a block an explosion destroyed. -/
inductive AfterBreak
  /-- Nothing: the block does not override the method. -/
  | nothing
  /-- `tryDropExperience` with `ConstantInt.of(amount)`: no number is drawn. -/
  | experience (amount : Nat)
  /-- `tryDropExperience` with `UniformInt.of(min, max)`: the amount is
  `min + nextInt(max - min + 1)`, drawn from the level's generator whether or not blocks
  drop. -/
  | uniformExperience (min max : Nat)
  /-- `SpawnerBlock`: `15 + nextInt(15) + nextInt(15)` experience. -/
  | spawner
  /-- `InfestedBlock`: a silverfish, if the game rule `block_drops` is on. -/
  | infested
  deriving DecidableEq, Repr

namespace LootNumber

/-- `ContextIntProvider.getInt`. -/
def draw (r : Xoroshiro) : LootNumber → Int × Xoroshiro
  | const n => (n, r)
  | uniform min max =>
    if min ≥ max then (min, r)
    else
      let (v, r) := r.nextInt (max - min + 1).toNat
      (min + v, r)
  | binomial n threshold =>
    iterate (fun (acc : Int × Xoroshiro) =>
      let (v, r) := acc.2.nextFloat24
      (if v < threshold then acc.1 + 1 else acc.1, r)) n (0, r)

end LootNumber

namespace LootFunction

/-- `LootItemFunction.apply` on a stack with the given count: the new count. -/
def apply (context : LootContext) (count : Int) (r : Xoroshiro) : LootFunction → Int × Xoroshiro
  | setCount add n =>
    let (v, r) := n.draw r
    ((if add then count else 0) + v, r)
  | uniformBonus => (count, (r.nextInt 1).2)
  | binomialBonus extra threshold =>
    let (v, r) := (LootNumber.binomial extra threshold).draw r
    (count + v, r)
  | limit min max =>
    let count := match min with | some m => Max.max count m | none => count
    (match max with | some m => Min.min count m | none => count, r)
  | explosionDecay =>
    match context.decay with
    | some threshold => (LootNumber.binomial count.toNat threshold).draw r
    | none => (count, r)
  | whenState key value f =>
    if context.state key == value then f.apply context count r else (count, r)
  | copy _ => (count, r)

/-- What the function copies onto the stack, if it does. -/
def copies : LootFunction → List LootCopy
  | copy c => [c]
  | _ => []

end LootFunction

namespace LootItem

/-- Tests conditions in order, until one fails (`LootPoolEntryContainer.canRun`,
`AllOfCondition`). -/
def test (context : LootContext) (r : Xoroshiro) : List LootCondition → Bool × Xoroshiro
  | [] => (true, r)
  | .chance threshold :: rest =>
    let (v, r) := r.nextFloat24
    if v < threshold then test context r rest else (false, r)
  | .survivesExplosion :: rest =>
    match context.decay with
    | some threshold =>
      let (v, r) := r.nextFloat24
      if v < threshold then test context r rest else (false, r)
    | none => test context r rest
  | .location dy block state :: rest =>
    if context.location dy block state then test context r rest else (false, r)
  | .never :: _ => (false, r)

/-- The functions of the entry applied to a stack of one item: the count. -/
def count (context : LootContext) (i : LootItem) (r : Xoroshiro) : Int × Xoroshiro :=
  i.functions.foldl (fun acc f => f.apply context acc.1 acc.2) ((1 : Int), r)

/-- The number of stacks the stack splitter of `LootTable.getRandomItems`
(`createStackSplitter`) makes of a stack with the given count. A stack whose count is zero or
negative is empty, and is still one stack. -/
def splitCount (maxStack : Nat) (count : Int) : Nat :=
  if count < maxStack then 1 else (count.toNat + maxStack - 1) / maxStack

/-- `LootItem.createItemStack` (`DynamicLoot.createItemStack` for a dynamic entry, once for
every stack of the dynamic drop) followed by the stack splitter: the number of stacks the
entry gives. -/
def stackCount (context : LootContext) (i : LootItem) (r : Xoroshiro) : Nat × Xoroshiro :=
  if i.dynamic then
    context.dynamic.foldl (fun (acc : Nat × Xoroshiro) _ =>
      let (count, r) := i.count context acc.2
      (acc.1 + splitCount i.maxStack count, r)) (0, r)
  else
    let (count, r) := i.count context r
    (splitCount i.maxStack count, r)

/-- The loop of `LootTable.createStackSplitter`: `count` items as stacks of at most `maxStack`.
`fuel` bounds the number of stacks; `count` is enough. -/
def split (item : String) (copies : List LootCopy) (maxStack : Nat) : Nat → Nat → List LootStack
  | 0, _ => []
  | fuel + 1, count =>
    if count = 0 then []
    else
      ⟨item, min maxStack count, copies⟩ ::
        split item copies maxStack fuel (count - min maxStack count)

/-- The stack splitter on a stack of `count` of `item`. A stack whose count is zero or negative
is empty, and is still one stack (with count zero here). -/
def splitStacks (i : LootItem) (item : String) (count : Int) : List LootStack :=
  let copies := i.functions.flatMap LootFunction.copies
  if count < i.maxStack then [⟨item, count.toNat, copies⟩]
  else split item copies i.maxStack count.toNat count.toNat

/-- `LootItem.createItemStack` (`DynamicLoot.createItemStack` for a dynamic entry) followed by
the stack splitter: the stacks the entry gives. `stackCount` is the length of this list. -/
def drops (context : LootContext) (i : LootItem) (r : Xoroshiro) : List LootStack × Xoroshiro :=
  if i.dynamic then
    context.dynamic.foldl (fun (acc : List LootStack × Xoroshiro) item =>
      let (count, r) := i.count context acc.2
      (acc.1 ++ i.splitStacks item count, r)) ([], r)
  else
    let (count, r) := i.count context r
    (i.splitStacks i.item count, r)

end LootItem

namespace LootPool

/-- `LootPool.addRandomItem`: one roll. The alternatives are tried in order
(`AlternativesEntry`); the first one whose conditions hold gives its stacks. `skip` is the
number of entries to pass over, those of alternatives whose own conditions failed. -/
def roll (context : LootContext) (r : Xoroshiro) (skip : Nat) : List LootEntry → Nat × Xoroshiro
  | [] => (0, r)
  | e :: rest =>
    match skip, e with
    | skip + 1, _ => roll context r skip rest
    | 0, .item i =>
      let (ok, r) := LootItem.test context r i.conditions
      if ok then i.stackCount context r else roll context r 0 rest
    | 0, .guard conditions count =>
      let (ok, r) := LootItem.test context r conditions
      roll context r (if ok then 0 else count) rest

/-- `LootPool.addRandomItems`: the number of stacks of all rolls, none if a condition of the
pool fails. -/
def stackCount (context : LootContext) (p : LootPool) (r : Xoroshiro) : Nat × Xoroshiro :=
  let (ok, r) := LootItem.test context r p.conditions
  if ok then
    iterate (fun (acc : Nat × Xoroshiro) =>
      let (n, r) := roll context acc.2 0 p.items
      (acc.1 + n, r)) p.rolls (0, r)
  else (0, r)

/-- `LootPool.addRandomItem`, giving the stacks. -/
def rollDrops (context : LootContext) (r : Xoroshiro) (skip : Nat) :
    List LootEntry → List LootStack × Xoroshiro
  | [] => ([], r)
  | e :: rest =>
    match skip, e with
    | skip + 1, _ => rollDrops context r skip rest
    | 0, .item i =>
      let (ok, r) := LootItem.test context r i.conditions
      if ok then i.drops context r else rollDrops context r 0 rest
    | 0, .guard conditions count =>
      let (ok, r) := LootItem.test context r conditions
      rollDrops context r (if ok then 0 else count) rest

/-- `LootPool.addRandomItems`, giving the stacks of all rolls in order. -/
def drops (context : LootContext) (p : LootPool) (r : Xoroshiro) : List LootStack × Xoroshiro :=
  let (ok, r) := LootItem.test context r p.conditions
  if ok then
    iterate (fun (acc : List LootStack × Xoroshiro) =>
      let (s, r) := rollDrops context acc.2 0 p.items
      (acc.1 ++ s, r)) p.rolls ([], r)
  else ([], r)

end LootPool

namespace ChanceLoot

/-- The generator of the table's random sequence when it is first used. -/
def newSequence (t : ChanceLoot) : Xoroshiro :=
  .sequence worldSeed t.hashLo t.hashHi

/-- `LootTable.getRandomItems`: the number of stacks, drawing from the table's sequence. -/
def stackCount (t : ChanceLoot) (context : LootContext) (r : Xoroshiro) : Nat × Xoroshiro :=
  t.pools.foldl (fun acc p =>
    let (n, r) := p.stackCount context acc.2
    (acc.1 + n, r)) (0, r)

/-- `LootTable.getRandomItems`: the stacks, drawing from the table's sequence exactly as
`stackCount` does. -/
def drops (t : ChanceLoot) (context : LootContext) (r : Xoroshiro) :
    List LootStack × Xoroshiro :=
  t.pools.foldl (fun acc p =>
    let (s, r) := p.drops context acc.2
    (acc.1 ++ s, r)) ([], r)

end ChanceLoot

end Redstone
