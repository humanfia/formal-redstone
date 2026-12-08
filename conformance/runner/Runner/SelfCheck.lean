import Runner.Json

/-!
# Self-check: the signal of a container

The model computes the signal a comparator reads from a container with exact arithmetic that
is rounded to single precision after each operation (`Container.redstoneSignal`), so that the
kernel can evaluate it. The check below compares it with the same computation done in
`Float32`, as the game does it (`runner --self-check`).
-/

open Redstone

namespace Runner

/-- `AbstractContainerMenu.getRedstoneSignalFromContainer` computed in `Float32`, as the model
did before it was made exact. Only the self-check uses it. -/
def redstoneSignalF32 (items : Inventory) (limit : Nat := 99) : Nat :=
  let total : Float32 := items.foldl (init := 0) fun acc s =>
    if s.isEmpty then acc
    else acc + s.count.toFloat32 / (s.containerMaxStackSize limit).toFloat32
  let total := total / items.length.toFloat32
  -- `Mth.lerpDiscrete(totalPercent, 0, 15)`
  (total * 14).floor.toUInt32.toNat + (if total > 0 then 1 else 0)

/-- The numbers of slots the containers of the game have. -/
def containerSizes : List Nat := [1, 3, 5, 9, 27, 54]

/-- A stack of `count` items that stacks up to `max`. -/
def stackOf (count max : Nat) : ItemStack :=
  { id := "minecraft:redstone", count
    components := [("minecraft:max_stack_size", toString max)] }

/-- Every container with one stack in its first slot: `count ≤ max ≤ 99`, in each size. -/
def singleSlotCases : List (Inventory × Nat) := Id.run do
  let mut out := []
  for slots in containerSizes do
    for max in List.range 100 do
      for count in List.range (max + 1) do
        if count > 0 then
          out := ((Inventory.empty slots).setItem 0 (stackOf count max), 99) :: out
  return out

/-- A step of a linear congruential generator (the constants of Knuth's MMIX). -/
def nextSeed (seed : UInt64) : UInt64 := seed * 6364136223846793005 + 1442695040888963407

/-- A number below `bound` from the high bits of the seed. -/
def below (seed : UInt64) (bound : Nat) : Nat := (seed >>> 33).toNat % bound

/-- Inventories filled by a fixed generator: each slot is empty or holds a stack whose greatest
size is 1, 16, 64 or any number up to 99, with any count up to that size; the container's own
limit is 99, 64 or 1. The same inventories every run. -/
def randomCases (n : Nat) : List (Inventory × Nat) := Id.run do
  let mut seed : UInt64 := 20261128
  let mut out := []
  for _ in List.range n do
    seed := nextSeed seed
    let slots := containerSizes.getD (below seed containerSizes.length) 1
    seed := nextSeed seed
    let limit := [99, 99, 64, 1].getD (below seed 4) 99
    let mut items : Inventory := []
    for _ in List.range slots do
      seed := nextSeed seed
      let kind := below seed 6
      seed := nextSeed seed
      let max :=
        match kind with
        | 0 => 1
        | 1 => 16
        | 2 | 3 => 64
        | _ => below seed 99 + 1
      seed := nextSeed seed
      let count := below seed max + 1
      seed := nextSeed seed
      -- One slot in four is empty, and some containers are full to the brim.
      let stack :=
        if below seed 4 = 0 then ItemStack.empty
        else if below seed 4 = 1 then stackOf max max
        else stackOf count max
      items := stack :: items
    out := (items, limit) :: out
  return out

/-- Compares the two computations of the container signal. Returns the number of cases and
the ones on which they differ. -/
def signalSelfCheck (_ : Unit) : Nat × List String :=
  let cases := singleSlotCases ++ randomCases 20000
  let bad := cases.filterMap fun (items, limit) =>
    let exact := Component.Container.redstoneSignal items limit
    let float := redstoneSignalF32 items limit
    if exact = float then none
    else
      let slots := items.map fun s => (s.count, s.containerMaxStackSize limit)
      some s!"limit {limit}, slots {slots}: exact {exact}, Float32 {float}"
  (cases.length, bad)

end Runner
