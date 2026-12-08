import Redstone.Props.Theorems.ContainerSignal.ItemSorter

/-!
# The hopper item sorter with a filter of 41 + 4 items

The item filter in its most common filling: 41 pieces of the item to sort and one filler item
in each of the other four slots of the filter hopper. These 45 items give the signal 2, and
one more item gives 3 (`ItemSorter.filter_signal`; a hopper gives 2 from 23 items and 3 from
46). So this sorter must react to the signal 3 and not to 2: it has one more piece of dust
between the comparator and the block the repeater reads than the sorter of `ItemSorter`, whose
filter holds 18 + 4 items and which reacts to 2.

One cell, seen from the side, `x` to the right. The cells stand next to each other along `z`,
and the dust of neighbouring cells is connected:

```
y =  3:      T   .   .   .   .      T: transport hopper, points north along the line of cells
y =  2:      F   C   d   d   .      F: filter hopper, points east (at the comparator)
y =  1:  c   L   S   S   S   d      C: comparator reading F;  d: dust, the third one lower
y =  0:      .   t   S   R   S      c: chest;  L: lower hopper, points west into the chest
y = -1:      .   .   .   S   .      t: torch on the west side of the stone at x = 2
x:      -1   0   1   2   3   4      R: repeater (delay 1) reading the stone under the third dust
```

The torch stands under the stone block that carries the comparator. Lit, it powers that block,
and the block locks the lower hopper next to it. At rest the comparator gives 2, the three
pieces of dust have power 2, 1 and 0, the repeater is off and the torch is lit. A 46th item
raises the signal to 3 and the dust to 3, 2 and 1; the repeater picks the 1 up through the
block under the third dust and powers the block the torch is on; the torch goes out, and the
lower hopper pulls one item out of the first slot of the filter.

The level has two cells, as in `ItemSorter`: the cell at `z = 0` sorts redstone, the cell at
`z = 1` sorts iron ingots, and the transport hoppers point north.

What is proved (all times are game ticks; 1 redstone tick is 2 game ticks):

* `start`, `rest_holds`: with 45 items in each filter the comparators give 2, the lower
  hoppers are locked, and four game ticks change nothing.
* `one_item_sorted`: one piece of redstone in the line. Game tick 1: it is in the filter (46
  items). Game tick 3: the comparator gives 3, the dust has power 3, 2 and 1. Game tick 5: the
  repeater is on. Game tick 7: the torch is out, the lower hopper is unlocked and takes one
  item. Game tick 9: the comparator is back at 2. Game tick 11: the repeater is off. Game tick
  13: the torch is lit and the lower hopper locked again, six game ticks after it took the
  item. **Exactly one item has left the filter.**
* `neighbour_not_triggered`: **at the signal 3 the neighbouring cell does not react.** Its dust
  stays at 2, 1 and 0 although it is connected to dust of power 3, 2 and 1; its repeater stays
  off, its torch lit and its lower hopper locked, after every game tick of the run.
* `back_at_rest`: after 16 game ticks every block of both cells is as it was at the start and
  nothing is scheduled; the item is in the lower hopper, which is locked.

Hoppers are ticking block entities that record the game time, so no level here is quiescent:
every statement is about a bounded run. The level is loaded raw; the dust shapes and powers,
the lit torches, the locked lower hoppers and the comparator outputs are those the model
settles in when the redstone is placed block by block next to the filled filter hoppers.

## Not proved

* The signal 4 (69 items in a filter), at which the neighbouring cell of this layout would be
  triggered: one transport line does not fill a filter that the lower hopper drains. The
  corresponding statement for the 18 + 4 layout, where it is the signal 3, is
  `ItemSorter.overflow_triggers_neighbour`.
* Two items one after the other, and an item that is not sorted: proved for the 18 + 4 layout
  in `ItemSorter` only.
-/

set_option Elab.async false

-- The theorems are conjunctions of many equations between tuples, and the instance that
-- decides such an equation is large.
set_option synthInstance.maxSize 100000

namespace Redstone.Theorems.ContainerSignal.ItemSorter41

open ItemSorter (transport filter lower chest comparator filterItems chestCount output
  repeaterBlock)

/-- The first piece of dust of the cell at `z`, in front of the comparator. -/
def dust1 (z : ℤ) : Pos := ⟨2, 2, z⟩

/-- The second piece of dust of the cell at `z`, on the same level. -/
def dust2 (z : ℤ) : Pos := ⟨3, 2, z⟩

/-- The third piece of dust of the cell at `z`, one block lower, on the block the repeater
reads. -/
def dust3 (z : ℤ) : Pos := ⟨4, 1, z⟩

/-- The repeater of the cell at `z`. -/
def repeater (z : ℤ) : Pos := ⟨3, 0, z⟩

/-- The torch of the cell at `z`, under the block that carries the comparator. -/
def torch (z : ℤ) : Pos := ⟨1, 0, z⟩

/-- The blocks of the cell at `z`, without its three pieces of dust: the three hoppers and the
chest, the comparator on its block, the blocks under the first and the second dust, the block
under the third dust, the repeater on its floor, the block the repeater powers and the torch
on its side. -/
def cellBlocks (z : ℤ) : List (Pos × Block) :=
  [(transport z, .hopper ⟨true, .north⟩), (filter z, .hopper ⟨true, .east⟩),
    (lower z, .hopper ⟨false, .west⟩), (chest z, .chest ⟨.west, .single, false⟩),
    (⟨1, 1, z⟩, .plain .stone), (⟨2, 1, z⟩, .plain .stone), (⟨3, 1, z⟩, .plain .stone),
    (⟨4, 0, z⟩, .plain .stone), (⟨3, -1, z⟩, .plain .stone), (⟨2, 0, z⟩, .plain .stone),
    (comparator z, .comparator ⟨.west, .compare, true⟩),
    (repeater z, repeaterBlock false),
    (torch z, .redstoneWallTorch ⟨.west, true⟩)]

/-- Two cells of the sorter at rest, with `items` in the transport hopper of the cell at
`z = 1`. -/
def sorter (items : Inventory) : Level :=
  .ofCells (cellBlocks 1 ++ cellBlocks 0 ++ [
      (dust1 0, .redstoneWire ⟨.side, .none, 2, .side, .side⟩),
      (dust2 0, .redstoneWire ⟨.side, .none, 1, .side, .side⟩),
      (dust3 0, .redstoneWire ⟨.none, .none, 0, .side, .up⟩),
      (dust1 1, .redstoneWire ⟨.side, .side, 2, .none, .side⟩),
      (dust2 1, .redstoneWire ⟨.side, .side, 1, .none, .side⟩),
      (dust3 1, .redstoneWire ⟨.none, .side, 0, .none, .up⟩),
      (⟨0, 3, -1⟩, .plain .stone)])
    [(filter 0, .hopper { items := filterItems "minecraft:redstone" 41 }),
      (filter 1, .hopper { items := filterItems "minecraft:iron_ingot" 41 }),
      (transport 1, .hopper { items := items }),
      (comparator 0, .comparator { output := 2 }), (comparator 1, .comparator { output := 2 })]

/-- Where the items of the cell at `z` are: the numbers of items in its transport hopper, its
filter hopper, its lower hopper and its chest; `none` unless the four are there. -/
def items (l : Level) (z : ℤ) : Option (ℕ × ℕ × ℕ × ℕ) := do
  return (← l.itemCount (transport z), ← l.itemCount (filter z), ← l.itemCount (lower z),
    ← chestCount l (chest z))

/-- The redstone of the cell at `z`: the output of the comparator, the power of the three
pieces of dust, whether the repeater is on, whether the torch is lit, and whether the lower
hopper is enabled (not locked); `none` unless the comparator, the dust, the repeater, the
torch and the lower hopper are in their places. -/
def redstone (l : Level) (z : ℤ) : Option (ℕ × ℕ × ℕ × ℕ × Bool × Bool × Bool) :=
  match l.blockAt (comparator z), l.blockAt (dust1 z), l.blockAt (dust2 z),
    l.blockAt (dust3 z), l.blockAt (repeater z), l.blockAt (torch z), l.blockAt (lower z) with
  | .comparator _, .redstoneWire a, .redstoneWire b, .redstoneWire c, .repeater _,
      .redstoneWallTorch _, .hopper _ => do
    return (← output l (comparator z), a.power.val, b.power.val, c.power.val,
      l.blockAt (repeater z) == repeaterBlock true,
      l.blockAt (torch z) == .redstoneWallTorch ⟨.west, true⟩,
      l.blockAt (lower z) == .hopper ⟨true, .west⟩)
  | _, _, _, _, _, _, _ => none

/-- The sorter with nothing in the transport hoppers. -/
def idleSorter : Level := sorter (Inventory.empty 5)

/-- The sorter with one piece of redstone in the transport hopper of the cell at `z = 1`. -/
def circuit : Level := sorter ((Inventory.empty 5).setItem 0 (.of "minecraft:redstone" 1))

/-- Four game ticks without input. -/
def idleSchedule : Schedule := .idle 4

/-- 16 game ticks without input. -/
def schedule : Schedule := .idle 16

checkpoints idle := idleSchedule from idleSorter
checkpoints state := schedule from circuit

/-- At the start each filter holds 45 items, the comparators give 2, the dust has power 2, 1
and 0, the repeaters are off, the torches are lit and the lower hoppers are locked; the piece
of redstone is in the transport hopper at `z = 1`; nothing is scheduled. -/
theorem start :
    items circuit 0 = some (0, 45, 0, 0) ∧
      redstone circuit 0 = some (2, 2, 1, 0, false, true, false) ∧
      items circuit 1 = some (1, 45, 0, 0) ∧
      redstone circuit 1 = some (2, 2, 1, 0, false, true, false) ∧
      circuit.pending = [] := by
  circuit_decide

assert_standard_axioms start

/-- **The sorter at rest stays at rest.** With nothing in the transport line, after each of
four game ticks both filters hold their 45 items, both lower hoppers are empty and locked, and
the redstone of both cells is as it was; nothing is scheduled. -/
theorem rest_holds :
    items (rules.runSchedule (idleSchedule.take 1) idleSorter) 0 = some (0, 45, 0, 0) ∧
      redstone (rules.runSchedule (idleSchedule.take 1) idleSorter) 0 =
        some (2, 2, 1, 0, false, true, false) ∧
      items (rules.runSchedule (idleSchedule.take 1) idleSorter) 1 = some (0, 45, 0, 0) ∧
      redstone (rules.runSchedule (idleSchedule.take 1) idleSorter) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      items (rules.runSchedule (idleSchedule.take 2) idleSorter) 0 = some (0, 45, 0, 0) ∧
      redstone (rules.runSchedule (idleSchedule.take 2) idleSorter) 0 =
        some (2, 2, 1, 0, false, true, false) ∧
      items (rules.runSchedule (idleSchedule.take 2) idleSorter) 1 = some (0, 45, 0, 0) ∧
      redstone (rules.runSchedule (idleSchedule.take 2) idleSorter) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      items (rules.runSchedule (idleSchedule.take 3) idleSorter) 0 = some (0, 45, 0, 0) ∧
      redstone (rules.runSchedule (idleSchedule.take 3) idleSorter) 0 =
        some (2, 2, 1, 0, false, true, false) ∧
      items (rules.runSchedule (idleSchedule.take 3) idleSorter) 1 = some (0, 45, 0, 0) ∧
      redstone (rules.runSchedule (idleSchedule.take 3) idleSorter) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      items (rules.runSchedule (idleSchedule.take 4) idleSorter) 0 = some (0, 45, 0, 0) ∧
      redstone (rules.runSchedule (idleSchedule.take 4) idleSorter) 0 =
        some (2, 2, 1, 0, false, true, false) ∧
      items (rules.runSchedule (idleSchedule.take 4) idleSorter) 1 = some (0, 45, 0, 0) ∧
      redstone (rules.runSchedule (idleSchedule.take 4) idleSorter) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      (rules.runSchedule (idleSchedule.take 4) idleSorter).pending = [] ∧
      (rules.runSchedule (idleSchedule.take 4) idleSorter).overflow = false := by
  rw [idle_run_1, idle_run_2, idle_run_3, idle_run_4]
  circuit_decide

assert_standard_axioms rest_holds

/-- **One item is sorted.** The piece of redstone is in the filter after game tick 1 (46
items). The comparator gives 3 after game tick 3, and the dust has power 3, 2 and 1. The
repeater is on after game tick 5. After game tick 7 the torch is out, the lower hopper is
unlocked and has taken one item: the filter is back at 45. The comparator is back at 2 after
game tick 9, the repeater off after game tick 11, and after game tick 13 the torch is lit and
the lower hopper locked, with the one item in it. Each pair of lines is the state after one
game tick: where the items of the cell are (transport, filter, lower hopper, chest), and its
redstone (comparator output, first, second and third dust, repeater on, torch lit, lower
hopper unlocked). -/
theorem one_item_sorted :
    items (rules.runSchedule (schedule.take 1) circuit) 0 = some (0, 46, 0, 0) ∧
      redstone (rules.runSchedule (schedule.take 1) circuit) 0 =
        some (2, 2, 1, 0, false, true, false) ∧
      items (rules.runSchedule (schedule.take 2) circuit) 0 = some (0, 46, 0, 0) ∧
      redstone (rules.runSchedule (schedule.take 2) circuit) 0 =
        some (2, 2, 1, 0, false, true, false) ∧
      items (rules.runSchedule (schedule.take 3) circuit) 0 = some (0, 46, 0, 0) ∧
      redstone (rules.runSchedule (schedule.take 3) circuit) 0 =
        some (3, 3, 2, 1, false, true, false) ∧
      items (rules.runSchedule (schedule.take 4) circuit) 0 = some (0, 46, 0, 0) ∧
      redstone (rules.runSchedule (schedule.take 4) circuit) 0 =
        some (3, 3, 2, 1, false, true, false) ∧
      items (rules.runSchedule (schedule.take 5) circuit) 0 = some (0, 46, 0, 0) ∧
      redstone (rules.runSchedule (schedule.take 5) circuit) 0 =
        some (3, 3, 2, 1, true, true, false) ∧
      items (rules.runSchedule (schedule.take 6) circuit) 0 = some (0, 46, 0, 0) ∧
      redstone (rules.runSchedule (schedule.take 6) circuit) 0 =
        some (3, 3, 2, 1, true, true, false) ∧
      items (rules.runSchedule (schedule.take 7) circuit) 0 = some (0, 45, 1, 0) ∧
      redstone (rules.runSchedule (schedule.take 7) circuit) 0 =
        some (3, 3, 2, 1, true, false, true) ∧
      items (rules.runSchedule (schedule.take 8) circuit) 0 = some (0, 45, 1, 0) ∧
      redstone (rules.runSchedule (schedule.take 8) circuit) 0 =
        some (3, 3, 2, 1, true, false, true) ∧
      items (rules.runSchedule (schedule.take 9) circuit) 0 = some (0, 45, 1, 0) ∧
      redstone (rules.runSchedule (schedule.take 9) circuit) 0 =
        some (2, 2, 1, 0, true, false, true) ∧
      items (rules.runSchedule (schedule.take 10) circuit) 0 = some (0, 45, 1, 0) ∧
      redstone (rules.runSchedule (schedule.take 10) circuit) 0 =
        some (2, 2, 1, 0, true, false, true) ∧
      items (rules.runSchedule (schedule.take 11) circuit) 0 = some (0, 45, 1, 0) ∧
      redstone (rules.runSchedule (schedule.take 11) circuit) 0 =
        some (2, 2, 1, 0, false, false, true) ∧
      items (rules.runSchedule (schedule.take 12) circuit) 0 = some (0, 45, 1, 0) ∧
      redstone (rules.runSchedule (schedule.take 12) circuit) 0 =
        some (2, 2, 1, 0, false, false, true) ∧
      items (rules.runSchedule (schedule.take 13) circuit) 0 = some (0, 45, 1, 0) ∧
      redstone (rules.runSchedule (schedule.take 13) circuit) 0 =
        some (2, 2, 1, 0, false, true, false) ∧
      items (rules.runSchedule (schedule.take 14) circuit) 0 = some (0, 45, 1, 0) ∧
      redstone (rules.runSchedule (schedule.take 14) circuit) 0 =
        some (2, 2, 1, 0, false, true, false) ∧
      items (rules.runSchedule (schedule.take 15) circuit) 0 = some (0, 45, 1, 0) ∧
      redstone (rules.runSchedule (schedule.take 15) circuit) 0 =
        some (2, 2, 1, 0, false, true, false) ∧
      items (rules.runSchedule (schedule.take 16) circuit) 0 = some (0, 45, 1, 0) ∧
      redstone (rules.runSchedule (schedule.take 16) circuit) 0 =
        some (2, 2, 1, 0, false, true, false) ∧
      (rules.runSchedule (schedule.take 16) circuit).overflow = false := by
  rw [state_run_1, state_run_2, state_run_3, state_run_4, state_run_5, state_run_6,
    state_run_7, state_run_8, state_run_9, state_run_10, state_run_11, state_run_12,
    state_run_13, state_run_14, state_run_15, state_run_16]
  circuit_decide

assert_standard_axioms one_item_sorted

/-- **At the signal 3 the neighbouring cell is not triggered.** While the cell at `z = 0`
sorts its item, with its comparator at 3 and its dust at power 3, 2 and 1, the redstone of the
cell at `z = 1` stays as it is after every game tick: comparator 2, dust 2, 1 and 0, repeater
off, torch lit, lower hopper locked; and its filter keeps its 45 items. -/
theorem neighbour_not_triggered :
    redstone (rules.runSchedule (schedule.take 1) circuit) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      redstone (rules.runSchedule (schedule.take 2) circuit) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      redstone (rules.runSchedule (schedule.take 3) circuit) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      redstone (rules.runSchedule (schedule.take 4) circuit) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      redstone (rules.runSchedule (schedule.take 5) circuit) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      redstone (rules.runSchedule (schedule.take 6) circuit) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      redstone (rules.runSchedule (schedule.take 7) circuit) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      redstone (rules.runSchedule (schedule.take 8) circuit) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      redstone (rules.runSchedule (schedule.take 9) circuit) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      redstone (rules.runSchedule (schedule.take 10) circuit) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      redstone (rules.runSchedule (schedule.take 11) circuit) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      redstone (rules.runSchedule (schedule.take 12) circuit) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      redstone (rules.runSchedule (schedule.take 13) circuit) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      redstone (rules.runSchedule (schedule.take 14) circuit) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      redstone (rules.runSchedule (schedule.take 15) circuit) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      redstone (rules.runSchedule (schedule.take 16) circuit) 1 =
        some (2, 2, 1, 0, false, true, false) ∧
      items (rules.runSchedule (schedule.take 16) circuit) 1 = some (0, 45, 0, 0) := by
  rw [state_run_1, state_run_2, state_run_3, state_run_4, state_run_5, state_run_6,
    state_run_7, state_run_8, state_run_9, state_run_10, state_run_11, state_run_12,
    state_run_13, state_run_14, state_run_15, state_run_16]
  circuit_decide

assert_standard_axioms neighbour_not_triggered

/-- The positions of all blocks of the two cells. -/
def positions : List Pos :=
  ([0, 1] : List ℤ).flatMap fun z => (cellBlocks z).map (·.1) ++ [dust1 z, dust2 z, dust3 z]

/-- **The sorter is back at rest.** After the 16 game ticks every block of both cells is the
block it was at the start, the comparator of the sorting cell has output 2, nothing is
scheduled, and exactly one item has left the filter: it is in the lower hopper. -/
theorem back_at_rest :
    (rules.runSchedule schedule circuit).blocksAt positions = circuit.blocksAt positions ∧
      output (rules.runSchedule schedule circuit) (comparator 0) = some 2 ∧
      (rules.runSchedule schedule circuit).pending = [] ∧
      items (rules.runSchedule schedule circuit) 0 = some (0, 45, 1, 0) ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [state_run]
  circuit_decide

assert_standard_axioms back_at_rest

end Redstone.Theorems.ContainerSignal.ItemSorter41
