import Redstone.Theorems.ContainerSignal.BarrelFilling
import Redstone.Theorems.ContainerSignal.DropperHopperPulse
import Redstone.Theorems.ContainerSignal.DropperPair
import Redstone.Theorems.ContainerSignal.DropperTFF
import Redstone.Theorems.ContainerSignal.Fullness
import Redstone.Theorems.ContainerSignal.HopperClock
import Redstone.Theorems.ContainerSignal.ItemCounter
import Redstone.Theorems.ContainerSignal.ItemSorter
import Redstone.Theorems.ContainerSignal.ItemSorter41

/-!
# Circuits built on the signal of a container

The circuits whose working part is a comparator that measures how full a container is. The
signal itself, as a function of the contents, is in `Redstone/Lemmas/ContainerSignal.lean`:
the closed form `14 * items / (stackSize * slots)`, rounded down, plus one, and the tables of
how many items give which signal for hoppers, chests, double chests, droppers and furnaces.

* `Fullness`: a comparator behind a chest, a double chest, a barrel, a dropper, a hopper and a
  furnace. The signal for ten contents, equal to the closed form; for ever for the containers
  that are not ticked.
* `BarrelFilling`: a hopper, a barrel, a comparator. The barrel is followed game tick by game
  tick from 122 to 125 items; the signal goes from 1 to 2 two game ticks after the 124th item,
  and stays for ever.
* `ItemCounter`: hopper, comparator, two pieces of dust, lamp. The lamp lights two game ticks
  after the 23rd item arrives, and not with 22.
* `ItemSorter`: two cells of the hopper item filter (18 + 4 items, reacts to the signal 2).
  One item unlocks the lower hopper for six game ticks and exactly one item leaves; the
  neighbouring cell is not triggered; the sorter returns to rest; an item that is not sorted
  passes. With the storage of a cell full, its filter reaches the signal 3, and the
  neighbouring cell is triggered and loses its filter items.
* `ItemSorter41`: two cells of the filter with 41 + 4 items and one more piece of dust, which
  reacts to the signal 3. One item is sorted, and the neighbouring cell is not triggered by
  the signal 3.
* `HopperClock`: Etho's hopper clock. The period is 14, 20 and 36 game ticks for 1, 2 and 3
  items; a cycle certificate up to the random number generator.
* `DropperHopperPulse`: dropper into hopper into dropper. One comparator pulse of seven game
  ticks per rising edge, whatever the length of the input.
* `DropperPair`: two droppers facing each other. A common trigger always leaves the item in
  the same dropper: not a T flip-flop.
* `DropperTFF`: two droppers facing each other, the trigger of the second one gated by a
  repeater that the comparator locks. A pulse of four game ticks moves the item to the other
  dropper, from either state; both states are quiescent.

## Not yet proved

* **The dropper T flip-flop for other pulses.** Two droppers with a common trigger, the layout
  that catalogues list, do not toggle (`DropperPair`). `DropperTFF` toggles for a pulse of four
  game ticks; a pulse that is still on when the comparator has seen the item leave (six game
  ticks) moves the item back, so a button needs a pulse shortener in front. That any number
  of pulses alternates the state is not proved: the levels after a pulse agree with the other
  state in blocks, item and comparator output, not in game time and random number generator.
* **The item sorter while a filter fills up**, and the signal 4 of the 41 + 4 layout. The
  level with a full storage in `ItemSorter` is loaded raw at 45 items.
* **The hopper clock for ever and for any number of items.** The cycle certificate is one
  period, and it holds up to the random number generator, which every piston movement
  advances; the general theorem `Rules.periodic_of_shiftInvariant` asks for an equation of
  whole levels and does not apply. `Level.shift` does not move the times hoppers record;
  `HopperClock.later` is the local extension. `Redstone/Lemmas/ShiftInvariant.lean` proves
  that a game tick commutes with the time shift for the pistons, the comparator, the dust
  and the repeaters of this clock, and `Redstone/Lemmas/ShiftInvariant/Hopper.lean` proves it
  for hoppers and containers among blocks that do nothing (the two hoppers alone run for
  ever: `Hopper/ForeverBounce.lean`). For the level with both it is not proved, and the method
  cannot prove it as the model stands: the class of levels would have to protect the cells of
  the hoppers, and at the bound of the nesting depth `Behaviour.exhausted.updateShape` replaces
  a block by a copy of its neighbour, so that no such class is kept. The top of `Hopper.lean`
  has the argument. The same holds for **the item sorter** (that it returns to its locked
  state after every item, for any number of items) and for **the dropper T flip-flop for
  ever**; the dropper besides chooses its slot by a random number, and a statement up to the
  random number generator would need a class of levels that keeps "at most one filled slot".
* **A barrel for every number of items.** `BarrelFilling` follows a barrel under a hopper game
  tick by game tick, through the step of its signal from 1 to 2 at the 124th item, and
  `Fullness.barrel_reads` reads a full one. The signal as a function of a variable number of
  items is the formula of `Redstone/Lemmas/ContainerSignal.lean`, not a theorem about a run.
* **Items that arrive as entities** (dropped into a hopper, water streams, minecarts with
  hoppers or chests): entity motion is `Float`, which the kernel does not evaluate.
* **The pulse extender** with several items in the dropper, which needs a clock at the
  dropper.
-/
