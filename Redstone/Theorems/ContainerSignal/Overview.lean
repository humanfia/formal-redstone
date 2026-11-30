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

## The headline: Etho's hopper clock

`HopperClock` is **Etho's hopper clock**, the community design: two hoppers that point into
each other, a comparator reading each of them, and two sticky pistons that move one block of
redstone over whichever hopper is to be locked. The period is 14, 20 and 36 game ticks for 1,
2 and 3 items, proved game tick by game tick over two periods, with a cycle certificate of
one period up to the random number generator (every piston stroke draws a number for its
sound). That it runs **for ever** is not proved; why is under "Not yet proved" below.

`ForeverHopperClock` is **not** Etho's clock and not a clock players build: two hoppers that
pass their items to and fro and one comparator that reads one of them, without pistons. It is
proved for ever (for 1, 2 and 3 items), but its lamp blinks with one item only; with two and
three items it stays lit while the items go round. It is kept as the smallest level of hoppers
next to a comparator that reacts, not as the clock of this directory.

## The files

* `HopperClock`: Etho's hopper clock (above).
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
* `ForeverItemSorter`: the same sorter does the same to an item at any game time, and stays
  locked for ever after it.
* `ItemSorter41`: two cells of the filter with 41 + 4 items and one more piece of dust, which
  reacts to the signal 3. One item is sorted, and the neighbouring cell is not triggered by
  the signal 3.
* `ForeverHopperClock`: the clock without pistons (above), for ever.
* `DropperHopperPulse`: dropper into hopper into dropper. One comparator pulse of seven game
  ticks per rising edge, whatever the length of the input.
* `DropperPair`: two droppers facing each other. A common trigger always leaves the item in
  the same dropper: not a T flip-flop.
* `DropperTFF`: two droppers facing each other, the trigger of the second one gated by a
  repeater that the comparator locks. A pulse of four game ticks moves the item to the other
  dropper, from either state; both states are quiescent.

## Not yet proved

* **Etho's hopper clock for ever.** A statement for ever needs a class of levels on which a
  game tick commutes with the time shift up to the random number generator and which the game
  tick keeps. The classes of `Redstone/Lemmas/ShiftInvariant` have either pistons and no
  containers (`Calm`) or containers and no pistons (`Joint`, `Kinds.solid`). Two things stand
  between them:
  1. *What the structure resolver lists.* A piston writes blocks to the positions the resolver
     computes. This is now proved (`Redstone/Lemmas/ShiftInvariant/PistonResolve.lean`,
     `PistonMotion.resolve_closed` and `resolve_containerFree`): on a level without slime and
     honey, which every level of the classes is (`ShiftInvariant.noSticky_of_joint`), every
     block to push can be pushed and lands in a listed or empty cell, every block to destroy is
     one pistons break, the head of an extending piston goes into a listed or empty cell, and
     none of these cells holds a container.
  2. *The retraction.* A piston that retracts removes the block in front of it
     (`PistonBaseBlock.triggerEvent`) without asking the resolver, and the piston that does it
     is whichever piston stands at the position of the block event when the event runs, with
     its facing of that moment; a retracting piston also takes its new facing from the data of
     the event. A retracted piston may face a hopper (another piston may have pushed it
     there), and a block event to retract that was queued in the same game tick for a piston
     destroyed meanwhile would then remove the hopper. So a class that is kept by the game tick
     must constrain the pistons at positions *together with* the queue of block events. The
     classes are stated position by position (`Is`, `BEat`) and say nothing of block events,
     and the hooks of the behaviours (`HooksOK.triggerEvent`) are not given the event. One way
     is to give the events to the classes throughout, which touches `Kinds`, `Is`, `BEat`,
     `Joint` and `HooksOK`. A smaller extension may do for Etho's clock, whose pistons never
     move and are never destroyed: a field of `Kinds` that fixes the facing of the piston at
     each position, and a condition on the queue that every event to a piston carries in its
     data the facing of the piston at its own position (so the removed block is always the
     block in front of a piston that stays where it is). That was not tried; how far it reaches
     into `HooksOK` and the step lemmas of the framework is not known. Neither is done here, so
     the clock keeps its certificates of one period.
* **The dropper T flip-flop for ever.** Droppers that fire are in none of the classes
  (`NoDispensers`). A dropper chooses its slot by a random number; with one filled slot the
  choice is forced whatever the state of the generator
  (`Component.Dispenser.getRandomSlot_single` in `Redstone/Lemmas/Dropper.lean`), so a
  statement up to the generator needs a class that keeps "at most one filled slot" in every
  dropper. That is not a property of one block entity that the game tick keeps: a dropper
  with one filled slot that receives an item it cannot stack onto that slot (another kind of
  item, or onto a full stack) puts it into another slot. Whether that can happen depends on
  how many items there are in the whole level (in `DropperTFF` there is one), a count over all
  containers that every transfer keeps only because it removes an item before it adds it; the
  lemmas of the framework prove each operation for an arbitrary stack and do not record that.
  So the step does not commute with the shift up to the generator on any class proved here,
  and `DropperTFF` states one pulse from each state.
* **The item sorter for any number of items.** `ForeverItemSorter.lean` proves that the
  sorter does the same to an item whenever it arrives, and that it stays locked for ever after.
  That it returns to its locked state after every item, for any number of items, is not
  proved: after an item the chest holds one more, so the sorter is not the sorter before it
  moved on in time. What is needed is that a game tick commutes with "more items in the chest"
  on the levels of the run: a second relation between levels, besides the time shift, for
  which the framework of `Redstone/Lemmas/ShiftInvariant` (which is built for the time shift
  only) would have to be written again; a hopper that pushes into the chest does look at what
  it holds (the stack it adds to and whether a slot is full), so the relation holds only below
  the capacity of the chest. Following every number of items up to the 1728 a chest takes, one
  round of 16 game ticks after the other, is some 27 000 game ticks of the kernel; that bounded
  evaluation would belong in the library `RedstoneExhaustive` (built by hand, outside the
  default build) and was not tried. Another way, also not tried, is a sorter whose storage
  does not fill: the hopper line under the filter ending in a sink that takes items without
  bound, so the level after an item is the level before it moved on in time, and the
  time-shift classes could apply, but only once they cover such a sink (every container they
  cover now has a capacity).
* **A barrel for every number of items.** `BarrelFilling` follows a barrel under a hopper game
  tick by game tick, through the step of its signal from 1 to 2 at the 124th item, and
  `Fullness.barrel_reads` reads a full one. The signal as a function of a variable number of
  items is the formula of `Redstone/Lemmas/ContainerSignal.lean`, not a theorem about a run.
* **Items that arrive as entities** (dropped into a hopper, water streams, minecarts with
  hoppers or chests): entity motion is `Float`, which the kernel does not evaluate.
* **The pulse extender** with several items in the dropper, which needs a clock at the
  dropper.
-/
