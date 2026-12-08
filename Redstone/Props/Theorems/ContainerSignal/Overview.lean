import Redstone.Props.Theorems.ContainerSignal.BarrelFilling
import Redstone.Props.Theorems.ContainerSignal.DropperHopperPulse
import Redstone.Props.Theorems.ContainerSignal.DropperPair
import Redstone.Props.Theorems.ContainerSignal.DropperTFF
import Redstone.Props.Theorems.ContainerSignal.Fullness
import Redstone.Props.Theorems.ContainerSignal.HopperClock
import Redstone.Props.Theorems.ContainerSignal.ItemCounter
import Redstone.Props.Theorems.ContainerSignal.ItemSorter
import Redstone.Props.Theorems.ContainerSignal.ItemSorter41

/-!
# Circuits built on the signal of a container

The circuits whose working part is a comparator that measures how full a container is. The
signal itself, as a function of the contents, is in `Redstone/Props/Lemmas/ContainerSignal.lean`:
the closed form `14 * items / (stackSize * slots)`, rounded down, plus one, and the tables of
how many items give which signal for hoppers, chests, double chests, droppers and furnaces.

## The headline: Etho's hopper clock

`HopperClock` is **Etho's hopper clock**, the community design: two hoppers that point into
each other, a comparator reading each of them, and two sticky pistons that move one block of
redstone over whichever hopper is to be locked. The period is 14, 20 and 36 game ticks for 1,
2 and 3 items, proved game tick by game tick over two periods, with a cycle certificate of
one period up to the random number generator (every piston stroke draws a number for its
sound). That it runs **for ever** is not proved; why is under "Not yet proved" below. That it
keeps its period for some 10 000 game ticks is proved by evaluation, outside the default build
(`Redstone/Props/Exhaustive/HopperClock/Runs.lean`).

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
* Outside the default build, `Redstone/Props/Exhaustive/ItemSorter`: the same sorter fed one item
  per round of 16 game ticks is locked again, with its filter unchanged and `n` items stored, after
  each of the 1729 items it takes until its chest is full.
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
  dropper, from either state; both states are quiescent. Outside the default build,
  `Redstone/Props/Exhaustive/DropperTFF`: it toggles on each of its first 2048 pulses.

## Not yet proved

* **Etho's hopper clock for ever.** A statement for ever needs a class of levels on which a
  game tick commutes with the time shift up to the random number generator and which the game
  tick keeps. The classes of `Redstone/Props/Lemmas/ShiftInvariant` have either pistons and no
  containers (`Calm`) or containers and no pistons (`Joint`, `Kinds.solid`). Two things stand
  between them; the first is settled:
  1. *What the structure resolver lists.* A piston writes blocks to the positions the resolver
     computes. This is proved (`Redstone/Props/Lemmas/ShiftInvariant/PistonResolve.lean`,
     `PistonMotion.resolve_closed` and `resolve_containerFree`): on a level without slime and
     honey, which every level of the classes is (`ShiftInvariant.noSticky_of_joint`), every
     block to push can be pushed and lands in a listed or empty cell, every block to destroy is
     one pistons break, the head of an extending piston goes into a listed or empty cell, and
     none of these cells holds a container.
  2. *The retraction.* A piston that retracts removes the block in front of it
     (`PistonBaseBlock.triggerEvent`) without asking the resolver, and the piston that does it
     is whichever piston stands at the position of the block event when the event runs, with
     its facing of that moment; a retracting piston also takes its new facing from the data of
     the block event. A retracted piston may face a hopper (another piston may have pushed it
     there), and a block event to retract that was queued in the same game tick for a piston
     destroyed meanwhile would then remove the hopper. So a class that the game tick keeps must
     constrain the pistons at positions *together with* the queue of block events, which the
     classes, stated position by position (`Is`, `BEat`), do not describe.

  The smaller extension proposed for the second point was tried and does not close: fix in
  `Kinds` the position and facing of each piston (Etho's pistons never move), and ask of the
  queue of block events that every event to a piston carries the facing of the piston at its
  position. The step lemmas of the framework hold for *every* level of a class, and a class
  stated position by position cannot say how many blocks of redstone there are between the two
  pistons: a level of that class may hold one over each hopper. With the right piston
  retracted, the left one then pushes both blocks of redstone and the right piston base, which
  breaks the dust behind it and ends up where the class has no piston. This was evaluated with
  compiled code on the layout of `HopperClock.lean` (a block of redstone set on top of the left
  piston: two game ticks later the sticky piston base stands at `(3, 2, 0)`); it is not stated
  as a theorem here. So the class of fixed pistons is not kept by the game tick, and the
  commutation cannot be proved on it. What would close it, and is not done: a layout in which
  each piston base is backed by an immovable block (obsidian instead of the dust behind it, the
  signal brought to the piston from a side), so that a push that would move the other base
  fails (`resolve_closed` lists no cell that cannot be pushed into); a predicate `Is` that knows
  at which positions a piston base, its head and its moving block may stand (today `Is` asks
  the same of a block that is no container wherever it stands, so every place in the framework
  that builds an `Is` would change); and the condition on the queue as a new part of `Joint`,
  kept by every reaction and given to the hook of block events (`HooksOK.triggerEvent`).

  What is proved instead is bounded: `Redstone/Props/Exhaustive/HopperClock/Runs.lean` follows the
  clock period by period, each evaluated, for 720 periods with one item, 500 with two and 280
  with three (some 10 000 game ticks each): in every game tick the block of redstone and the
  items are where they are in the same game tick of the first period, and at the start of
  every period the whole level is the first one moved on in time, with the random number
  generator advanced four times a period. That library is not built by `lake build`
  (`Redstone/Props/Proof/README.md`, "Exhaustive theorems").
* **The dropper T flip-flop for ever.** Droppers that fire are in none of the classes
  (`NoDispensers`). A dropper chooses its slot by a random number; with one filled slot the
  choice is forced whatever the state of the generator
  (`Component.Dispenser.getRandomSlot_single` in `Redstone/Props/Lemmas/Dropper.lean`), so a
  statement up to the generator needs a class that keeps "at most one filled slot" in every
  dropper. That is not a property of one block entity that the game tick keeps: a dropper
  with one filled slot that receives an item it cannot stack onto that slot (another kind of
  item, or onto a full stack) puts it into another slot. In `DropperTFF` it holds because the
  whole circuit has one item, a count over all containers that every transfer keeps; but the
  classes are stated position by position (`Joint`), and every bound on the items of one
  dropper (one slot, at most `k` items, of one kind) is broken by a level of the class in which
  the other dropper holds an item too and fires. A global count would be a new part of `Joint`,
  kept by every reaction of every component, with the reactions of the droppers added to the
  framework; that is not done. What is proved instead is bounded:
  `Redstone/Props/Exhaustive/DropperTFF/Toggles.lean` gives the circuit its pulse of four game ticks
  every 16 game ticks and checks each of the first 2048 pulses by evaluation: after `j` pulses
  the item is in the first dropper with the comparator at 1 if `j` is even and in the second
  with the comparator at 0 if `j` is odd, the level is at rest, and the whole level is the state
  of `DropperTFF.lean` with the game time `16 j` and the generator advanced `j` times.
* **The item sorter for any number of items.** `ForeverItemSorter.lean` proves that the
  sorter does the same to an item whenever it arrives, and that it stays locked for ever after.
  That it returns to its locked state after every item is proved for every number of items up
  to a full chest, by evaluation: `Redstone/Props/Exhaustive/ItemSorter/Sorts.lean` feeds the sorter
  one piece of redstone per round of 16 game ticks (putting it into the first transport hopper,
  as the levels of `ItemSorter.lean` are loaded with it; the inputs of the model have no action
  that puts an item into a hopper) and checks each of the 1729 rounds: after `n` items, for
  every `n` from 1 to 1729, the sorter is locked, its filter holds its 18 + 4 items slot by
  slot, one item is in the lower hopper and `n - 1` in the chest, and after the last one the
  chest's 27 slots are full. Not proved: what follows once the chest is full (the lower hopper
  keeps the items and the filter backs up; `ItemSorter.backed_up_holds` starts from a level
  loaded that way), and a stream of items faster than one per round. A sorter whose storage
  does not fill (a hopper line ending in a sink without bound) is not covered either: no block
  the time-shift classes cover takes items without bound.
* **A barrel for every number of items.** `BarrelFilling` follows a barrel under a hopper game
  tick by game tick, through the step of its signal from 1 to 2 at the 124th item, and
  `Fullness.barrel_reads` reads a full one. The signal as a function of a variable number of
  items is the formula of `Redstone/Props/Lemmas/ContainerSignal.lean`, not a theorem about a run.
* **Items that arrive as entities** (dropped into a hopper, water streams, minecarts with
  hoppers or chests): entity motion is `Float`, which the kernel does not evaluate.
* **The pulse extender** with several items in the dropper, which needs a clock at the
  dropper.
-/
