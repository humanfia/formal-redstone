import RedstoneProps.QuiescentLevelStaysForever.Circuit
import RedstoneProps.HopperOnCooldownOnlyCountsDown

/-!
# Hoppers: item transfer without comparators

The theorems of this directory are about hoppers that move items between containers, with no
comparator anywhere. Each file is one layout.

* `ChestPipe.lean`: a chest, a hopper, a chest. One item every 8 game ticks; push before pull;
  the slots of the chest are drained in order; no item is lost.
* `DoubleChest.lean`: a hopper under either half of a double chest. The half of type `right`
  is drained first.
* `Chain.lean`: three hoppers in a row and a dropper. 7 game ticks per hop, 8 between items,
  the same in both orders of ticking.
* `PairOrder.lean`: a hopper on a hopper. The order in which the two are ticked decides
  whether the second item moves in game tick 1 or in game tick 8.
* `Locking.lean`: a hopper pipe and a lever. A powered hopper neither pushes nor pulls, for
  ever; it resumes in the game tick in which the signal goes.
* `FurnaceSlots.lean`: hoppers above, beside and below a furnace. Which slot each face gives
  access to.
* `BrewingStandSlots.lean`: hoppers above and beside a brewing stand. The same.
* `Composter.lean`: a hopper, a composter, a hopper. Seven items fill the composter, and the
  bone meal leaves through the bottom.
* `Bounce.lean`: two hoppers that face each other. One item goes back and forth every 7 game
  ticks; cycle certificate.
* `ForeverBounce.lean`: the same two hoppers **for ever**: where the item is after any number
  of game ticks.
* `ForeverRing.lean`: four hoppers in a ring. The item moves on every 7 game ticks, a round
  takes 28; cycle certificate, and the ring for ever.
* `FullStack.lean`: the chest pipe with a full stack of 64 items. The three counts after every
  one of 520 game ticks, as a formula in the game tick; the `k`-th item arrives in game tick
  `8 k + 1`, for every `k` from 1 to 64.
* `DustLock.lean`: two hopper pipes at a line of redstone dust. The hopper the line points at
  is locked (for ever, while the lever is on); the hopper beside the line is not.

`TraceTicks.lean` has the tactic `unfold_ticks`, which writes out a range of game ticks for
the theorems that state an observation after every game tick of a run (it is used by files of
other directories too). `CycleStamps.lean` has the time shift that a cycle certificate of a
level with hoppers needs: `Level.shift` of the foundation leaves the game time a hopper was
last ticked at where it was. The generic lemmas, and the notion of rest for levels with locked hoppers
(`Level.HoppersLocked`), are in
`formal/RedstoneProps/RedstoneProps/HopperOnCooldownOnlyCountsDown.lean`.

This file has the observations the theorems are stated with.

A level with a hopper is never quiescent in the sense of `Level.Quiescent`: the hopper is
ticked in every game tick and records the game time. The statements here are therefore about
bounded runs, with three exceptions: the locked hopper, which is at rest in the sense of
`Level.HoppersLocked` and stays so for ever; the hopper with nothing to do
(`Level.QuiescentBE`); and the clocks of hoppers (`ForeverBounce.lean`, `ForeverRing.lean`),
whose cycle certificates hold for every later period because a game tick of a level of
hoppers and containers commutes with the time shift
(`formal/RedstoneProps/RedstoneProps/ShiftInvarianceWithHoppers.lean`, the class
`ShiftInvariant.Depot`).

## Not yet proved

* **For ever, for hoppers that move items next to redstone.** The statement for all later
  times needs the game tick to be known on a level with an arbitrary game time. For a locked
  hopper that is `Level.step_of_hoppersLocked`; for an enabled hopper with nothing to push and
  nothing to pull it is `Rules.step_of_quiescentBE`
  (`formal/RedstoneProps/RedstoneProps/RestingHoppersStayForever.lean`), which
  `ChestPipe.finished_for_ever` uses for the pipe that has run empty; for hoppers that move items in
  a level of hoppers, chests, barrels, droppers, dispensers and blocks that do nothing it is
  `ShiftInvariant.Depot.step_shiftStamped`
  (`formal/RedstoneProps/RedstoneProps/ShiftInvarianceWithHoppers.lean`). For a level that also has
  a lever that is switched, or dust, a repeater, a comparator or a piston that reacts
  (`Locking.lean`, `DustLock.lean`, the circuits of the container-signal entries of
  `formal/RedstoneProps`) it is not proved; the top of
  `formal/RedstoneProps/RedstoneProps/ShiftInvarianceWithHoppers.lean` says what is in the way.
* **A count for every number of items in the chest.** `FullStack.lean` proves the count at
  every game tick, and the arrival of the `k`-th item for every `k ≤ 64`, for a chest that
  starts with a full stack. A chest that starts with `k < 64` items is another level: that its
  items arrive at the same game ticks (and that the pipe then stops) is checked for the five
  items of `ChestPipe.lean` only. As a theorem for every `k` it needs one run per `k` (2080
  item transfers in all, about forty minutes of kernel evaluation at the measured cost) or the
  lemma of the previous point, and neither is here.
* **A hopper under a brewing stand.** `BrewingStandSlots.lean` has the hoppers above and beside
  the stand. What a hopper below takes out are bottles, and a potion carries its contents in a
  data component, which the model's brewing stand answers with `Level.overflow`.
* **Item entities, hopper minecarts, water streams.** A hopper that picks up dropped items, or
  a dropper that throws them, has an entity in the level, and the motion of an entity is
  computed in `Float`, which the kernel cannot evaluate.
* **Hoppers read by comparators** (item sorter, hopper clock with comparators, item counter):
  they belong to the comparator unit.
-/

namespace Redstone.Theorems.Hopper

/-- Redstone dust, the item. -/
def redstone : String := "minecraft:redstone"

/-- An iron ingot. -/
def ironIngot : String := "minecraft:iron_ingot"

/-- A piece of coal. -/
def coal : String := "minecraft:coal"

/-- The non-empty slots of the container at `p`, in order: slot number, item and count; `none`
if there is no container, so that an empty container (`some []`) is never read off a missing
one. -/
def slots (l : Level) (p : Pos) : Option (List (ℕ × String × ℕ)) :=
  (l.containerItems p).map fun items =>
    (items.zipIdx.filter fun e => !e.1.isEmpty).map fun e => (e.2, e.1.id, e.1.count)

/-- The number of items in the container at `p`; `none` if there is no container. -/
def count (l : Level) (p : Pos) : Option ℕ :=
  (l.containerItems p).map fun items => (items.map (·.count)).sum

/-- The transfer cooldown of the hopper at `p`; `none` if there is no hopper. -/
def cooldown (l : Level) (p : Pos) : Option ℤ :=
  match l.blockEntities p with
  | some (.hopper d) => some d.cooldownTime
  | _ => none

/-- Whether the hopper at `p` is enabled: its block state has `enabled = true`. A hopper that
receives a signal is not. `none` if there is no hopper at `p`, so that "not enabled" is never
read off a missing hopper. -/
def enabled (l : Level) (p : Pos) : Option Bool :=
  match l.blockAt p with
  | .hopper s => some s.enabled
  | _ => none

/-- In a level whose hoppers are locked the slots of every container stay as they are. -/
theorem slots_steps_of_hoppersLocked {l : Level} (h : l.HoppersLocked) (n : ℕ) (p : Pos) :
    slots (rules.steps n l) p = slots l p := by
  rw [slots, Level.containerItems_steps_of_hoppersLocked h, slots]

/-- In a level whose hoppers are locked the number of items in every container stays as it
is. -/
theorem count_steps_of_hoppersLocked {l : Level} (h : l.HoppersLocked) (n : ℕ) (p : Pos) :
    count (rules.steps n l) p = count l p := by
  rw [count, Level.containerItems_steps_of_hoppersLocked h, count]

/-- In a level whose hoppers are locked no hopper is enabled again. -/
theorem enabled_steps_of_hoppersLocked {l : Level} (h : l.HoppersLocked) (n : ℕ) (p : Pos) :
    enabled (rules.steps n l) p = enabled l p := by
  rw [enabled, Level.blockAt_steps_of_hoppersLocked h, enabled]

assert_standard_axioms slots_steps_of_hoppersLocked
assert_standard_axioms count_steps_of_hoppersLocked
assert_standard_axioms enabled_steps_of_hoppersLocked

end Redstone.Theorems.Hopper
