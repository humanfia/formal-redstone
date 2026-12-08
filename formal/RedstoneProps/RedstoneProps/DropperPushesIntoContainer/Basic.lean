import RedstoneProps.QuiescentLevelStaysForever.Circuit

/-!
# Droppers, dispensers and crafters as containers

The circuits of this directory are about the three blocks that are triggered by a rising edge
of redstone power and act four game ticks later (`DispenserBlock`, `DropperBlock`,
`CrafterBlock`), as far as they move items between containers. One circuit per file:

* `IntoContainer`: lever, dropper, chest. One item per rising edge, four game ticks after it;
  `triggered` follows the lever; an empty dropper does nothing; at rest for ever in between.
* `FullTarget`: lever, dropper, and a dropper that is almost full. The last item that fits is
  moved; then nothing moves and nothing is lost.
* `QuasiConnectivity`: a lever beside the air above a dropper. The dropper is powered through
  the position above it, but reacts only when it gets a block update, both for the rising and
  for the falling edge.
* `Elevator`: a button on the middle one of three droppers facing up, a chest on top. Every
  press triggers the three droppers together; two items reach the chest in three presses;
  items are conserved.
* `TorchTowerElevator`: four droppers facing up with a torch tower beside them and a button
  at its foot, a chest on top. The pulse climbs the tower two game ticks per torch; every
  dropper ticks once per pulse; where the two items are after each of four pulses; items are
  conserved.
* `SeveralSlots`: a dropper with three kinds of item. The order in which the slots are chosen,
  for the generator of the model's empty level.
* `Randomizer`: the wiki's "Analog 2-RNG", a dropper with a stick and a shovel feeding a
  hopper read by a comparator. Which item each of four pulses picks, for the generator of seed
  0, and the output 1 or 3 that shows it.
* `HopperLoop`: a dropper facing up into a hopper facing down, a lever on the dropper. The item
  goes up four game ticks after the lever is switched on, is held by the locked hopper, and
  comes back when the lever is switched off.
* `Crafter`: lever, crafter with nine stacks of redstone, chest. One block of redstone per
  rising edge after four game ticks; how long `crafting` shows; the comparator signal.
* `CrafterDisabledSlots`: a crafter with two planks and seven disabled slots. Sticks are
  crafted; the signal counts the disabled slots; an empty grid crafts nothing.
* `DispenserTrigger`: a lever and an empty dispenser. The `triggered` state machine of the
  dispenser.

The generic lemmas about the blocks are in
`formal/RedstoneProps/RedstoneProps/DispenserTriggersOnRisingEdge.lean` and
`formal/RedstoneProps/RedstoneProps/CrafterSignalCountsFilledSlots.lean`.

This file has what the circuits share: the observation of what a container holds. It is
`none` where there is no container, so that an empty container (`some []`, `some 0`) is never
read off a missing one.

## Not yet proved

* **A dropper or crafter that faces air, and a dispenser that holds an item.** The item leaves
  as an item entity. Its motion is computed in `Float`, which the kernel does not evaluate, and
  a level with an entity has no checkpoint (`formal/RedstoneProps/README.md`). Every dropper and
  crafter here faces a container, and the dispenser is empty.
* **The dispenser's behaviours for particular items** (water bucket, arrows, TNT, flint and
  steel, minecarts, ...). The model does not have them (`Redstone.Component.Dispenser` sets
  `Level.overflow`), and they act on fluids and entities.
* **The slot a dropper picks, for an arbitrary state of the level's generator.** `SeveralSlots`
  is the instance for the generator of `Level.empty` (seed 0); in the game the state of the
  generator is not known. What holds for every state is the case of one filled slot
  (`Redstone.Component.Dispenser.getRandomSlot_single` in
  `formal/RedstoneProps/RedstoneProps/DispenserTriggersOnRisingEdge.lean`), and that is the case of
  the other circuits.
* **A dropper elevator that switches its own clock off.** `ObserverClockElevator` is the
  column of three droppers on a clock of two observers: it runs by itself until an observer is
  broken, and `k` items are in the chest after `k + 1` pulses. The elevators of the catalogues
  have a comparator at the lowest dropper that stops the clock when it is empty; that, and a
  clock at the foot of the torch tower (`TorchTowerElevator` takes its pulses from a button
  pressed by the schedule), are not proved. In none of the elevators does one pulse lift an
  item by exactly one level: the droppers of a pulse tick in the order in which the updates
  reach them, and an item handed to a dropper that ticks later in the same game tick rises
  again. The theorems state the positions the game produces.
* **Slots of a crafter toggled by a player.** The model changes `disabled` through the menu
  only, which no input of a schedule reaches; `CrafterDisabledSlots` starts with the slots
  disabled.
* **A barrel as the container.** The circuits use a chest. When they were written,
  `checkpoints` failed on any level with a barrel (and `blk%` on a barrel): the block state of
  a barrel has the property `open`, which was not read back from what `Repr` prints. That is
  repaired (`formal/RedstoneProps/RedstoneProps/EveryBlockLiteralReadsBack.lean`); no circuit with a
  barrel has been added.
* **Comparator readouts** of the dropper and hopper loop facing up and of a crafter (a
  comparator behind the block) belong to the unit of the hopper circuits; `Randomizer` reads a
  hopper beside a dropper. The crafter's own signal, which
  is what a comparator reads, is stated here as `analogSignal`.
-/

namespace Redstone.Theorems.Dropper

/-- The slots of the container at `p` (dropper, dispenser, crafter, hopper or chest);
`none` if there is none. -/
def slotsAt (l : Level) (p : Pos) : Option Inventory :=
  match l.blockEntities p with
  | some (.dropper d) => some d.items
  | some (.dispenser d) => some d.items
  | some (.crafter d) => some d.items
  | some (.hopper d) => some d.items
  | some (.chest d) => some d.items
  | _ => none

/-- What the container at `p` holds: for every slot that is not empty, in order, the number of
the slot, the name of the item and the count. `none` if there is no container at `p`. -/
def contents (l : Level) (p : Pos) : Option (List (ℕ × String × ℕ)) :=
  (slotsAt l p).map fun slots =>
    slots.zipIdx.filterMap fun (s, i) => if s.isEmpty then none else some (i, s.id, s.count)

/-- The number of items in the containers at the positions `ps`, all kinds together; `none`
unless there is a container at each of them. -/
def itemTotal (l : Level) (ps : List Pos) : Option ℕ := do
  let counts ← ps.mapM fun p => (slotsAt l p).map fun slots => (slots.map (·.count)).sum
  return counts.sum

/-- The game time does not matter for what a container holds. -/
@[simp]
theorem contents_advance (l : Level) (n : ℕ) : contents (l.advance n) = contents l := rfl

assert_standard_axioms contents_advance

/-- The game time does not matter for the number of items. -/
@[simp]
theorem itemTotal_advance (l : Level) (n : ℕ) : itemTotal (l.advance n) = itemTotal l := rfl

assert_standard_axioms itemTotal_advance

/-- The signal a comparator reads from the block at `p` (`getAnalogOutputSignal`), under the
rules of the game; `none` if there is no block entity at `p`, so that a signal of 0 is never
read off a missing container. -/
def analog (l : Level) (p : Pos) : Option ℕ :=
  (l.blockEntities p).map fun _ => (rules.block (l.blockAt p)).analogSignal l p .north

end Redstone.Theorems.Dropper
