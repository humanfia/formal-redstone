import RedstoneProps.ItemSorterSortsOneItem
import RedstoneProps.RestingHoppersStayForever
import RedstoneProps.ShiftInvarianceHoppersBesideRedstone

/-!
# The hopper item sorter: at any time, and locked for ever after

`ItemSorter.lean` has the two cells of the standard item filter and what they do with one
item and with two, game tick by game tick, from a level loaded at game time zero. Two things
are added here, both for the same level and the same runs.

**Whenever the item arrives.** The sorter is of the class `ShiftInvariant.Joint`
(`formal/RedstoneProps/RedstoneProps/ShiftInvarianceHoppersBesideRedstone.lean`): hoppers and a
chest next to comparators that read them, dust, repeaters and torches that react. On that class a
game tick commutes with the time shift that also moves the game time every hopper records, so the 16
game ticks in which one item is sorted, and the 24 in which two are, do the same to the sorter at
any game time, with any number of ticks scheduled before (`sorts_whenever`, `sorts_two_whenever`):
the level after the run from the shifted level is the level after the run, shifted. This is an
equation of whole levels for all `dt` and `dc`; `one_sorted_whenever` and `two_sorted_whenever` read
the items and the redstone off it.

**Locked for ever after.** After the run the sorter is at rest in the sense of
`Level.QuiescentBE`: nothing is scheduled, the lower hopper is locked, and no hopper has
anything to push or to pull. So after any number of further game ticks
(`locked_for_ever`, `two_locked_for_ever`) every block of both cells is the block it was
before the item came, the filter holds its 22 items, the sorted item is in the locked lower
hopper (with two items: one there and one in the chest), and no bound of the model was
reached. `idle_for_ever` is the same for the sorter that was never given an item.

The level at rest is not a cycle of period one for the time shift: the torch that went out and
was lit again is remembered with the game time at which it happened
(`Level.recentTorchToggles`), an absolute time that does not move while the sorter rests. That
is why rest is stated with `QuiescentBE` and not with a cycle certificate.

## Not proved

* **Any number of items, one after the other.** After an item the sorter is not the sorter
  before it moved on in time: the chest holds one more item. A statement for every number of
  items would follow from a game tick commuting with "one more item in the chest", an
  invariance under a change of what a container holds, on the levels of the run. The time
  shift is not such a change, a hopper that pushes into the chest does look at what the chest
  holds (the stack it adds to, and whether a slot is full), and no such invariance is proved.
  Evaluating the run for every number of items up to the 1728 a chest takes is hours of kernel
  time; it is done outside the default build, one item per round of 16 game ticks
  (`formal/RedstoneProps/RedstoneProps/ItemSorterSortsUntilChestFull.lean`).
* The sorter with a stream of items that does not wait for it to come to rest, beyond the two
  items of `ItemSorter.two_items_sorted`.
-/

set_option Elab.async false

-- The theorems are conjunctions of many equations between tuples, and the instance that
-- decides such an equation is large.
set_option synthInstance.maxSize 100000

namespace Redstone.Theorems.ContainerSignal.ForeverItemSorter

open ItemSorter

/-- The number of items in the chest of the cell at `z`, read off its slots; `none` if there is
no chest. -/
def stored (l : Level) (z : ℤ) : Option ℕ :=
  (l.containerItems (chest z)).map fun items => (items.map (·.count)).sum

/-! ### Whenever the item arrives -/

/-- The sorter with one item in the line is of the class for which a game tick commutes with
the time shift. -/
theorem inClass : ShiftInvariant.joint circuit = true := by circuit_decide

assert_standard_axioms inClass

/-- So is the sorter with two items in the line. -/
theorem inClass_two : ShiftInvariant.joint circuit2 = true := by circuit_decide

assert_standard_axioms inClass_two

/-- **One item is sorted in the same way at any time.** Whatever the game time and however
many ticks were scheduled before (`dt`, `dc`), the 16 game ticks take the sorter, moved on in
time, to what they take the sorter to, moved on in time. -/
theorem sorts_whenever (dt dc : ℕ) :
    rules.runSchedule schedule (circuit.shiftStamped dt dc) =
      (rules.runSchedule schedule circuit).shiftStamped dt dc :=
  haveI := ShiftInvariant.covered_of_joint inClass
  (ShiftInvariant.Joint.runSchedule_shiftStamped (K := ShiftInvariant.Kinds.ofLevel circuit)
    rfl (ShiftInvariant.Joint.of_joint inClass)).1

assert_standard_axioms sorts_whenever

/-- **Two items are sorted in the same way at any time.** -/
theorem sorts_two_whenever (dt dc : ℕ) :
    rules.runSchedule schedule2 (circuit2.shiftStamped dt dc) =
      (rules.runSchedule schedule2 circuit2).shiftStamped dt dc :=
  haveI := ShiftInvariant.covered_of_joint inClass_two
  (ShiftInvariant.Joint.runSchedule_shiftStamped (K := ShiftInvariant.Kinds.ofLevel circuit2)
    rfl (ShiftInvariant.Joint.of_joint inClass_two)).1

assert_standard_axioms sorts_two_whenever

theorem chestCount_shiftStamped (l : Level) (dt dc : ℕ) (p : Pos) :
    chestCount (l.shiftStamped dt dc) p = chestCount l p := by
  unfold chestCount
  rw [Level.blockEntities_shiftStamped]
  cases l.blockEntities p with
  | none => rfl
  | some be => cases be <;> rfl

assert_standard_axioms chestCount_shiftStamped

theorem output_shiftStamped (l : Level) (dt dc : ℕ) (p : Pos) :
    output (l.shiftStamped dt dc) p = output l p := by
  unfold output
  rw [Level.blockEntities_shiftStamped]
  cases l.blockEntities p with
  | none => rfl
  | some be => cases be <;> rfl

assert_standard_axioms output_shiftStamped

/-- Where the items are does not depend on the time. -/
theorem items_shiftStamped (l : Level) (dt dc : ℕ) (z : ℤ) :
    items (l.shiftStamped dt dc) z = items l z := by
  unfold items
  rw [Level.itemCount_shiftStamped, Level.itemCount_shiftStamped, Level.itemCount_shiftStamped,
    chestCount_shiftStamped]

assert_standard_axioms items_shiftStamped

/-- The redstone of a cell does not depend on the time. -/
theorem redstone_shiftStamped (l : Level) (dt dc : ℕ) (z : ℤ) :
    redstone (l.shiftStamped dt dc) z = redstone l z := by
  unfold redstone
  rw [output_shiftStamped]
  rfl

assert_standard_axioms redstone_shiftStamped

/-- **Whenever one item arrives, exactly one item leaves the filter**, and the sorter is
locked again: 16 game ticks after the sorter was given the item, at any game time, the filter
of the sorting cell holds 22 items, the item is in the lower hopper, the comparator gives 1,
the dust has power 1 and 0, the repeater is off, the torch is lit and the lower hopper is
locked; the neighbouring cell has not moved; no bound of the model was reached. -/
theorem one_sorted_whenever (dt dc : ℕ) :
    items (rules.runSchedule schedule (circuit.shiftStamped dt dc)) 0 = some (0, 22, 1, 0) ∧
      redstone (rules.runSchedule schedule (circuit.shiftStamped dt dc)) 0 =
        some (1, 1, 0, false, true, false) ∧
      items (rules.runSchedule schedule (circuit.shiftStamped dt dc)) 1 = some (0, 22, 0, 0) ∧
      redstone (rules.runSchedule schedule (circuit.shiftStamped dt dc)) 1 =
        some (1, 1, 0, false, true, false) ∧
      (rules.runSchedule schedule (circuit.shiftStamped dt dc)).overflow = false := by
  rw [sorts_whenever, items_shiftStamped, items_shiftStamped, redstone_shiftStamped,
    redstone_shiftStamped, Level.overflow_shiftStamped, state_run]
  circuit_decide

assert_standard_axioms one_sorted_whenever

/-- **Whenever two items arrive, two items leave the filter**: 24 game ticks later one is in
the chest and one in the locked lower hopper, the filter holds its 22 items, and the redstone
of the cell is at rest. -/
theorem two_sorted_whenever (dt dc : ℕ) :
    items (rules.runSchedule schedule2 (circuit2.shiftStamped dt dc)) 0 = some (0, 22, 1, 1) ∧
      redstone (rules.runSchedule schedule2 (circuit2.shiftStamped dt dc)) 0 =
        some (1, 1, 0, false, true, false) ∧
      (rules.runSchedule schedule2 (circuit2.shiftStamped dt dc)).overflow = false := by
  rw [sorts_two_whenever, items_shiftStamped, redstone_shiftStamped,
    Level.overflow_shiftStamped, second_run]
  circuit_decide

assert_standard_axioms two_sorted_whenever

/-! ### Locked for ever after -/

/-- **After its item the sorter stays locked for ever.** Any number of game ticks after the 16
of the run: every block of both cells is the block it was before the item came, the filter
holds its 22 items, the item is in the lower hopper, which is locked, the chest is empty, and
no bound of the model was reached. -/
theorem locked_for_ever (n : ℕ) :
    (positions.map fun p => (rules.steps n (rules.runSchedule schedule circuit)).blockAt p) =
        positions.map circuit.blockAt ∧
      (rules.steps n (rules.runSchedule schedule circuit)).itemCount (filter 0) = some 22 ∧
      (rules.steps n (rules.runSchedule schedule circuit)).itemCount (lower 0) = some 1 ∧
      stored (rules.steps n (rules.runSchedule schedule circuit)) 0 = some 0 ∧
      (rules.steps n (rules.runSchedule schedule circuit)).blockAt (lower 0) =
        .hopper ⟨false, .west⟩ ∧
      (rules.steps n (rules.runSchedule schedule circuit)).overflow = false := by
  have h : state_16.QuiescentBE := by circuit_decide
  rw [state_run]
  simp only [stored, Rules.blockAt_steps_of_quiescentBE h, Rules.itemCount_steps_of_quiescentBE h,
    Rules.containerItems_steps_of_quiescentBE h, Rules.overflow_steps_of_quiescentBE h]
  circuit_decide

assert_standard_axioms locked_for_ever

/-- **After two items the sorter stays locked for ever**: one item in the chest, one in the
locked lower hopper, 22 in the filter, every block as it was before the items came. -/
theorem two_locked_for_ever (n : ℕ) :
    (positions.map fun p => (rules.steps n (rules.runSchedule schedule2 circuit2)).blockAt p) =
        positions.map circuit2.blockAt ∧
      (rules.steps n (rules.runSchedule schedule2 circuit2)).itemCount (filter 0) = some 22 ∧
      (rules.steps n (rules.runSchedule schedule2 circuit2)).itemCount (lower 0) = some 1 ∧
      stored (rules.steps n (rules.runSchedule schedule2 circuit2)) 0 = some 1 ∧
      (rules.steps n (rules.runSchedule schedule2 circuit2)).blockAt (lower 0) =
        .hopper ⟨false, .west⟩ ∧
      (rules.steps n (rules.runSchedule schedule2 circuit2)).overflow = false := by
  have h : second_24.QuiescentBE := by circuit_decide
  rw [second_run]
  simp only [stored, Rules.blockAt_steps_of_quiescentBE h, Rules.itemCount_steps_of_quiescentBE h,
    Rules.containerItems_steps_of_quiescentBE h, Rules.overflow_steps_of_quiescentBE h]
  circuit_decide

assert_standard_axioms two_locked_for_ever

/-- **The sorter that is given nothing rests for ever**: both filters keep their 22 items, both
lower hoppers stay locked and empty, every block stays as it is. -/
theorem idle_for_ever (n : ℕ) :
    (positions.map fun p => (rules.steps n (rules.runSchedule idleSchedule idleSorter)).blockAt p) =
        positions.map idleSorter.blockAt ∧
      (rules.steps n (rules.runSchedule idleSchedule idleSorter)).itemCount (filter 0) = some 22 ∧
      (rules.steps n (rules.runSchedule idleSchedule idleSorter)).itemCount (filter 1) = some 22 ∧
      (rules.steps n (rules.runSchedule idleSchedule idleSorter)).itemCount (lower 0) = some 0 ∧
      (rules.steps n (rules.runSchedule idleSchedule idleSorter)).itemCount (lower 1) = some 0 ∧
      (rules.steps n (rules.runSchedule idleSchedule idleSorter)).overflow = false := by
  have h : idle_4.QuiescentBE := by circuit_decide
  rw [idle_run]
  simp only [Rules.blockAt_steps_of_quiescentBE h, Rules.itemCount_steps_of_quiescentBE h,
    Rules.overflow_steps_of_quiescentBE h]
  circuit_decide

assert_standard_axioms idle_for_ever

end Redstone.Theorems.ContainerSignal.ForeverItemSorter
