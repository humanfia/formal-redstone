import RedstoneProps.ItemSorterSortsUntilChestFull.AllRounds

/-!
# The item sorter sorts every item until its chest is full

The statement of `formal/RedstoneProps/RedstoneProps/ItemSorterSortsUntilChestFull` (`Basic.lean`
has the circuit, the feeding and the levels between the rounds): the hopper item filter of
`formal/RedstoneProps/RedstoneProps/ItemSorterSortsOneItem.lean`, fed one piece of redstone per
round of 16 game ticks, from the sorter that was never given an item.

* `sorts_every_item`: for every `n` from 1 to `capacity + 1 = 1729`, after `n` rounds the
  sorter is back in its locked state (comparator 1, dust 1 and 0, repeater off, torch lit, lower
  hopper locked), its filter holds its 18 + 4 items slot by slot, the cell has stored `n` items
  (one in the lower hopper, `n - 1` in the chest), the neighbouring cell has not moved, nothing
  is scheduled, and no bound of the model was reached. With `n = 1729` the chest holds 1728
  items, 27 full stacks: it is full.
* `process_canon`: the whole level after `n` rounds, for the same `n`, is `canon n`.

What it costs, and what is not covered, is in `formal/RedstoneProps/README.md` ("Exhaustive
theorems").

Not proved here: what the sorter does after the chest is full (the lower hopper then keeps the
items and the filter backs up, `ItemSorter.backed_up_holds` and
`ItemSorter.overflow_triggers_neighbour` take that from a level loaded with full storage), and
items that arrive faster than one per round (`ItemSorter.two_items_sorted` has two items eight
game ticks apart).
-/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- **The level after every round**: for `1 ≤ n ≤ 1729` the sorter after `n` items is
`canon n`. -/
theorem process_canon (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ capacity + 1) : process n = canon n :=
  process_eq_canon first_round.1 (fun k hk1 hk2 => all_rounds k hk1 hk2) n h1 h2

assert_standard_axioms process_canon

/-- **The sorter sorts every item until its chest is full.** For every `n` from 1 to 1729,
after `n` items, one per round of 16 game ticks, the sorter is back in its locked state with
its filter unchanged and the `n` items stored: one in the lower hopper and `n - 1` in the
chest. -/
theorem sorts_every_item (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ capacity + 1) :
    Shows (process n) n := by
  rw [process_canon n h1 h2]
  have hc : capacity + 1 = 1729 := rfl
  rw [hc] at h2
  rcases Nat.eq_or_lt_of_le h1 with rfl | h
  · exact first_round.2
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact (all_rounds k (by omega) (by omega)).2

assert_standard_axioms sorts_every_item

/-- **The chest is full after 1729 items**: its 27 slots hold 64 pieces of redstone each. -/
theorem chest_full : slots (process (capacity + 1)) (chest 0) =
    some (List.replicate 27 (.of "minecraft:redstone" 64)) := by
  rw [process_canon _ (by decide) le_rfl]
  circuit_decide

assert_standard_axioms chest_full

end Redstone.Exhaustive.ItemSorter
