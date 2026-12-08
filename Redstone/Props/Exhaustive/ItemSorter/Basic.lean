import Mathlib.Tactic.IntervalCases
import Redstone.Props.Theorems.ContainerSignal.ItemSorter

/-!
# The item sorter fed one item at a time: the statement, and the levels it passes through

The sorter is the one of `Redstone/Props/Theorems/ContainerSignal/ItemSorter.lean`: two cells of the
hopper item filter side by side, the cell at `z = 0` sorting redstone (18 + 4 items in its
filter), the cell at `z = 1` sorting iron ingots. Here it is fed one piece of redstone after the
other, until the chest of the cell at `z = 0` is full.

**How an item is fed** (`feedIn`). Before a round the transport hopper at the start of the line
(`transport 1`) is given one piece of redstone in its first slot; then 16 game ticks are played
(`sortRound`). Putting an item into a hopper by hand is an action of a player on the hopper's
menu, which is not among the inputs of the model (`Redstone.Input`): `feedIn` changes the block
entity of the transport hopper directly, as the levels of `ItemSorter.lean` are loaded with the
item in that hopper. Everything that follows, game tick by game tick, is the game.

**The levels between the rounds** (`canon n`). After `n ≥ 1` items the sorter is at rest in a
level that is written down from `n` alone: every block as in the sorter that was never given an
item (`ItemSorter.idleSorter`), both filters with their 22 items, the lower hopper of the
sorting cell locked and holding the last item, the chest holding the `n - 1` items before it
(in stacks of 64, from the first slot on), the game time `16 n`, every hopper ticked at that
time and with no cooldown, `11 n` ticks scheduled so far, and the last (at most four) times the
torch of the sorting cell went out, `16 k + 7`, on the burn-out list of the torches.

**The statement** (`Shows`, proved for every `n` from 1 to `capacity + 1 = 1729` in
`Redstone/Props/Exhaustive/ItemSorter/Sorts.lean`): after `n` items the filter of the sorting cell
holds its 18 + 4 items, slot by slot; the comparator gives 1, the dust has power 1 and 0, the
repeater is off, the torch is lit and the lower hopper is locked; the lower hopper holds one
item and the chest `n - 1`, so the cell has stored `n`; the neighbouring cell has not moved;
nothing is scheduled and no bound of the model was reached.

The rounds are checked in the files `Rounds/R*.lean`, each a range of `n`; one round is the 16
game ticks after `feedIn (canon n)`, followed with `checkpoints` (one kernel evaluation per
game tick) and compared with `canon (n + 1)` as a whole level.
-/

set_option Elab.async false

namespace Redstone.Exhaustive.ItemSorter

open Redstone.Theorems.ContainerSignal.ItemSorter

/-- One piece of redstone. -/
def redstoneItem : ItemStack := .of "minecraft:redstone" 1

/-- The level with the slots of the transport hopper at the start of the line (`transport 1`)
replaced by one piece of redstone in the first slot and four empty ones; the hopper's cooldown
and time stamp stay, and a level without a hopper there is left as it is. It is used on the
levels `canon n` only, in which that hopper is empty, so that it adds one item and removes
none. Not an input of the model: see the top of this file. -/
def feedIn (l : Level) : Level :=
  match l.blockEntities (transport 1) with
  | some (.hopper d) =>
    let be : BlockEntity := .hopper { d with items := (Inventory.empty 5).setItem 0 redstoneItem }
    { l with blockEntities := l.blockEntities.insert (transport 1) be }
  | _ => l

/-- The 16 game ticks of one round. -/
def roundSchedule : Schedule := .idle 16

/-- One round: an item is put into the line, and 16 game ticks are played. -/
def sortRound (l : Level) : Level := rules.runSchedule roundSchedule (feedIn l)

/-- The sorter after `n` rounds, from the sorter that was never given an item. -/
def process : ℕ → Level
  | 0 => idleSorter
  | n + 1 => sortRound (process n)

/-- The slots of a chest that holds `m` pieces of redstone, in stacks of 64 from the first
slot on. -/
def chestItems (m : ℕ) : Inventory :=
  (List.range 27).map fun i =>
    if 64 * (i + 1) ≤ m then .of "minecraft:redstone" 64
    else if 64 * i < m then .of "minecraft:redstone" (m - 64 * i)
    else .empty

/-- A hopper that holds `items`, was ticked at game time `t` and has no cooldown. -/
def hopperAt (items : Inventory) (t : ℕ) : BlockEntity :=
  .hopper { items, cooldownTime := 0, tickedGameTime := t }

/-- The times on the burn-out list after `n` items: the torch of the sorting cell went out in
game tick `16 k + 7` of every round `k`, and the list keeps the last four. -/
def toggles (n : ℕ) : List (Pos × ℕ) :=
  (List.range (min n 4)).map fun i => (torch 0, 16 * (n - min n 4 + i) + 7)

/-- **The sorter at rest after `n ≥ 1` items**, written down from `n`. -/
def canon (n : ℕ) : Level :=
  let t := 16 * n
  { idleSorter with
    gameTime := t
    subTickCount := 11 * n
    recentTorchToggles := toggles n
    tickedBlockEntities := [lower 0, filter 0, transport 0, lower 1, filter 1, transport 1]
    blockEntities := ((((((idleSorter.blockEntities
      |>.insert (transport 1) (hopperAt (Inventory.empty 5) t))
      |>.insert (filter 1) (hopperAt (filterItems "minecraft:iron_ingot" 18) t))
      |>.insert (lower 1) (hopperAt (Inventory.empty 5) t))
      |>.insert (transport 0) (hopperAt (Inventory.empty 5) t))
      |>.insert (filter 0) (hopperAt (filterItems "minecraft:redstone" 18) t))
      |>.insert (lower 0) (hopperAt ((Inventory.empty 5).setItem 0 redstoneItem) t))
      |>.insert (chest 0) (.chest { items := chestItems (n - 1) }) }

/-- The slots of the container at `p`, if it is a hopper or a chest. -/
def slots (l : Level) (p : Pos) : Option Inventory :=
  match l.blockEntities p with
  | some (.hopper d) => some d.items
  | some (.chest d) => some d.items
  | _ => none

/-- What is checked after `n` items: see `Shows`. -/
def shows (l : Level) (n : ℕ) : Bool :=
  decide (slots l (filter 0) = some (filterItems "minecraft:redstone" 18)) &&
    decide (redstone l 0 = some (1, 1, 0, false, true, false)) &&
    decide (l.itemCount (lower 0) = some 1) && decide (chestCount l (chest 0) = some (n - 1)) &&
    decide (items l 1 = some (0, 22, 0, 0)) &&
    decide (redstone l 1 = some (1, 1, 0, false, true, false)) &&
    decide (l.pending = []) && !l.overflow

/-- **The sorter after `n` items**: back in its locked state with its filter unchanged and the
`n` items stored. -/
structure Shows (l : Level) (n : ℕ) : Prop where
  /-- The filter of the sorting cell holds its 18 pieces of redstone and four sticks, slot by
  slot. -/
  filterSlots : slots l (filter 0) = some (filterItems "minecraft:redstone" 18)
  /-- The comparator gives 1, the dust has power 1 and 0, the repeater is off, the torch is lit
  and the lower hopper is locked (`ItemSorter.redstone`). -/
  locked : redstone l 0 = some (1, 1, 0, false, true, false)
  /-- The lower hopper holds the last item. -/
  lowerHolds : l.itemCount (lower 0) = some 1
  /-- The chest holds the `n - 1` items before it. -/
  stored : chestCount l (chest 0) = some (n - 1)
  /-- The neighbouring cell: nothing in its line, 22 items in its filter, nothing stored, and
  its redstone at rest. -/
  neighbourItems : items l 1 = some (0, 22, 0, 0)
  /-- See `neighbourItems`. -/
  neighbourLocked : redstone l 1 = some (1, 1, 0, false, true, false)
  /-- Nothing is scheduled. -/
  nothingPending : l.pending = []
  /-- The model has reached none of its bounds. -/
  noOverflow : l.overflow = false

theorem Shows.of_shows {l : Level} {n : ℕ} (h : shows l n = true) : Shows l n := by
  simp only [shows, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **One round**, from the sorter at rest after `n` items: the 16 game ticks after the next
item was put into the line end in the sorter at rest after `n + 1` items, and that level shows
what `Shows` says. -/
def Round (n : ℕ) : Prop := sortRound (canon n) = canon (n + 1) ∧ Shows (canon (n + 1)) (n + 1)

/-- A round checked by evaluation: if the run from `feedIn (canon n)`, followed by
`checkpoints` from a level `s` equal to it, ends in a level the comparison accepts as
`canon (n + 1)`, and `shows` accepts that level, the round holds. -/
theorem round_of_run {n : ℕ} {s l : Level} (hs : feedIn (canon n) = s)
    (h : rules.runSchedule roundSchedule s = l) (he : l.beqBlocks (canon (n + 1)) = true)
    (hr : shows (canon (n + 1)) (n + 1) = true) : Round n := by
  refine ⟨?_, Shows.of_shows hr⟩
  unfold sortRound
  rw [hs, h]
  exact Level.eq_of_beqBlocks he

/-- The number of items the chest of the sorting cell takes: 27 stacks of 64. -/
def capacity : ℕ := 27 * 64

/-- From the rounds to the process: if the first round takes the sorter that was never given
an item to `canon 1`, and every round from `canon n` with `1 ≤ n < N` is right, then the
sorter after `n` items is `canon n` for every `n` from 1 to `N`. -/
theorem process_eq_canon {N : ℕ} (h1 : process 1 = canon 1)
    (h : ∀ n, 1 ≤ n → n < N → Round n) : ∀ n, 1 ≤ n → n ≤ N → process n = canon n := by
  intro n hn hN
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact h1
    · change sortRound (process n) = canon (n + 1)
      rw [ih hpos (by omega)]
      exact (h n hpos (by omega)).1

end Redstone.Exhaustive.ItemSorter
