import RedstoneProps.RestingHoppersStayForever
import RedstoneProps.HopperChainTakesSevenTicksPerHop.Common
import RedstoneProps.ButtonGivesFixedLengthPulse.TraceTicks

/-!
# A full stack through a hopper: the count at every game tick

The chest pipe of `ChestPipe.lean` (a chest, a hopper that points down, a chest) with a full
stack of 64 pieces of redstone in the upper chest, followed until the last item has arrived.

```
y = 2:   C      the upper chest (0, 2, 0): 64 pieces of redstone in its first slot
y = 1:   H      the hopper (0, 1, 0), facing down
y = 0:   C      the lower chest (0, 0, 0), empty
```

The hopper pulls its first item in game tick 1 and then, every 8 game ticks, pushes the item
it holds and pulls the next (push before pull, `ChestPipe.push_before_pull`). So the hopper
holds one item at a time, and the items arrive 8 game ticks apart.

What is proved:

* `count_formula`: **for every `t ≤ 520`**, after `t` game ticks the upper chest holds
  `64 - min 64 ((t + 7) / 8)` items, the hopper one item if `1 ≤ t ≤ 512` and none otherwise,
  and the lower chest `min 64 ((t - 1) / 8)` items (the subtraction is that of the natural
  numbers: nothing has arrived after game tick 0). This is a statement about all 521 levels of
  the run, each checked by the kernel: `trace_table` is the list of the three counts after
  each game tick, and the formula is read off it.
* `arrival`: **for every `k` from 1 to 64, the `k`-th item is in the lower chest after game
  tick `8 k + 1`, and not after game tick `8 k`.** In particular the whole stack has arrived
  after game tick 513.
* `departure`: for every `k` from 1 to 64, the `k`-th item has left the upper chest after
  game tick `8 k - 7`, and not before.
* `conserved`: for every `t ≤ 520` the three containers hold 64 items together.
* `finished_for_ever`: after game tick 520 the hopper is empty under an empty chest, the level
  is at rest in the sense of `Level.QuiescentBE`, and the 64 items stay in the lower chest,
  in one slot, for ever.

## What "for every `k`" means here, and what is not proved

The statements quantify over the game ticks and over the items of *this* run: a full stack.
A chest that starts with fewer items is another level, and its run is not a part of this one
(its upper chest holds other counts at every game tick). That the `k` items of a smaller stack
arrive at the same game ticks is what one expects from the code (a hopper does not look at
how many items are left behind the one it takes), and it is checked for five items in
`ChestPipe.lean`; as a theorem for every starting count it would need either one run per
count (2080 item transfers of kernel evaluation in all) or a lemma about one transfer on an
arbitrary level, and neither is here. See `Common.lean`, "Not yet proved".

The level is loaded raw, with the hopper off cooldown; it is never quiescent in the sense of
`Level.Quiescent`.

Checked against the server: the level is also a recorded scenario,
`conformance/data/scenarios/hopper/full- stack.json`, with the inputs of this file (some of them
repeated), so the conformance driver compares the model with the real server on it, game tick by
game tick. That tests the model; it is not part of the proof.
-/

set_option Elab.async false

namespace Redstone.Theorems.Hopper.FullStack

open Redstone.Theorems.Pulse

/-- The upper chest. -/
def top : Pos := ⟨0, 2, 0⟩

/-- The hopper. -/
def hopper : Pos := ⟨0, 1, 0⟩

/-- The lower chest. -/
def bottom : Pos := ⟨0, 0, 0⟩

/-- A chest with a full stack of redstone, a hopper that points down, and an empty chest. -/
def circuit : Level :=
  .ofCells [(top, .chest ⟨.north, .single, false⟩), (hopper, .hopper ⟨true, .down⟩),
      (bottom, .chest ⟨.north, .single, false⟩)]
    [(top, .chest { items := (Inventory.empty 27).setItem 0 (.of redstone 64) })]

/-- 520 game ticks without input. -/
def schedule : Schedule := .idle 520

checkpoints state := schedule from circuit

/-- The number of items in the upper chest, in the hopper and in the lower chest; `none`
unless the three containers are there. -/
def counts (l : Level) : Option (ℕ × ℕ × ℕ) :=
  match count l top, count l hopper, count l bottom with
  | some a, some b, some c => some (a, b, c)
  | _, _, _ => none

/-- The number of items in the three containers together; `none` unless the three are
there. -/
def total (l : Level) : Option ℕ := (counts l).map fun x => x.1 + x.2.1 + x.2.2

/-- The three counts read off `counts`. -/
theorem count_of_counts {l : Level} {x : ℕ × ℕ × ℕ} (h : counts l = some x) :
    count l top = some x.1 ∧ count l hopper = some x.2.1 ∧ count l bottom = some x.2.2 := by
  unfold counts at h
  split at h
  · cases h
    exact ⟨‹_›, ‹_›, ‹_›⟩
  · cases h

assert_standard_axioms count_of_counts

/-- The three counts after `t` game ticks, as a formula. -/
def expected (t : ℕ) : ℕ × ℕ × ℕ :=
  (64 - min 64 ((t + 7) / 8), if 1 ≤ t ∧ t ≤ 512 then 1 else 0, min 64 ((t - 1) / 8))

set_option maxRecDepth 100000 in
/-- **The counts after each of the 520 game ticks** are those of the formula. -/
theorem trace_table :
    after counts schedule circuit (List.range' 1 520) =
      (List.range' 1 520).map fun t => some (expected t) := by
  unfold_ticks 1 520
  simp only [after, List.map_cons, List.map_nil]
  simp_runs state 1 520
  circuit_decide

assert_standard_axioms trace_table

/-- **The count formula, for every game tick of the run.** After `t ≤ 520` game ticks the upper
chest holds `64 - min 64 ((t + 7) / 8)` items, the hopper one item from game tick 1 to game
tick 512, and the lower chest `min 64 ((t - 1) / 8)` items. -/
theorem count_formula (t : ℕ) (ht : t ≤ 520) :
    counts (rules.runSchedule (schedule.take t) circuit) = some (expected t) := by
  rcases Nat.eq_zero_or_pos t with rfl | hpos
  · rw [List.take_zero, Rules.runSchedule_nil]
    circuit_decide
  · exact List.map_inj_left.1 trace_table t (List.mem_range'_1.2 ⟨hpos, by omega⟩)

assert_standard_axioms count_formula

/-- **The `k`-th item arrives in game tick `8 k + 1`**, for every `k` from 1 to 64: after game
tick `8 k` the lower chest holds `k - 1` items, after game tick `8 k + 1` it holds `k`. -/
theorem arrival (k : ℕ) (h1 : 1 ≤ k) (h64 : k ≤ 64) :
    count (rules.runSchedule (schedule.take (8 * k)) circuit) bottom = some (k - 1) ∧
      count (rules.runSchedule (schedule.take (8 * k + 1)) circuit) bottom = some k := by
  rw [(count_of_counts (count_formula (8 * k) (by omega))).2.2,
    (count_of_counts (count_formula (8 * k + 1) (by omega))).2.2]
  simp only [expected, Option.some.injEq]
  exact ⟨by omega, by omega⟩

assert_standard_axioms arrival

/-- **The `k`-th item leaves the upper chest in game tick `8 k - 7`**, for every `k` from 1 to
64: after game tick `8 k - 8` the upper chest still holds `64 - (k - 1)` items, after game
tick `8 k - 7` it holds `64 - k`. -/
theorem departure (k : ℕ) (h1 : 1 ≤ k) (h64 : k ≤ 64) :
    count (rules.runSchedule (schedule.take (8 * k - 8)) circuit) top = some (64 - (k - 1)) ∧
      count (rules.runSchedule (schedule.take (8 * k - 7)) circuit) top = some (64 - k) := by
  rw [(count_of_counts (count_formula (8 * k - 8) (by omega))).1,
    (count_of_counts (count_formula (8 * k - 7) (by omega))).1]
  simp only [expected, Option.some.injEq]
  exact ⟨by omega, by omega⟩

assert_standard_axioms departure

/-- **No item is lost**: after every game tick of the run the three containers hold 64 items
together. -/
theorem conserved (t : ℕ) (ht : t ≤ 520) :
    total (rules.runSchedule (schedule.take t) circuit) = some 64 := by
  rw [total, count_formula t ht]
  simp only [Option.map_some, expected, Option.some.injEq]
  split <;> omega

assert_standard_axioms conserved

/-- **The whole stack has arrived, for ever.** After game tick 520 the hopper is empty and the
chest above it is empty: the level is at rest but for the ticking of the hopper
(`Level.QuiescentBE`), and after any number of further game ticks the 64 items are in the
first slot of the lower chest, the upper chest and the hopper are empty, and the model has
reached no bound. -/
theorem finished_for_ever (n : ℕ) :
    counts (rules.steps n (rules.runSchedule schedule circuit)) = some (0, 0, 64) ∧
      slots (rules.steps n (rules.runSchedule schedule circuit)) bottom =
        some [(0, redstone, 64)] ∧
      (rules.steps n (rules.runSchedule schedule circuit)).overflow = false := by
  have h : state_520.QuiescentBE := by circuit_decide
  rw [state_run]
  simp only [counts, count, slots, Rules.containerItems_steps_of_quiescentBE h,
    Rules.overflow_steps_of_quiescentBE h]
  circuit_decide

assert_standard_axioms finished_for_ever

end Redstone.Theorems.Hopper.FullStack
