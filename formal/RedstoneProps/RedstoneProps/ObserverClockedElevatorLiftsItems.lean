import RedstoneProps.DropperPushesIntoContainer.Basic
import RedstoneProps.ButtonGivesFixedLengthPulse.TraceTicks

/-!
# A dropper elevator that clocks itself with two observers

```
y = 4    C               C  chest
y = 3    D               D  droppers facing up
y = 2    D  A> <B        A, B  observers that look at each other
y = 1    D
         x = 0  1  2
```

The dropper column of `Elevator.lean` (three droppers that face up, a chest on top) driven by
the observer clock of `formal/RedstoneProps/RedstoneProps/ObserverClockAlternates.lean` instead of a
button. Observer `A` has its face towards `B` and its back against the middle dropper; `B` looks
back at `A`. The clock starts when `B` is placed and runs until one of the two is broken, so the
elevator needs no input per item: it empties the lowest dropper by itself.

When `A` pulses, its back powers the middle dropper strongly; the middle dropper is a full
block, so the droppers above and below it are powered through it. The update reaches exactly
these three blocks. All three become `triggered` in the game tick in which `A` switches on
and are ticked together four game ticks later, in the order middle, bottom, top (the order in
which `A` updates them).

The clock has a period of 6 game ticks (`Observer/Clock.lean`): `A` is on after the game
ticks 2 and 3, 8 and 9, 14 and 15, and so on, `B` being placed before game tick 1. So the
droppers fire in the game ticks 6, 12, 18, 24.

The lowest dropper holds three pieces of redstone. What is proved:

* `pulses`: after which of the first 26 game ticks `A` is on, and that the three droppers
  are `triggered` exactly then.
* `lifting`: **what a pulse does to the items**, as the list of the items in (bottom, middle,
  top, chest) after each of the game ticks 1 to 26. A pulse does *not* lift every item one
  level. The three droppers fire in the order middle, bottom, top, so an item in the middle
  dropper is passed to the top dropper and on into the chest within one pulse (two levels),
  while an item in the bottom dropper rises one level, and the bottom dropper gives one item
  per pulse:

  | fires in game tick | bottom | middle | top | chest |
  |---|---|---|---|---|
  | (start) | 3 | 0 | 0 | 0 |
  | 6 | 2 | 1 | 0 | 0 |
  | 12 | 1 | 1 | 0 | 1 |
  | 18 | 0 | 1 | 0 | 2 |
  | 24 | 0 | 0 | 0 | 3 |

  **So `k` items are in the chest after `k + 1` pulses**, here for `k` from 1 to 3: the first
  item needs two pulses, and each further pulse delivers one more. The top dropper never
  holds an item between two game ticks.
* `conservation`: after every one of the 36 game ticks the four containers hold three items.
* `stopped`: observer `B` is broken before game tick 27. The clock stops; after game tick 36
  the level is at rest with the three items in the chest, for ever.

Each dropper has at most one filled slot, so the slot it picks does not depend on the level's
random number generator. The level is loaded raw without `B` and is at rest (`start`).

The layout is this file's: a clock of two observers set against a dropper column, both of
which are the community's. The dropper elevators of the catalogues that clock themselves have
a comparator at the lowest dropper that switches the clock off when it is empty; here the
clock runs on, firing empty droppers, until `B` is broken. A statement for every number of
items, or for a column of any height, is not proved: each is another level.

Checked against the server: the level is also a recorded scenario,
`conformance/data/scenarios/dispenser/observer-clock-elevator.json`, with the inputs of this file
(some of them repeated), so the conformance driver compares the model with the real server on it,
game tick by game tick. That tests the model; it is not part of the proof.
-/

set_option Elab.async false

namespace Redstone.Theorems.Dropper.ObserverClockElevator

open Redstone.Theorems.Pulse

/-- The lowest dropper, where the items start. -/
def bottom : Pos := ⟨0, 1, 0⟩

/-- The middle dropper, which observer `A` powers. -/
def middle : Pos := ⟨0, 2, 0⟩

/-- The highest dropper. -/
def top : Pos := ⟨0, 3, 0⟩

/-- The chest. -/
def chest : Pos := ⟨0, 4, 0⟩

/-- Observer `A`: its face is towards `B`, its back against the middle dropper. -/
def a : Pos := ⟨1, 2, 0⟩

/-- Observer `B`, placed to start the clock. -/
def b : Pos := ⟨2, 2, 0⟩

/-- Three droppers facing up with a chest on top, and observer `A`. The lowest dropper holds
three pieces of redstone. -/
def circuit : Level :=
  .ofCells [(bottom, .dropper ⟨.up, false⟩), (middle, .dropper ⟨.up, false⟩),
    (top, .dropper ⟨.up, false⟩), (chest, .chest ⟨.north, .single, false⟩),
    (a, .observer ⟨.east, false⟩)]
    [(bottom, .dropper { items := (Inventory.empty 9).setItem 0 (.of "minecraft:redstone" 3) })]

/-- Observer `B` is placed before game tick 1 and broken before game tick 27; 36 game
ticks. -/
def schedule : Schedule :=
  .first [.set b (.observer ⟨.west, false⟩)] 26 ++ .first [.destroy b] 10

checkpoints state := schedule from circuit

/-- The number of items in the container at `p`. -/
def count (l : Level) (p : Pos) : Option ℕ := itemTotal l [p]

/-- The items in the bottom, middle and top dropper and in the chest. -/
def counts (l : Level) : Option (ℕ × ℕ × ℕ × ℕ) := do
  return (← count l bottom, ← count l middle, ← count l top, ← count l chest)

/-- Is observer `A` on, and which of the three droppers (bottom, middle, top) are
`triggered`. -/
def firing (l : Level) : Option (Bool × List Block) := do
  return (← observerOn l a, l.blocksAt [bottom, middle, top])

/-- The three droppers, all `triggered` or none. -/
def droppers (t : Bool) : List Block :=
  [.dropper ⟨.up, t⟩, .dropper ⟨.up, t⟩, .dropper ⟨.up, t⟩]

/-- Without observer `B` the level is at rest, with the three items in the lowest dropper. -/
theorem start : circuit.Quiescent ∧ counts circuit = some (3, 0, 0, 0) := by
  circuit_decide

assert_standard_axioms start

/-- One period of the clock as seen at the droppers: `A` on and the droppers triggered for two
game ticks, then four game ticks off. -/
def period : List (Option (Bool × List Block)) :=
  List.replicate 2 (some (true, droppers true)) ++ List.replicate 4 (some (false, droppers false))

/-- **The pulses.** Observer `A` is on after the game ticks 2 and 3, 8 and 9, 14 and 15, 20 and
21, and 26, and the three droppers are `triggered` exactly then. -/
theorem pulses :
    after firing schedule circuit (List.range' 1 26) =
      some (false, droppers false) :: (period ++ period ++ period ++ period) ++
        [some (true, droppers true)] := by
  unfold_ticks 1 26
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 26
  circuit_decide

assert_standard_axioms pulses

/-- **Where the items are**, as (bottom, middle, top, chest) after each of the game ticks 1 to
26. The droppers fire in the game ticks 6, 12, 18 and 24. The first item needs two pulses to
reach the chest; from then on every pulse delivers one. -/
theorem lifting :
    after counts schedule circuit (List.range' 1 26) =
        List.replicate 5 (some (3, 0, 0, 0)) ++ List.replicate 6 (some (2, 1, 0, 0)) ++
          List.replicate 6 (some (1, 1, 0, 1)) ++ List.replicate 6 (some (0, 1, 0, 2)) ++
          List.replicate 3 (some (0, 0, 0, 3)) ∧
      (rules.runSchedule (schedule.take 26) circuit).overflow = false := by
  unfold_ticks 1 26
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 26
  circuit_decide

assert_standard_axioms lifting

/-- **No item is lost or made**: after every one of the 36 game ticks the three droppers and
the chest hold three items together. -/
theorem conservation :
    after (itemTotal · [bottom, middle, top, chest]) schedule circuit (List.range' 1 36) =
      List.replicate 36 (some 3) := by
  unfold_ticks 1 36
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 36
  circuit_decide

assert_standard_axioms conservation

/-- **Breaking an observer stops the elevator.** Observer `B` is broken before game tick 27.
After game tick 36 the level is at rest: `A` is off, no dropper is triggered, and the three
items are in the chest, after any number of further game ticks. -/
theorem stopped (n : ℕ) :
    firing (rules.steps n (rules.runSchedule schedule circuit)) = some (false, droppers false) ∧
      contents (rules.steps n (rules.runSchedule schedule circuit)) chest =
        some [(0, "minecraft:redstone", 3)] ∧
      (rules.steps n (rules.runSchedule schedule circuit)).overflow = false := by
  rw [state_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [firing, observerOn, contents_advance, Level.blockAt_advance,
    Level.blocksAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms stopped

end Redstone.Theorems.Dropper.ObserverClockElevator
