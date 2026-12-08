import RedstoneProps.QuiescentLevelStaysForever.Circuit
import RedstoneProps.ShiftInvarianceHoppersBesideRedstone

/-!
# A hopper clock read by a comparator runs for ever

Two hoppers that point into each other pass their items back and forth
(`formal/RedstoneProps/RedstoneProps/FacingHoppersBounceItem.lean`). Here a comparator reads one of
them and lights a lamp: the smallest clock made of hoppers whose output is a redstone signal. This
is **not Etho's hopper clock** and not a layout players build as a clock: it is the smallest level
of hoppers next to a comparator that reacts, and only with one item does the lamp blink. With two
and three items the items go round but the lamp stays lit (below).

Seen from the side, `x` to the right:

```
y =  0:   H>  <H   C   L      H>, <H: hoppers pointing into each other
y = -1:            s          C: comparator reading the right hopper;  L: redstone lamp
x:        0    1   2   3      s: stone under the comparator
```

The level is loaded raw with the items in the left hopper, the comparator off and the lamp
off: every block agrees with its neighbours.

What is proved, for one, two and three items, **for every number of game ticks**:

* **One item** (`lamp_for_ever_one`, `counts_for_ever_one`): from game tick 3 on the lamp is
  lit for 11 game ticks and dark for 3, with a period of 14 game ticks, for ever; the item is
  in the right hopper for the first 5 game ticks of the period, in the left hopper for the
  next 7, and in the right hopper for the last 2.
* **Two and three items** (`lamp_for_ever_two`, `lamp_for_ever_three`, `counts_for_ever_two`,
  `counts_for_ever_three`): from game tick 10 on the lamp is lit for ever. The right hopper is
  never empty for long enough: in one game tick of every eight it has passed its item on, and
  it receives the next one in the following game tick, before the comparator has reacted. The
  items go round with a period of 8 game ticks.
* `overflow_for_ever_one`, `_two`, `_three`: no bound of the model is ever reached.
* `level_for_ever_one`, `_two`, `_three`: the whole level `n` game ticks later is the level
  of the evaluated run after `n % period` game ticks, moved on in time by the whole periods
  (`Level.shiftStamped`): the game time, the time stamps of the two hoppers and the due times
  and order of the scheduled ticks are later, and nothing else differs, the random number
  generator included.

The cycle certificates (`cycle_one`, `cycle_two`, `cycle_three`) are equations of whole
levels over one period; the statements for ever follow because the level is of the class
`ShiftInvariant.Joint`
(`formal/RedstoneProps/RedstoneProps/ShiftInvarianceHoppersBesideRedstone.lean`): hoppers next to a
comparator that reads them and a lamp that reacts, on which a game tick commutes with the time
shift.

## Not proved

* **Etho's hopper clock** (`HopperClock.lean`), in which two pistons move a block of redstone
  over the hoppers, for ever. Its certificates are one period. The class of levels for which
  the commutation is proved has no piston next to a container; the top of `Joint.lean` says
  what is missing (a statement about the positions the structure resolver lists).
* The periods for an arbitrary number of items.
* An output that alternates for two and three items: there is none in this layout, the lamp is
  lit for ever, and only the counts of the hoppers have the period of 8 game ticks.
-/

set_option Elab.async false

namespace Redstone.Theorems.ContainerSignal.ForeverHopperClock

/-- The left hopper, which points east. -/
def left : Pos := ⟨0, 0, 0⟩

/-- The right hopper, which points west, and which the comparator reads. -/
def right : Pos := ⟨1, 0, 0⟩

/-- The comparator. -/
def comparator : Pos := ⟨2, 0, 0⟩

/-- The lamp. -/
def lamp : Pos := ⟨3, 0, 0⟩

/-- The clock with `n` pieces of redstone in the left hopper. -/
def clock (n : ℕ) : Level :=
  .ofCells [(left, .hopper ⟨true, .east⟩), (right, .hopper ⟨true, .west⟩),
      (⟨2, -1, 0⟩, .plain .stone),
      (comparator, .comparator ⟨.west, .compare, false⟩),
      (lamp, .redstoneLamp ⟨false⟩)]
    [(left, .hopper { items := (Inventory.empty 5).setItem 0 (.of "minecraft:redstone" n) })]

/-- The clock with one item. -/
def clockOne : Level := clock 1

/-- The clock with two items. -/
def clockTwo : Level := clock 2

/-- The clock with three items. -/
def clockThree : Level := clock 3

/-- 17 game ticks without input: three to settle and one period of 14. -/
def schedule : Schedule := .idle 17

/-- 18 game ticks without input: ten to settle and one period of 8. -/
def scheduleMany : Schedule := .idle 18

checkpoints one := schedule from clockOne
checkpoints two := scheduleMany from clockTwo
checkpoints three := scheduleMany from clockThree

/-- Is the lamp lit? `none` if the lamp is not there, so that a dark lamp is never read off a
missing one. -/
def lit (l : Level) : Option Bool :=
  match l.blockAt lamp with
  | .redstoneLamp s => some s.lit
  | _ => none

/-- The numbers of items in the left and in the right hopper; `none` unless both are there. -/
def counts (l : Level) : Option (ℕ × ℕ) := do return (← l.itemCount left, ← l.itemCount right)

theorem lit_shiftStamped (l : Level) (dt dc : ℕ) : lit (l.shiftStamped dt dc) = lit l := rfl

assert_standard_axioms lit_shiftStamped

theorem counts_shiftStamped (l : Level) (dt dc : ℕ) :
    counts (l.shiftStamped dt dc) = counts l := by
  unfold counts
  rw [Level.itemCount_shiftStamped, Level.itemCount_shiftStamped]

assert_standard_axioms counts_shiftStamped

/-- At the start nothing is scheduled and the level has not reached a bound of the model. -/
theorem start :
    clockOne.pending = [] ∧ counts clockOne = some (1, 0) ∧ lit clockOne = some false ∧
      counts clockTwo = some (2, 0) ∧ counts clockThree = some (3, 0) := by
  circuit_decide

assert_standard_axioms start

/-! ### One -/

/-- **The cycle certificate.** 14 game ticks take the level after game tick 3 to itself,
moved on in time by 14 game ticks with 5 more ticks scheduled: every block, the block
entities with the time stamps of the hoppers, the scheduled ticks, every counter and the random
number generator. One period. -/
theorem cycle_one :
    rules.CycleStamped (rules.runSchedule (schedule.take 3) clockOne) 14 5 := by
  rw [one_run_3]
  exact (Rules.steps_of_runs (k := 3) (m := 14) one_run_3 one_run_17
    (by circuit_decide)).trans (Level.eq_of_beqBlocks (by circuit_decide))

assert_standard_axioms cycle_one

/-- The level after game tick 3 is of the class for which a game tick commutes with the time
shift: two hoppers with their block entities, a comparator with its block entity, a lamp, a
stone, air; no entity. -/
theorem inClass_one :
    ShiftInvariant.joint (rules.runSchedule (schedule.take 3) clockOne) = true := by
  rw [one_run_3]
  circuit_decide

assert_standard_axioms inClass_one

/-- **The level for ever.** `n` game ticks after game tick 3 the level is the level after
game tick `3 + n % 14` of the run, moved on in time by the whole periods
(`Level.shiftStamped`). -/
theorem level_for_ever_one (n : ℕ) :
    rules.steps n (rules.runSchedule (schedule.take 3) clockOne) =
      (rules.runSchedule (schedule.take (3 + n % 14)) clockOne).shiftStamped
        ((n / 14) * 14) ((n / 14) * 5) :=
  haveI := ShiftInvariant.covered_of_joint inClass_one
  ShiftInvariant.Joint.steps_cycleStamped_take cycle_one
    (ShiftInvariant.Joint.of_joint inClass_one) (by decide) (by circuit_decide) n

assert_standard_axioms level_for_ever_one

/-- One period, game tick by game tick: the lamp, where the items are, and that no bound of
the model is reached, after the game ticks 3 to 16. -/
theorem period_one (i : ℕ) (hi : i < 14) :
    lit (rules.runSchedule (schedule.take (3 + i)) clockOne) = some (decide (i < 11)) ∧
      counts (rules.runSchedule (schedule.take (3 + i)) clockOne) =
        some (if i < 5 then (0, 1) else if i < 12 then (1, 0) else (0, 1)) ∧
      (rules.runSchedule (schedule.take (3 + i)) clockOne).overflow = false := by
  interval_cases i
  · change lit (rules.runSchedule (schedule.take 3) clockOne) = _ ∧
      counts (rules.runSchedule (schedule.take 3) clockOne) = _ ∧
      (rules.runSchedule (schedule.take 3) clockOne).overflow = false
    rw [one_run_3]
    circuit_decide
  · change lit (rules.runSchedule (schedule.take 4) clockOne) = _ ∧
      counts (rules.runSchedule (schedule.take 4) clockOne) = _ ∧
      (rules.runSchedule (schedule.take 4) clockOne).overflow = false
    rw [one_run_4]
    circuit_decide
  · change lit (rules.runSchedule (schedule.take 5) clockOne) = _ ∧
      counts (rules.runSchedule (schedule.take 5) clockOne) = _ ∧
      (rules.runSchedule (schedule.take 5) clockOne).overflow = false
    rw [one_run_5]
    circuit_decide
  · change lit (rules.runSchedule (schedule.take 6) clockOne) = _ ∧
      counts (rules.runSchedule (schedule.take 6) clockOne) = _ ∧
      (rules.runSchedule (schedule.take 6) clockOne).overflow = false
    rw [one_run_6]
    circuit_decide
  · change lit (rules.runSchedule (schedule.take 7) clockOne) = _ ∧
      counts (rules.runSchedule (schedule.take 7) clockOne) = _ ∧
      (rules.runSchedule (schedule.take 7) clockOne).overflow = false
    rw [one_run_7]
    circuit_decide
  · change lit (rules.runSchedule (schedule.take 8) clockOne) = _ ∧
      counts (rules.runSchedule (schedule.take 8) clockOne) = _ ∧
      (rules.runSchedule (schedule.take 8) clockOne).overflow = false
    rw [one_run_8]
    circuit_decide
  · change lit (rules.runSchedule (schedule.take 9) clockOne) = _ ∧
      counts (rules.runSchedule (schedule.take 9) clockOne) = _ ∧
      (rules.runSchedule (schedule.take 9) clockOne).overflow = false
    rw [one_run_9]
    circuit_decide
  · change lit (rules.runSchedule (schedule.take 10) clockOne) = _ ∧
      counts (rules.runSchedule (schedule.take 10) clockOne) = _ ∧
      (rules.runSchedule (schedule.take 10) clockOne).overflow = false
    rw [one_run_10]
    circuit_decide
  · change lit (rules.runSchedule (schedule.take 11) clockOne) = _ ∧
      counts (rules.runSchedule (schedule.take 11) clockOne) = _ ∧
      (rules.runSchedule (schedule.take 11) clockOne).overflow = false
    rw [one_run_11]
    circuit_decide
  · change lit (rules.runSchedule (schedule.take 12) clockOne) = _ ∧
      counts (rules.runSchedule (schedule.take 12) clockOne) = _ ∧
      (rules.runSchedule (schedule.take 12) clockOne).overflow = false
    rw [one_run_12]
    circuit_decide
  · change lit (rules.runSchedule (schedule.take 13) clockOne) = _ ∧
      counts (rules.runSchedule (schedule.take 13) clockOne) = _ ∧
      (rules.runSchedule (schedule.take 13) clockOne).overflow = false
    rw [one_run_13]
    circuit_decide
  · change lit (rules.runSchedule (schedule.take 14) clockOne) = _ ∧
      counts (rules.runSchedule (schedule.take 14) clockOne) = _ ∧
      (rules.runSchedule (schedule.take 14) clockOne).overflow = false
    rw [one_run_14]
    circuit_decide
  · change lit (rules.runSchedule (schedule.take 15) clockOne) = _ ∧
      counts (rules.runSchedule (schedule.take 15) clockOne) = _ ∧
      (rules.runSchedule (schedule.take 15) clockOne).overflow = false
    rw [one_run_15]
    circuit_decide
  · change lit (rules.runSchedule (schedule.take 16) clockOne) = _ ∧
      counts (rules.runSchedule (schedule.take 16) clockOne) = _ ∧
      (rules.runSchedule (schedule.take 16) clockOne).overflow = false
    rw [one_run_16]
    circuit_decide

assert_standard_axioms period_one

/-- **The lamp blinks for ever.** `n` game ticks after game tick 3 it is lit if `n % 14 < 11`
and dark otherwise: lit for 11 game ticks, dark for 3, with a period of 14 game ticks. -/
theorem lamp_for_ever_one (n : ℕ) :
    lit (rules.steps n (rules.runSchedule (schedule.take 3) clockOne)) =
      some (decide (n % 14 < 11)) := by
  rw [level_for_ever_one, lit_shiftStamped]
  exact (period_one (n % 14) (Nat.mod_lt n (by decide))).1

assert_standard_axioms lamp_for_ever_one

/-- **The item for ever.** `n` game ticks after game tick 3 it is in the right hopper if
`n % 14 < 5`, in the left hopper if `5 ≤ n % 14 < 12`, and in the right hopper again for the
last two game ticks of the period. -/
theorem counts_for_ever_one (n : ℕ) :
    counts (rules.steps n (rules.runSchedule (schedule.take 3) clockOne)) =
      some (if n % 14 < 5 then (0, 1) else if n % 14 < 12 then (1, 0) else (0, 1)) := by
  rw [level_for_ever_one, counts_shiftStamped]
  exact (period_one (n % 14) (Nat.mod_lt n (by decide))).2.1

assert_standard_axioms counts_for_ever_one

/-- **The clock never reaches a bound of the model.** -/
theorem overflow_for_ever_one (n : ℕ) :
    (rules.steps n (rules.runSchedule (schedule.take 3) clockOne)).overflow = false := by
  rw [level_for_ever_one, Level.overflow_shiftStamped]
  exact (period_one (n % 14) (Nat.mod_lt n (by decide))).2.2

assert_standard_axioms overflow_for_ever_one

/-! ### Two -/

/-- **The cycle certificate.** 8 game ticks take the level after game tick 10 to itself,
moved on in time by 8 game ticks with 1 more tick scheduled: every block, the block
entities with the time stamps of the hoppers, the scheduled ticks, every counter and the random
number generator. One period. -/
theorem cycle_two :
    rules.CycleStamped (rules.runSchedule (scheduleMany.take 10) clockTwo) 8 1 := by
  rw [two_run_10]
  exact (Rules.steps_of_runs (k := 10) (m := 8) two_run_10 two_run_18
    (by circuit_decide)).trans (Level.eq_of_beqBlocks (by circuit_decide))

assert_standard_axioms cycle_two

/-- The level after game tick 10 is of the class for which a game tick commutes with the time
shift: two hoppers with their block entities, a comparator with its block entity, a lamp, a
stone, air; no entity. -/
theorem inClass_two :
    ShiftInvariant.joint (rules.runSchedule (scheduleMany.take 10) clockTwo) = true := by
  rw [two_run_10]
  circuit_decide

assert_standard_axioms inClass_two

/-- **The level for ever.** `n` game ticks after game tick 10 the level is the level after
game tick `10 + n % 8` of the run, moved on in time by the whole periods
(`Level.shiftStamped`). -/
theorem level_for_ever_two (n : ℕ) :
    rules.steps n (rules.runSchedule (scheduleMany.take 10) clockTwo) =
      (rules.runSchedule (scheduleMany.take (10 + n % 8)) clockTwo).shiftStamped
        ((n / 8) * 8) ((n / 8) * 1) :=
  haveI := ShiftInvariant.covered_of_joint inClass_two
  ShiftInvariant.Joint.steps_cycleStamped_take cycle_two
    (ShiftInvariant.Joint.of_joint inClass_two) (by decide) (by circuit_decide) n

assert_standard_axioms level_for_ever_two

/-- One period, game tick by game tick: the lamp, where the items are, and that no bound of
the model is reached, after the game ticks 10 to 17. -/
theorem period_two (i : ℕ) (hi : i < 8) :
    lit (rules.runSchedule (scheduleMany.take (10 + i)) clockTwo) = some true ∧
      counts (rules.runSchedule (scheduleMany.take (10 + i)) clockTwo) =
        some (if i = 6 then (2, 0) else (1, 1)) ∧
      (rules.runSchedule (scheduleMany.take (10 + i)) clockTwo).overflow = false := by
  interval_cases i
  · change lit (rules.runSchedule (scheduleMany.take 10) clockTwo) = _ ∧
      counts (rules.runSchedule (scheduleMany.take 10) clockTwo) = _ ∧
      (rules.runSchedule (scheduleMany.take 10) clockTwo).overflow = false
    rw [two_run_10]
    circuit_decide
  · change lit (rules.runSchedule (scheduleMany.take 11) clockTwo) = _ ∧
      counts (rules.runSchedule (scheduleMany.take 11) clockTwo) = _ ∧
      (rules.runSchedule (scheduleMany.take 11) clockTwo).overflow = false
    rw [two_run_11]
    circuit_decide
  · change lit (rules.runSchedule (scheduleMany.take 12) clockTwo) = _ ∧
      counts (rules.runSchedule (scheduleMany.take 12) clockTwo) = _ ∧
      (rules.runSchedule (scheduleMany.take 12) clockTwo).overflow = false
    rw [two_run_12]
    circuit_decide
  · change lit (rules.runSchedule (scheduleMany.take 13) clockTwo) = _ ∧
      counts (rules.runSchedule (scheduleMany.take 13) clockTwo) = _ ∧
      (rules.runSchedule (scheduleMany.take 13) clockTwo).overflow = false
    rw [two_run_13]
    circuit_decide
  · change lit (rules.runSchedule (scheduleMany.take 14) clockTwo) = _ ∧
      counts (rules.runSchedule (scheduleMany.take 14) clockTwo) = _ ∧
      (rules.runSchedule (scheduleMany.take 14) clockTwo).overflow = false
    rw [two_run_14]
    circuit_decide
  · change lit (rules.runSchedule (scheduleMany.take 15) clockTwo) = _ ∧
      counts (rules.runSchedule (scheduleMany.take 15) clockTwo) = _ ∧
      (rules.runSchedule (scheduleMany.take 15) clockTwo).overflow = false
    rw [two_run_15]
    circuit_decide
  · change lit (rules.runSchedule (scheduleMany.take 16) clockTwo) = _ ∧
      counts (rules.runSchedule (scheduleMany.take 16) clockTwo) = _ ∧
      (rules.runSchedule (scheduleMany.take 16) clockTwo).overflow = false
    rw [two_run_16]
    circuit_decide
  · change lit (rules.runSchedule (scheduleMany.take 17) clockTwo) = _ ∧
      counts (rules.runSchedule (scheduleMany.take 17) clockTwo) = _ ∧
      (rules.runSchedule (scheduleMany.take 17) clockTwo).overflow = false
    rw [two_run_17]
    circuit_decide

assert_standard_axioms period_two

/-- **With two items the lamp is lit for ever**, from game tick 10 on. -/
theorem lamp_for_ever_two (n : ℕ) :
    lit (rules.steps n (rules.runSchedule (scheduleMany.take 10) clockTwo)) =
      some true := by
  rw [level_for_ever_two, lit_shiftStamped]
  exact (period_two (n % 8) (Nat.mod_lt n (by decide))).1

assert_standard_axioms lamp_for_ever_two

/-- **The two items for ever.** One is in each hopper, except in one game tick of every
eight, in which both are in the left hopper. -/
theorem counts_for_ever_two (n : ℕ) :
    counts (rules.steps n (rules.runSchedule (scheduleMany.take 10) clockTwo)) =
      some (if n % 8 = 6 then (2, 0) else (1, 1)) := by
  rw [level_for_ever_two, counts_shiftStamped]
  exact (period_two (n % 8) (Nat.mod_lt n (by decide))).2.1

assert_standard_axioms counts_for_ever_two

/-- **The clock never reaches a bound of the model.** -/
theorem overflow_for_ever_two (n : ℕ) :
    (rules.steps n (rules.runSchedule (scheduleMany.take 10) clockTwo)).overflow = false := by
  rw [level_for_ever_two, Level.overflow_shiftStamped]
  exact (period_two (n % 8) (Nat.mod_lt n (by decide))).2.2

assert_standard_axioms overflow_for_ever_two

/-! ### Three -/

/-- **The cycle certificate.** 8 game ticks take the level after game tick 10 to itself,
moved on in time by 8 game ticks with 1 more tick scheduled: every block, the block
entities with the time stamps of the hoppers, the scheduled ticks, every counter and the random
number generator. One period. -/
theorem cycle_three :
    rules.CycleStamped (rules.runSchedule (scheduleMany.take 10) clockThree) 8 1 := by
  rw [three_run_10]
  exact (Rules.steps_of_runs (k := 10) (m := 8) three_run_10 three_run_18
    (by circuit_decide)).trans (Level.eq_of_beqBlocks (by circuit_decide))

assert_standard_axioms cycle_three

/-- The level after game tick 10 is of the class for which a game tick commutes with the time
shift: two hoppers with their block entities, a comparator with its block entity, a lamp, a
stone, air; no entity. -/
theorem inClass_three :
    ShiftInvariant.joint (rules.runSchedule (scheduleMany.take 10) clockThree) = true := by
  rw [three_run_10]
  circuit_decide

assert_standard_axioms inClass_three

/-- **The level for ever.** `n` game ticks after game tick 10 the level is the level after
game tick `10 + n % 8` of the run, moved on in time by the whole periods
(`Level.shiftStamped`). -/
theorem level_for_ever_three (n : ℕ) :
    rules.steps n (rules.runSchedule (scheduleMany.take 10) clockThree) =
      (rules.runSchedule (scheduleMany.take (10 + n % 8)) clockThree).shiftStamped
        ((n / 8) * 8) ((n / 8) * 1) :=
  haveI := ShiftInvariant.covered_of_joint inClass_three
  ShiftInvariant.Joint.steps_cycleStamped_take cycle_three
    (ShiftInvariant.Joint.of_joint inClass_three) (by decide) (by circuit_decide) n

assert_standard_axioms level_for_ever_three

/-- One period, game tick by game tick: the lamp, where the items are, and that no bound of
the model is reached, after the game ticks 10 to 17. -/
theorem period_three (i : ℕ) (hi : i < 8) :
    lit (rules.runSchedule (scheduleMany.take (10 + i)) clockThree) = some true ∧
      counts (rules.runSchedule (scheduleMany.take (10 + i)) clockThree) =
        some (if i = 6 then (3, 0) else (2, 1)) ∧
      (rules.runSchedule (scheduleMany.take (10 + i)) clockThree).overflow = false := by
  interval_cases i
  · change lit (rules.runSchedule (scheduleMany.take 10) clockThree) = _ ∧
      counts (rules.runSchedule (scheduleMany.take 10) clockThree) = _ ∧
      (rules.runSchedule (scheduleMany.take 10) clockThree).overflow = false
    rw [three_run_10]
    circuit_decide
  · change lit (rules.runSchedule (scheduleMany.take 11) clockThree) = _ ∧
      counts (rules.runSchedule (scheduleMany.take 11) clockThree) = _ ∧
      (rules.runSchedule (scheduleMany.take 11) clockThree).overflow = false
    rw [three_run_11]
    circuit_decide
  · change lit (rules.runSchedule (scheduleMany.take 12) clockThree) = _ ∧
      counts (rules.runSchedule (scheduleMany.take 12) clockThree) = _ ∧
      (rules.runSchedule (scheduleMany.take 12) clockThree).overflow = false
    rw [three_run_12]
    circuit_decide
  · change lit (rules.runSchedule (scheduleMany.take 13) clockThree) = _ ∧
      counts (rules.runSchedule (scheduleMany.take 13) clockThree) = _ ∧
      (rules.runSchedule (scheduleMany.take 13) clockThree).overflow = false
    rw [three_run_13]
    circuit_decide
  · change lit (rules.runSchedule (scheduleMany.take 14) clockThree) = _ ∧
      counts (rules.runSchedule (scheduleMany.take 14) clockThree) = _ ∧
      (rules.runSchedule (scheduleMany.take 14) clockThree).overflow = false
    rw [three_run_14]
    circuit_decide
  · change lit (rules.runSchedule (scheduleMany.take 15) clockThree) = _ ∧
      counts (rules.runSchedule (scheduleMany.take 15) clockThree) = _ ∧
      (rules.runSchedule (scheduleMany.take 15) clockThree).overflow = false
    rw [three_run_15]
    circuit_decide
  · change lit (rules.runSchedule (scheduleMany.take 16) clockThree) = _ ∧
      counts (rules.runSchedule (scheduleMany.take 16) clockThree) = _ ∧
      (rules.runSchedule (scheduleMany.take 16) clockThree).overflow = false
    rw [three_run_16]
    circuit_decide
  · change lit (rules.runSchedule (scheduleMany.take 17) clockThree) = _ ∧
      counts (rules.runSchedule (scheduleMany.take 17) clockThree) = _ ∧
      (rules.runSchedule (scheduleMany.take 17) clockThree).overflow = false
    rw [three_run_17]
    circuit_decide

assert_standard_axioms period_three

/-- **With three items the lamp is lit for ever**, from game tick 10 on. -/
theorem lamp_for_ever_three (n : ℕ) :
    lit (rules.steps n (rules.runSchedule (scheduleMany.take 10) clockThree)) =
      some true := by
  rw [level_for_ever_three, lit_shiftStamped]
  exact (period_three (n % 8) (Nat.mod_lt n (by decide))).1

assert_standard_axioms lamp_for_ever_three

/-- **The three items for ever.** Two are in the left hopper and one in the right, except in
one game tick of every eight, in which all three are in the left hopper. -/
theorem counts_for_ever_three (n : ℕ) :
    counts (rules.steps n (rules.runSchedule (scheduleMany.take 10) clockThree)) =
      some (if n % 8 = 6 then (3, 0) else (2, 1)) := by
  rw [level_for_ever_three, counts_shiftStamped]
  exact (period_three (n % 8) (Nat.mod_lt n (by decide))).2.1

assert_standard_axioms counts_for_ever_three

/-- **The clock never reaches a bound of the model.** -/
theorem overflow_for_ever_three (n : ℕ) :
    (rules.steps n (rules.runSchedule (scheduleMany.take 10) clockThree)).overflow = false := by
  rw [level_for_ever_three, Level.overflow_shiftStamped]
  exact (period_three (n % 8) (Nat.mod_lt n (by decide))).2.2

assert_standard_axioms overflow_for_ever_three

end Redstone.Theorems.ContainerSignal.ForeverHopperClock
