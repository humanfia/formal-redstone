import RedstoneProps.QuiescentLevelStaysForever.Circuit
import RedstoneProps.RestingHoppersStayForever
import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# A barrel that fills up, read by a comparator, tick by tick

A barrel under a hopper, with a comparator that measures the barrel and a piece of redstone
dust behind the comparator: the measuring end of every storage system that reports how full it
is.

```
y = 2:   H            H hopper, facing down, with three pieces of redstone
y = 1:   B  C  d      B barrel, C comparator (reads the barrel, gives to the east), d dust
y = 0:      #  #      stone under the comparator and the dust
x =      0  1  2
```

A barrel has 27 slots, 1728 items when full. A comparator reads `⌊1 + 14 · fullness⌋` from a
container that is not empty (`AbstractContainerMenu.getRedstoneSignalFromContainer`), so the
signal is 1 up to 123 items and 2 from the 124th (`1 + 14 · 124 / 1728 = 2.004…`). The barrel
starts with 122 items and the hopper adds three, 8 game ticks apart.

What is proved, for a run of 20 game ticks without input, as the list of (items in the barrel,
power of the dust) after each game tick:

* `fills_and_reads`: the barrel holds 123 items after game tick 1, 124 after game tick 9 and
  125 after game tick 17. **The dust goes from 1 to 2 after game tick 11**: two game ticks (one
  redstone tick, the delay of a comparator) after the 124th item arrived, and the first and the
  third item change nothing.
* `full_reading_for_ever`: after game tick 20 the hopper is empty and the level is at rest in
  the sense of `Level.QuiescentBE`: the barrel keeps its 125 items and the dust its power 2 for
  ever.

The level is loaded raw in the state the game is in with 122 items in the barrel: the
comparator is on, its block entity holds the output 1, and the dust has power 1. It is not
quiescent (it has a hopper). The barrel's property `open` (whether a player has it open) plays
no part; it is `false` throughout.

This is the run that `Fullness.barrel_reads` could not follow when it was written (the command
`checkpoints` could not write a barrel). Not proved: the reading as a function of the number of
items for a variable number;
`formal/RedstoneProps/RedstoneProps/ContainerSignalMatchesClosedForm.lean` has the formula.

Checked against the server: the level is also a recorded scenario,
`conformance/data/scenarios/comparator/barrel-filling.json`, with the inputs of this file (some of
them repeated), so the conformance driver compares the model with the real server on it, game tick
by game tick. That tests the model; it is not part of the proof.
-/

set_option Elab.async false

namespace Redstone.Theorems.ContainerSignal.BarrelFilling

open Redstone.Theorems.Pulse

/-- The hopper above the barrel. -/
def hopper : Pos := ⟨0, 2, 0⟩

/-- The barrel. -/
def barrel : Pos := ⟨0, 1, 0⟩

/-- The comparator. -/
def comparator : Pos := ⟨1, 1, 0⟩

/-- The dust behind the comparator. -/
def dust : Pos := ⟨2, 1, 0⟩

/-- The contents of the barrel at the start: a full stack and 58 more pieces of redstone, 122
items. -/
def stored : Inventory :=
  ((Inventory.empty 27).setItem 0 (.of "minecraft:redstone" 64)).setItem 1
    (.of "minecraft:redstone" 58)

/-- The hopper over the barrel, the comparator on with output 1, the dust at power 1. -/
def circuit : Level :=
  .ofCells [(hopper, .hopper ⟨true, .down⟩), (barrel, .barrel ⟨.north, false⟩),
      (⟨1, 0, 0⟩, .plain .stone), (⟨2, 0, 0⟩, .plain .stone),
      (comparator, blk% "minecraft:comparator[facing=west,mode=compare,powered=true]"),
      (dust,
        blk% "minecraft:redstone_wire[east=side,north=none,power=1,south=none,west=side]")]
    [(hopper, .hopper { items := (Inventory.empty 5).setItem 0 (.of "minecraft:redstone" 3) }),
      (barrel, .barrel { items := stored }),
      (comparator, .comparator { output := 1, below := 0 })]

/-- Twenty game ticks without input. -/
def schedule : Schedule := .idle 20

/-- The number of items in the container at `p`; `none` if there is none. -/
def count (l : Level) (p : Pos) : Option ℕ :=
  (l.containerItems p).map fun items => (items.map (·.count)).sum

/-- The number of items in the barrel and the power of the dust. -/
def observe (l : Level) : Option (ℕ × ℕ) := do return (← count l barrel, ← l.dustPower dust)

checkpoints state := schedule from circuit

/-- The level as loaded: 122 items in the barrel, three in the hopper, the dust at 1. -/
theorem start : observe circuit = some (122, 1) ∧ count circuit hopper = some 3 := by
  circuit_decide

assert_standard_axioms start

/-- **The barrel fills, and the comparator follows the 124th item two game ticks later.**
(items in the barrel, power of the dust) after each of the game ticks 1 to 20. -/
theorem fills_and_reads :
    after observe schedule circuit (List.range' 1 20) =
        List.replicate 8 (some (123, 1)) ++ List.replicate 2 (some (124, 1)) ++
          List.replicate 6 (some (124, 2)) ++ List.replicate 4 (some (125, 2)) ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [show List.range' 1 20 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20] from by decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 20
  rw [state_run]
  circuit_decide

assert_standard_axioms fills_and_reads

/-- **The reading stays.** After game tick 20 the hopper is empty and has nothing to pull: the
level is at rest but for the ticking of the hopper, and after any number of further game ticks
the barrel holds 125 items, the dust has power 2 and the model has reached no bound. -/
theorem full_reading_for_ever (n : ℕ) :
    count (rules.steps n (rules.runSchedule schedule circuit)) barrel = some 125 ∧
      count (rules.steps n (rules.runSchedule schedule circuit)) hopper = some 0 ∧
      (rules.steps n (rules.runSchedule schedule circuit)).blockAt dust =
        blk% "minecraft:redstone_wire[east=side,north=none,power=2,south=none,west=side]" ∧
      (rules.steps n (rules.runSchedule schedule circuit)).overflow = false := by
  have h : state_20.QuiescentBE := by circuit_decide
  rw [state_run]
  simp only [count, Rules.containerItems_steps_of_quiescentBE h,
    Rules.blockAt_steps_of_quiescentBE h, Rules.overflow_steps_of_quiescentBE h]
  circuit_decide

assert_standard_axioms full_reading_for_ever

end Redstone.Theorems.ContainerSignal.BarrelFilling
