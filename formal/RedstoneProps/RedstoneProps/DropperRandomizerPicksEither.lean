import RedstoneProps.DropperPushesIntoContainer.Basic
import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# The dropper randomizer: a stick or a shovel, read by a comparator

This is the **"Analog 2-RNG"** of the Minecraft Wiki (`Redstone circuits/Miscellaneous`,
"Random number generator"), 1×3×2, with a lever for the input and a lamp behind two pieces
of dust for the output, as the wiki suggests ("connected to a line of two redstone dust so
that the output is 0 or not 0").

```
y = 1, seen from above (x to the east), one row on a stone floor at y = 0:

x =  -2   -1   0    1    2    3   4   5
      L    d   D>   <H   C>   d   d   M

L lever (the input)   d dust   D> dropper facing east   <H hopper pointing west (into D)
C> comparator reading H, output east   M redstone lamp
```

The dropper holds one stick (stacks to 64) and one stone shovel (does not stack). On a rising
edge it pushes one of the two, chosen at random, into the hopper. The comparator reads the
hopper: a stick is 1/64 of one of its five slots, which gives signal 1; a shovel is a full
slot, which gives 3. The output dust then has 1 and 0 (lamp dark) or 3 and 2 (lamp lit). The
dropper is powered by the dust pointing into it, which locks the hopper beside it, so the item
stays in the hopper until the input goes off; then the hopper gives it back to the dropper.

**Which item is chosen is the level's random number generator**: `DispenserBlockEntity.
getRandomSlot` draws from it. The theorem is an instance, not a law of the game: it is about
the generator of the raw level, which is that of seed 0 (`circuit.random = .ofSeed 0`), the
state the test harness also gives the server before game tick 1 (`conformance/data/FORMAT.md`), and
the level has nothing else that draws from it. For that state the four pulses of this run choose
the **stick, the stick, the shovel and the shovel**; that is a fact about this state of the
generator and is checked against the server by the recorded trace, not a property of the
circuit.

What is proved, four pulses of the lever (on for 10 game ticks, off for 14), each starting 24
game ticks after the one before (`picks`, `output`):

* in each pulse the item is in the hopper after the fourth game tick of the pulse, and back in
  the dropper after the eleventh (the game tick in which the lever goes off);
* the comparator gives 1 for the stick and 3 for the shovel from the sixth to the twelfth game
  tick of the pulse, and 0 otherwise; the lamp is lit only in the pulses with the shovel (from
  the sixth to the sixteenth game tick: it waits four game ticks of its own before it goes
  dark), and never in those with the stick;
* after the four pulses both items are back in the dropper.

The hopper is a ticking block entity, so no level here is quiescent; the statements are about
a bounded run. The level is loaded raw.
-/

set_option Elab.async false

-- The theorems are conjunctions of equations between tuples, and the instance that decides
-- such an equation is large.
set_option synthInstance.maxSize 100000

namespace Redstone.Theorems.Dropper.Randomizer

open Redstone.Theorems.Pulse

/-- The lever: the input. -/
def lever : Pos := ⟨-2, 1, 0⟩

/-- The dropper. -/
def dropper : Pos := ⟨0, 1, 0⟩

/-- The hopper, which points back into the dropper. -/
def hopper : Pos := ⟨1, 1, 0⟩

/-- The comparator that reads the hopper. -/
def comparator : Pos := ⟨2, 1, 0⟩

/-- The lamp behind the two pieces of output dust. -/
def lamp : Pos := ⟨5, 1, 0⟩

/-- A stick in slot 0 and a stone shovel in slot 1. -/
def items : Inventory :=
  ((Inventory.empty 9).setItem 0 (.of "minecraft:stick" 1)).setItem 1
    (.of "minecraft:stone_shovel" 1)

/-- The randomizer, the lever off. -/
def circuit : Level :=
  .ofCells ([-2, -1, 0, 1, 2, 3, 4].map (fun x => ((⟨x, 0, 0⟩ : Pos), Block.plain .stone)) ++ [
      (lever, .lever ⟨.floor, .north, false⟩),
      (⟨-1, 1, 0⟩, .redstoneWire ⟨.side, .none, 0, .none, .side⟩),
      (dropper, .dropper ⟨.east, false⟩), (hopper, .hopper ⟨true, .west⟩),
      (comparator, .comparator ⟨.west, .compare, false⟩),
      (⟨3, 1, 0⟩, .redstoneWire ⟨.side, .none, 0, .none, .side⟩),
      (⟨4, 1, 0⟩, .redstoneWire ⟨.side, .none, 0, .none, .side⟩),
      (lamp, .redstoneLamp ⟨false⟩)])
    [(dropper, .dropper { items })]

/-- One pulse: the lever on for 10 game ticks, then off for 14. -/
def pulse : Schedule := .first [.use lever .up] 10 ++ Schedule.first [.use lever .up] 14

/-- Four pulses; 96 game ticks. -/
def schedule : Schedule := pulse ++ pulse ++ pulse ++ pulse

/-- The output the comparator has stored; `none` if there is no comparator. -/
def output (l : Level) : Option ℕ :=
  match l.blockEntities comparator with
  | some (.comparator d) => some d.output
  | _ => none

/-- What is observed in every game tick: the comparator's output and the lamp. -/
def observe (l : Level) : Option (ℕ × Block) := do return (← output l, l.blockAt lamp)

/-- A dark lamp. -/
abbrev dark : Block := .redstoneLamp ⟨false⟩

/-- A lit lamp. -/
abbrev lit : Block := .redstoneLamp ⟨true⟩

/-- The output during one pulse that sends the item worth `s` into the hopper, after each of
its 24 game ticks: nothing for five game ticks, then `s` for seven game ticks; the lamp is
lit from the sixth to the sixteenth game tick if `s` reaches the lamp through two pieces of
dust (`s ≥ 2`). -/
def trace (s : ℕ) : List (Option (ℕ × Block)) :=
  let m : Block := if 2 ≤ s then lit else dark
  List.replicate 5 (some (0, dark)) ++ List.replicate 7 (some (s, m)) ++
    List.replicate 4 (some (0, m)) ++ List.replicate 8 (some (0, dark))

checkpoints state := schedule from circuit

/-- At the start the lever is off, the dropper holds the stick and the shovel, the hopper is
empty, the lamp is dark, nothing is scheduled, and the generator is that of seed 0. -/
theorem start :
    circuit.pending = [] ∧ circuit.random = .ofSeed 0 ∧
      contents circuit dropper =
        some [(0, "minecraft:stick", 1), (1, "minecraft:stone_shovel", 1)] ∧
      contents circuit hopper = some [] ∧ observe circuit = some (0, dark) := by
  circuit_decide

assert_standard_axioms start

/-- **Which item each pulse picks.** What the hopper holds after the fourth game tick of each
pulse (game ticks 4, 28, 52 and 76): the stick, the stick, the shovel, the shovel; and the
dropper holds both again after the eleventh, the game tick in which the lever goes off (game
ticks 11, 35, 59 and 83), and at the end. -/
theorem picks :
    contents (rules.runSchedule (schedule.take 4) circuit) hopper =
        some [(0, "minecraft:stick", 1)] ∧
      contents (rules.runSchedule (schedule.take 28) circuit) hopper =
        some [(0, "minecraft:stick", 1)] ∧
      contents (rules.runSchedule (schedule.take 52) circuit) hopper =
        some [(0, "minecraft:stone_shovel", 1)] ∧
      contents (rules.runSchedule (schedule.take 76) circuit) hopper =
        some [(0, "minecraft:stone_shovel", 1)] ∧
      itemTotal (rules.runSchedule (schedule.take 11) circuit) [dropper] = some 2 ∧
      itemTotal (rules.runSchedule (schedule.take 35) circuit) [dropper] = some 2 ∧
      itemTotal (rules.runSchedule (schedule.take 59) circuit) [dropper] = some 2 ∧
      itemTotal (rules.runSchedule (schedule.take 83) circuit) [dropper] = some 2 ∧
      contents (rules.runSchedule schedule circuit) dropper =
        some [(0, "minecraft:stick", 1), (1, "minecraft:stone_shovel", 1)] ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [state_run_4, state_run_28, state_run_52, state_run_76, state_run_11, state_run_35,
    state_run_59, state_run_83, state_run]
  circuit_decide

assert_standard_axioms picks

/-- **What the output shows.** The comparator's output and the lamp after each of the 96 game
ticks: signal 1 and the lamp dark in the first two pulses (the stick), signal 3 and the lamp
lit in the last two (the shovel). -/
theorem output_trace :
    after observe schedule circuit (List.range' 1 96) =
      trace 1 ++ trace 1 ++ trace 3 ++ trace 3 := by
  rw [show List.range' 1 96 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
    42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87,
    88, 89, 90, 91, 92, 93, 94, 95, 96] from by decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 96
  circuit_decide

assert_standard_axioms output_trace

end Redstone.Theorems.Dropper.Randomizer
