import RedstoneProps.RestingHoppersStayForever
import RedstoneProps.HopperChainTakesSevenTicksPerHop.Common
import RedstoneProps.ButtonGivesFixedLengthPulse.TraceTicks

/-!
# Locking a hopper with redstone dust: the line has to point at it

`Locking.lean` locks a hopper with a lever on the block beside it. Here the signal comes along
a line of redstone dust, as in an item sorter or a hopper line that is switched off from a
distance, and two hopper pipes stand at the line: one at its end, one beside it.

Top view of the layer `y = 2` (x to the right, z down):

```
z = 0:   A  d  d  d  L      A hopper at the end of the line; d dust; L lever
z = 1:         B            B hopper beside the middle piece of dust
x =      0  1  2  3  4
```

Each hopper faces down, with a chest above it that holds four pieces of redstone and a chest
below it; the dust and the lever lie on stone blocks.

Dust gives its signal to the block it lies on and to the blocks it *points at*. The line runs
from east to west, so its last piece points at hopper `A`; no piece points south, and hopper
`B`, although it touches a piece of dust at power 14, receives nothing.

The run: the pipes run for two game ticks (each hopper pulls its first item). The lever is
switched on before game tick 3 and off again before game tick 43; then 30 more game ticks.

* `locks_at_once`: after game tick 3 the dust has the powers 15, 14, 13 from the lever, hopper
  `A` has `enabled = false` and hopper `B` is still enabled.
* `a_waits_b_runs`: the items in the three containers of each pipe after each of the 72 game
  ticks. Pipe `A` stands still from game tick 3 to game tick 42, resumes in game tick 43 (the
  game tick in which the lever is switched off: its cooldown ran out long ago) and delivers its
  four items 8 game ticks apart; its last item arrives in game tick 67. Pipe `B` is never
  disturbed: an item arrives in each of the game ticks 9, 17, 25 and 33.
* `locked_for_ever`: the level after game tick 40, with the lever on and pipe `B` empty, is at
  rest in the sense of `Level.QuiescentBE`: hopper `A` keeps its item for ever, the three items
  above it stay where they are, and the model reaches no bound.

The level is loaded raw with the hoppers off cooldown; it is never quiescent in the sense of
`Level.Quiescent`. The arrangement is this file's; that dust has to point at a hopper to lock
it is the rule every hopper line is built by.

Checked against the server: the level is also a recorded scenario,
`conformance/data/scenarios/hopper/dust- lock.json`, with the inputs of this file (some of them
repeated), so the conformance driver compares the model with the real server on it, game tick by
game tick. That tests the model; it is not part of the proof.
-/

set_option Elab.async false

namespace Redstone.Theorems.Hopper.DustLock

open Redstone.Theorems.Pulse

/-- The position of the lever. -/
def lever : Pos := ⟨4, 2, 0⟩

/-- The hopper at the end of the line. -/
def hopperA : Pos := ⟨0, 2, 0⟩

/-- The hopper beside the line. -/
def hopperB : Pos := ⟨2, 2, 1⟩

/-- The three pieces of dust, from the lever to hopper `A`. -/
def dust : List Pos := [⟨3, 2, 0⟩, ⟨2, 2, 0⟩, ⟨1, 2, 0⟩]

/-- A chest. -/
def chest : Block := .chest ⟨.north, .single, false⟩

/-- A piece of dust of the line, without power. -/
def wire : Block :=
  blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"

/-- Four pieces of redstone in the first slot of a chest. -/
def cargo : Inventory := (Inventory.empty 27).setItem 0 (.of redstone 4)

/-- The two pipes and the line of dust, with the lever off. -/
def circuit : Level :=
  .ofCells [(⟨0, 3, 0⟩, chest), (hopperA, .hopper ⟨true, .down⟩), (⟨0, 1, 0⟩, chest),
      (⟨2, 3, 1⟩, chest), (hopperB, .hopper ⟨true, .down⟩), (⟨2, 1, 1⟩, chest),
      (⟨1, 1, 0⟩, .plain .stone), (⟨2, 1, 0⟩, .plain .stone), (⟨3, 1, 0⟩, .plain .stone),
      (⟨4, 1, 0⟩, .plain .stone),
      (⟨1, 2, 0⟩, wire), (⟨2, 2, 0⟩, wire), (⟨3, 2, 0⟩, wire),
      (lever, .lever ⟨.floor, .north, false⟩)]
    [(⟨0, 3, 0⟩, .chest { items := cargo }), (⟨2, 3, 1⟩, .chest { items := cargo })]

/-- Two game ticks; the lever is switched on before game tick 3 and off before game tick 43;
72 game ticks in all. -/
def schedule : Schedule :=
  .idle 2 ++ .first [.use lever .up] 40 ++ .first [.use lever .up] 30

checkpoints state := schedule from circuit

/-- The items in the upper chest, the hopper and the lower chest of pipe `A`. -/
def countsA (l : Level) : Option (ℕ × ℕ × ℕ) := do
  return (← count l ⟨0, 3, 0⟩, ← count l hopperA, ← count l ⟨0, 1, 0⟩)

/-- The items in the upper chest, the hopper and the lower chest of pipe `B`. -/
def countsB (l : Level) : Option (ℕ × ℕ × ℕ) := do
  return (← count l ⟨2, 3, 1⟩, ← count l hopperB, ← count l ⟨2, 1, 1⟩)

/-- **Only the hopper the line points at is locked**, and at once: after the game tick in which
the lever is switched on the dust is at 15, 14 and 13, hopper `A` is disabled and hopper `B`
is not. After the game tick in which the lever is switched off both are enabled. -/
theorem locks_at_once :
    dust.map (rules.runSchedule (schedule.take 3) circuit).dustPower =
        [some 15, some 14, some 13] ∧
      enabled (rules.runSchedule (schedule.take 3) circuit) hopperA = some false ∧
      enabled (rules.runSchedule (schedule.take 3) circuit) hopperB = some true ∧
      dust.map (rules.runSchedule (schedule.take 43) circuit).dustPower =
        [some 0, some 0, some 0] ∧
      enabled (rules.runSchedule (schedule.take 43) circuit) hopperA = some true ∧
      enabled (rules.runSchedule (schedule.take 43) circuit) hopperB = some true := by
  simp only [dust, List.map_cons, List.map_nil]
  rw [state_run_3, state_run_43]
  circuit_decide

assert_standard_axioms locks_at_once

/-- **Pipe `A` waits while the lever is on; pipe `B` runs on.** The items in (upper chest,
hopper, lower chest) of each pipe after each of the 72 game ticks. -/
theorem a_waits_b_runs :
    after countsA schedule circuit (List.range' 1 72) =
        List.replicate 42 (some (3, 1, 0)) ++ List.replicate 8 (some (2, 1, 1)) ++
          List.replicate 8 (some (1, 1, 2)) ++ List.replicate 8 (some (0, 1, 3)) ++
          List.replicate 6 (some (0, 0, 4)) ∧
      after countsB schedule circuit (List.range' 1 72) =
        List.replicate 8 (some (3, 1, 0)) ++ List.replicate 8 (some (2, 1, 1)) ++
          List.replicate 8 (some (1, 1, 2)) ++ List.replicate 8 (some (0, 1, 3)) ++
          List.replicate 40 (some (0, 0, 4)) ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  unfold_ticks 1 72
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 72
  rw [state_run]
  circuit_decide

assert_standard_axioms a_waits_b_runs

/-- **Locked for ever.** If the lever is left on, hopper `A` stays disabled and keeps its item,
and the chest above it its three, whatever the number of game ticks; pipe `B` has run empty
before. -/
theorem locked_for_ever (n : ℕ) :
    countsA (rules.steps n (rules.runSchedule (schedule.take 40) circuit)) = some (3, 1, 0) ∧
      countsB (rules.steps n (rules.runSchedule (schedule.take 40) circuit)) = some (0, 0, 4) ∧
      enabled (rules.steps n (rules.runSchedule (schedule.take 40) circuit)) hopperA = some false ∧
      (rules.steps n (rules.runSchedule (schedule.take 40) circuit)).overflow = false := by
  have h : state_40.QuiescentBE := by circuit_decide
  rw [state_run_40]
  simp only [countsA, countsB, count, enabled, Rules.containerItems_steps_of_quiescentBE h,
    Rules.blockAt_steps_of_quiescentBE h, Rules.overflow_steps_of_quiescentBE h]
  circuit_decide

assert_standard_axioms locked_for_ever

end Redstone.Theorems.Hopper.DustLock
