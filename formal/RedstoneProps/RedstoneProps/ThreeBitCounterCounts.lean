import RedstoneProps.RepeaterLatchFollowsAndHolds.Observe
import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# A three-bit ripple counter from three copper-bulb T flip-flops

The counter of `formal/RedstoneProps/RedstoneProps/RippleCounterCounts.lean` with a third stage.
Three copper bulbs in a row; the first is toggled by a stone button. Behind each of the first two
bulbs a comparator reads the bulb into a stone block, and a redstone torch on that block feeds the
next bulb: the torch is lit while the bulb before it is unlit, so the next bulb sees a signal
appear exactly when the bulb before it goes out. That is the carry.

```
z = 0:  b  C0  >  B  T  C1  >  B  T  C2     b: stone button, C0, C1, C2: the bulbs of the bits
                                             1, 2 and 4, >: comparator pointing east, B: stone,
                                             T: torch on the east side of B
                                             y = 1, seen from above, x = 0 … 9, on a stone floor
```

The count is `4 * C2 + 2 * C1 + C0`, each bulb counting 1 when it is lit. What is proved:

* **Counting** (`counts`): starting from 0, the count after each of eight presses of the button
  is 1, 2, 3, 4, 5, 6, 7 and 0 again, read 22 game ticks after each press, when the level is at
  rest again (the button stays pressed for 20 game ticks).
* **The carry ripples** (`carry_into_four`, `carry_out`): the three bits after every game tick
  of the fourth press (3 to 4) and of the eighth (7 to 0). The low bulb toggles in the game
  tick of the press, the middle one three game ticks later, the high one four game ticks after
  that, so the counter shows 2 and then 0 before it shows 4, and 6 and 4 before it shows 0.
* **A count holds for ever** while the button is not pressed (`holds_five`, for the count 5; the
  levels of all eight counts are at rest by `counts`, and a level at rest stays as it is by
  `Rules.steps_of_quiescent`).
* **Eight presses return to the start** (`back_to_start`): the blocks and block entities are
  those the counter started with.

The level is loaded raw, in the state with count 0: all bulbs unlit, the second and the third
powered by their torches. The counter itself is in that state after every eighth press.

Not proved: a press while the carry of the press before is still on its way.
-/

set_option Elab.async false

namespace Redstone.Theorems.Memory.Counter3

open Redstone.Theorems.Pulse

/-- The stone button: the pulses to count. -/
def button : Pos := ⟨0, 1, 0⟩

/-- The bulb of the bit worth 1. -/
def low : Pos := ⟨1, 1, 0⟩

/-- The bulb of the bit worth 2. -/
def mid : Pos := ⟨5, 1, 0⟩

/-- The bulb of the bit worth 4. -/
def high : Pos := ⟨9, 1, 0⟩

/-- The counter at 0. -/
def circuit : Level :=
  .ofCells [
    (⟨0, 0, 0⟩, .plain .stone),
    (⟨1, 0, 0⟩, .plain .stone),
    (⟨2, 0, 0⟩, .plain .stone),
    (⟨3, 0, 0⟩, .plain .stone),
    (⟨4, 0, 0⟩, .plain .stone),
    (⟨5, 0, 0⟩, .plain .stone),
    (⟨6, 0, 0⟩, .plain .stone),
    (⟨7, 0, 0⟩, .plain .stone),
    (⟨8, 0, 0⟩, .plain .stone),
    (⟨9, 0, 0⟩, .plain .stone),
    (⟨0, 1, 0⟩, blk% "minecraft:stone_button[face=floor,facing=north,powered=false]"),
    (⟨1, 1, 0⟩, blk% "minecraft:waxed_copper_bulb[lit=false,powered=false]"),
    (⟨2, 1, 0⟩, blk% "minecraft:comparator[facing=west,mode=compare,powered=false]"),
    (⟨3, 1, 0⟩, .plain .stone),
    (⟨4, 1, 0⟩, blk% "minecraft:redstone_wall_torch[facing=east,lit=true]"),
    (⟨5, 1, 0⟩, blk% "minecraft:waxed_copper_bulb[lit=false,powered=true]"),
    (⟨6, 1, 0⟩, blk% "minecraft:comparator[facing=west,mode=compare,powered=false]"),
    (⟨7, 1, 0⟩, .plain .stone),
    (⟨8, 1, 0⟩, blk% "minecraft:redstone_wall_torch[facing=east,lit=true]"),
    (⟨9, 1, 0⟩, blk% "minecraft:waxed_copper_bulb[lit=false,powered=true]")]

/-- 1 if the copper bulb at `p` is lit, 0 if it is not; `none` if there is no copper bulb at
`p`, so that a bit 0 is never read off a missing bulb. -/
def bit (l : Level) (p : Pos) : Option ℕ :=
  match bulbAt? l p with
  | some (true, _) => some 1
  | some (false, _) => some 0
  | none => none

/-- The three bits: worth 4, 2 and 1. -/
def bits (l : Level) : Option (ℕ × ℕ × ℕ) := do return (← bit l high, ← bit l mid, ← bit l low)

/-- The count. -/
def count (l : Level) : Option ℕ := do
  return 4 * (← bit l high) + 2 * (← bit l mid) + (← bit l low)

/-- Is the level at rest? -/
def atRest (l : Level) : Bool := decide l.Quiescent

/-- One press of the button and 22 game ticks. -/
def press : Schedule := .first [.use button .up] 22

/-- Eight presses, 22 game ticks apart; 176 game ticks. -/
def schedule : Schedule := press ++ press ++ press ++ press ++ press ++ press ++ press ++ press

checkpoints state := schedule from circuit

/-- The circuit as built is at rest, at count 0. -/
theorem circuit_quiescent : circuit.Quiescent ∧ count circuit = some 0 := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **Counting.** The count 22 game ticks after each of the eight presses is 1, 2, 3, 4, 5, 6, 7
and 0, and the level is at rest each time. -/
theorem counts :
    after count schedule circuit [22, 44, 66, 88, 110, 132, 154, 176] =
        [some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 0] ∧
      after atRest schedule circuit [22, 44, 66, 88, 110, 132, 154, 176] = List.replicate 8 true ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw [state_run_22, state_run_44, state_run_66, state_run_88, state_run_110, state_run_132,
    state_run_154, state_run_176, state_run]
  circuit_decide

assert_standard_axioms counts

/-- **The fourth press: from 3 to 4.** The bits worth 4, 2 and 1 after each of the game ticks
67 to 88; the button is pressed before game tick 67. -/
theorem carry_into_four :
    after bits schedule circuit [67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82,
      83, 84, 85, 86, 87, 88] =
        List.replicate 3 (some (0, 1, 0)) ++ List.replicate 4 (some (0, 0, 0)) ++
          List.replicate 15 (some (1, 0, 0)) := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 67 88
  circuit_decide

assert_standard_axioms carry_into_four

/-- **The eighth press: from 7 to 0.** The bits worth 4, 2 and 1 after each of the game ticks
155 to 176; the button is pressed before game tick 155. -/
theorem carry_out :
    after bits schedule circuit [155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167,
      168, 169, 170, 171, 172, 173, 174, 175, 176] =
        List.replicate 3 (some (1, 1, 0)) ++ List.replicate 4 (some (1, 0, 0)) ++
          List.replicate 15 (some (0, 0, 0)) := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 155 176
  circuit_decide

assert_standard_axioms carry_out

/-- **The count 5 holds for ever** while the button is not pressed. -/
theorem holds_five (n : ℕ) :
    count (rules.steps n (rules.runSchedule (schedule.take 110) circuit)) = some 5 ∧
      (rules.steps n (rules.runSchedule (schedule.take 110) circuit)).overflow = false := by
  rw [state_run_110, rules.steps_of_quiescent (by circuit_decide)]
  simp only [count, bit, bulbAt?, Level.blockAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms holds_five

/-- **Eight presses return to the start**: the blocks and the block entities are those the
counter started with, and the level is at rest. -/
theorem back_to_start :
    (rules.runSchedule schedule circuit).SameBlocks circuit ∧
      (rules.runSchedule schedule circuit).Quiescent := by
  rw [state_run]
  circuit_decide

assert_standard_axioms back_to_start

end Redstone.Theorems.Memory.Counter3
