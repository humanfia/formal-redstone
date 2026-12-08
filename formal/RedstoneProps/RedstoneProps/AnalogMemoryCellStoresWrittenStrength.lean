import RedstoneProps.AnalogMemoryCellHoldsForever
import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# Writing a strength into the analog memory cell through an input line

The comparator loop of `formal/RedstoneProps/RedstoneProps/AnalogMemoryCellHoldsForever.lean` (two
comparators, two blocks and two pieces of dust, with a reset line at the side of the first
comparator; the loop is explained there), with a gated input line in the place of the write lever.
That file reaches only the strength 15 from the empty cell; here the cell is written with the
strengths 14 and 8 that the input line carries, and a signal of 6 is offered to the cell that holds
8.

```
z = -2:  .  .  .  R  .        K: a cake, the source of the strength to store
z = -1:  .  .  .  r  .        G: comparator in subtraction mode that reads the cake and points
z =  0:  K  G  a  A  #           east into the dust `a` at the rear of the first comparator
z =  1:  .  ^  #  B  b        ^: repeater pointing north into the side of `G`
z =  2:  .  t  .  .  .        t: torch on the north side of the block below it in the drawing
z =  3:  .  W  .  .  .        W: stone, with the write lever on top
     x = -3 -2 -1  0  1       R, r, a, A, B, b, #: the cell, as in `AnalogMemory.lean`
                              y = 1, seen from above, on a stone floor
```

While the write lever is off the torch is lit, the repeater gives 15 into the side of `G`, and
`G`, which subtracts, gives nothing: the line is closed. With the write lever on, the torch
goes out, the repeater goes off, and `G` passes the strength of the cake into the loop. A
comparator reads `14 - 2 * bites` from a cake, so eating the cake sets the strength that the
next write stores. The gate is this file's own; the cell is that of `AnalogMemory.lean`.

What is observed is `AnalogMemory.loop`: the power of the two pieces of dust and the outputs of
the two comparators of the loop; `AnalogMemory.full s` is the loop that holds `s` everywhere.
A *write* is the write lever on for twelve game ticks and off for ten; a *reset* is the reset
lever on for six game ticks and off for six. The run:

| step | game ticks | the loop holds, at the end |
|---|---|---|
| write, the cake whole (14) | 1 to 22 | 14 |
| reset | 23 to 34 | 0 |
| three bites of the cake (8) | 35 to 46 | 0 |
| write | 47 to 68 | 8 |
| one more bite (6) | 69 to 72 | 8 |
| write | 73 to 94 | 8: a weaker signal does not overwrite |

What is proved, about the real rules of the model:

* `circuit_quiescent`: the level as built is at rest, with the loop empty.
* `table`: the last column of the table above, and that the level is at rest at the end of
  each step. With the write lever off again the strength stays in the loop: the line is closed
  and the cell holds it alone.
* `write_trace`: the loop after every game tick of the write that stores 8. The gate opens in
  the sixth game tick after the lever (torch, repeater, comparator); the strength is in both
  pieces of dust and both comparators four game ticks later.
* `holds_eight`: the stored 8 stays for ever while no lever is used.

So the cells `AnalogMemory.cell s` for `s` = 14 and 8 hold strengths that the game reaches
through an input. Not proved: the other strengths (the source is a cake, which gives the even
strengths up to 14; the same run after more bites would store them), and a write while the loop
is still filling.

The level is loaded raw with both levers off and the cake whole.
-/

set_option Elab.async false

namespace Redstone.Theorems.Memory.AnalogMemoryWrite

open Redstone.Theorems.Pulse
open AnalogMemory (loop full resetLever)

/-- The write lever, on top of the block of the torch. -/
def writeLever : Pos := ⟨-2, 2, 3⟩

/-- The cake: the source of the strength. -/
def cake : Pos := ⟨-3, 1, 0⟩

/-- The comparator of the input line: the gate. -/
def gate : Pos := ⟨-2, 1, 0⟩

/-- The empty cell with its input line closed. -/
def circuit : Level :=
  .ofCells [
    (⟨-3, 0, -2⟩, .plain .stone),
    (⟨-2, 0, -2⟩, .plain .stone),
    (⟨-1, 0, -2⟩, .plain .stone),
    (⟨0, 0, -2⟩, .plain .stone),
    (⟨1, 0, -2⟩, .plain .stone),
    (⟨2, 0, -2⟩, .plain .stone),
    (⟨-3, 0, -1⟩, .plain .stone),
    (⟨-2, 0, -1⟩, .plain .stone),
    (⟨-1, 0, -1⟩, .plain .stone),
    (⟨0, 0, -1⟩, .plain .stone),
    (⟨1, 0, -1⟩, .plain .stone),
    (⟨2, 0, -1⟩, .plain .stone),
    (⟨-3, 0, 0⟩, .plain .stone),
    (⟨-2, 0, 0⟩, .plain .stone),
    (⟨-1, 0, 0⟩, .plain .stone),
    (⟨0, 0, 0⟩, .plain .stone),
    (⟨1, 0, 0⟩, .plain .stone),
    (⟨2, 0, 0⟩, .plain .stone),
    (⟨-3, 0, 1⟩, .plain .stone),
    (⟨-2, 0, 1⟩, .plain .stone),
    (⟨-1, 0, 1⟩, .plain .stone),
    (⟨0, 0, 1⟩, .plain .stone),
    (⟨1, 0, 1⟩, .plain .stone),
    (⟨2, 0, 1⟩, .plain .stone),
    (⟨-2, 0, 2⟩, .plain .stone),
    (⟨0, 1, -2⟩, blk% "minecraft:lever[face=floor,facing=north,powered=false]"),
    (⟨0, 1, -1⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=side,west=none]"),
    (⟨-3, 1, 0⟩, blk% "minecraft:cake[bites=0]"),
    (⟨-2, 1, 0⟩, blk% "minecraft:comparator[facing=west,mode=subtract,powered=false]"),
    (⟨-1, 1, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
    (⟨0, 1, 0⟩, blk% "minecraft:comparator[facing=west,mode=subtract,powered=false]"),
    (⟨1, 1, 0⟩, .plain .stone),
    (⟨-2, 1, 1⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
    (⟨-1, 1, 1⟩, .plain .stone),
    (⟨0, 1, 1⟩, blk% "minecraft:comparator[facing=east,mode=compare,powered=false]"),
    (⟨1, 1, 1⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
    (⟨-2, 1, 2⟩, blk% "minecraft:redstone_wall_torch[facing=north,lit=true]"),
    (⟨-2, 1, 3⟩, .plain .stone),
    (⟨-2, 2, 3⟩, blk% "minecraft:lever[face=floor,facing=north,powered=false]")]

/-- Is the level at rest? -/
def atRest (l : Level) : Bool := decide l.Quiescent

/-- The write lever on for twelve game ticks, and ten game ticks after it. -/
def writePulse : Schedule :=
  .first [.use writeLever .up] 12 ++ Schedule.first [.use writeLever .up] 10

/-- The reset lever on for six game ticks, and six game ticks after it. -/
def resetPulse : Schedule :=
  .first [.use resetLever .up] 6 ++ Schedule.first [.use resetLever .up] 6

/-- One bite of the cake and four game ticks. -/
def bite : Schedule := .first [.use cake .up] 4

/-- Write, reset, three bites, write, one bite, write; 94 game ticks. -/
def schedule : Schedule :=
  writePulse ++ resetPulse ++ bite ++ bite ++ bite ++ writePulse ++ bite ++ writePulse

checkpoints state := schedule from circuit

/-- The level as built is at rest, with the loop empty. -/
theorem circuit_quiescent : circuit.Quiescent ∧ loop circuit = full 0 := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **What the loop holds at the end of each step**: 14 after the first write, nothing after
the reset and after the bites, 8 after the second write, still 8 after the bite and after the
third write (whose signal is 6). The level is at rest each time. -/
theorem table :
    after loop schedule circuit [22, 34, 46, 68, 72, 94] =
        [full 14, full 0, full 0, full 8, full 8, full 8] ∧
      after atRest schedule circuit [22, 34, 46, 68, 72, 94] = List.replicate 6 true ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw [state_run_22, state_run_34, state_run_46, state_run_68, state_run_72, state_run_94, state_run]
  circuit_decide

assert_standard_axioms table

/-- **The write that stores 8, game tick by game tick**: the loop after each of the game ticks
47 to 68. The write lever is switched on before game tick 47 and off before game tick 59. -/
theorem write_trace :
    after loop schedule circuit [47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62,
      63, 64, 65, 66, 67, 68] =
        List.replicate 5 (some 0, some (0, false), some 0, some (0, false)) ++
          [(some 8, some (0, false), some 0, some (0, false)),
            (some 8, some (0, false), some 0, some (0, false)),
            (some 8, some (8, true), some 8, some (0, false)),
            (some 8, some (8, true), some 8, some (0, false))] ++
          List.replicate 13 (some 8, some (8, true), some 8, some (8, true)) := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 47 68
  circuit_decide

assert_standard_axioms write_trace

/-- **The stored 8 stays for ever** while no lever is used. -/
theorem holds_eight (n : ℕ) :
    loop (rules.steps n (rules.runSchedule (schedule.take 68) circuit)) = full 8 ∧
      (rules.steps n (rules.runSchedule (schedule.take 68) circuit)).overflow = false := by
  rw [state_run_68, rules.steps_of_quiescent (by circuit_decide), AnalogMemory.loop_advance,
    Level.overflow_advance]
  circuit_decide

assert_standard_axioms holds_eight

end Redstone.Theorems.Memory.AnalogMemoryWrite
