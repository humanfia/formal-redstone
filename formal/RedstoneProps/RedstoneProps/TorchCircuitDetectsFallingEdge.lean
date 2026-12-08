import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# A falling-edge detector made of torches only

A pulse on the output when the input goes *off*, and none when it goes on, with no repeater,
comparator, observer or piston: four redstone torches, four stone blocks, five pieces of dust
and the lever (and a stone under each piece of dust).

The output torch stands on a block that has two inputs: the lever's signal as it is now, and
the lever's signal inverted three times, which is the inverse of the signal as it was six game
ticks ago. The torch is lit while neither is on:

  `out = ¬(in ∨ ¬in₋₆) = ¬in ∧ in₋₆`

so it is lit exactly while the input is off and was on six game ticks ago: for six game ticks
after a falling edge.

```
y = 1, seen from above, x to the right          y = 2
z = -1:  L  .  .  .                             .
z =  0:  A  t1 d1 B                             .
z =  1:  i1 .  .  t2                            .
z =  2:  i2 .  .  d2                            .
z =  3:  D  d3 t3 C                             o
     x = 0  1  2  3                             x = 0

L: the lever, on the north side of the block A      A, B, C, D: stone
t1, t2, t3: torches on the sides of A, B and C      d1, d2, d3: dust between a torch and the
i1, i2: dust from A to D (the input as it is now)       next block
o: the output torch, on top of D
```

The three inverters go round three sides of a square, so that the block `D` at the end of the
chain is two cells from the block `A` at its start, and two pieces of dust carry the input
across. Each piece of dust `d` lies between a torch and a block: it is joined to the torch and
therefore points at the block.

The layout is this file's own. The game tick in which the lever is used counts as the first
(`Pulse/Trace.lean` has the clock).

What is proved, about the real rules of the model:

* `circuit_quiescent`: the level as built, with the lever off, is at rest; the output torch is
  out.
* `rising_edge_no_pulse`: the lever is switched on before game tick 1. The output torch is out
  after each of the game ticks 1 to 8; the level is at rest after game tick 8, so the output
  stays out for ever while the lever is on (`on_for_ever`).
* `falling_edge_pulse`: the lever is switched off before game tick 9. The output torch is out
  after game tick 9, lit after the game ticks 10 to 15, and out again from game tick 16: one
  pulse of six game ticks, which begins in the second game tick of the falling edge.
* `back_to_start`: after game tick 18 the blocks are those the circuit was built with and the
  level is at rest: the output stays out for ever.

Not proved: an input that goes off again before the chain of torches has followed (less than
six game ticks after it went on); the pulse is then shorter.
-/

set_option Elab.async false

namespace Redstone.Theorems.Pulse.TorchFallingEdge

/-- The lever: the input. -/
def lever : Pos := ⟨0, 1, -1⟩

/-- The output torch, on top of the block `D`. -/
def out : Pos := ⟨0, 2, 3⟩

/-- The detector with the lever off: the first and the third torch of the chain are lit, the
second and the output torch are out. -/
def circuit : Level :=
  .ofCells [
    (⟨2, 0, 0⟩, .plain .stone),
    (⟨0, 0, 1⟩, .plain .stone),
    (⟨0, 0, 2⟩, .plain .stone),
    (⟨3, 0, 2⟩, .plain .stone),
    (⟨1, 0, 3⟩, .plain .stone),
    (lever, blk% "minecraft:lever[face=wall,facing=north,powered=false]"),
    (⟨0, 1, 0⟩, .plain .stone),
    (⟨1, 1, 0⟩, blk% "minecraft:redstone_wall_torch[facing=east,lit=true]"),
    (⟨2, 1, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=15,south=none,west=side]"),
    (⟨3, 1, 0⟩, .plain .stone),
    (⟨0, 1, 1⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=side,west=none]"),
    (⟨3, 1, 1⟩, blk% "minecraft:redstone_wall_torch[facing=south,lit=false]"),
    (⟨0, 1, 2⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=side,west=none]"),
    (⟨3, 1, 2⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=side,west=none]"),
    (⟨0, 1, 3⟩, .plain .stone),
    (⟨1, 1, 3⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=15,south=none,west=side]"),
    (⟨2, 1, 3⟩, blk% "minecraft:redstone_wall_torch[facing=west,lit=true]"),
    (⟨3, 1, 3⟩, .plain .stone),
    (out, blk% "minecraft:redstone_torch[lit=false]")]

/-- The lever is switched on before game tick 1 and off before game tick 9; 18 game ticks. -/
def schedule : Schedule := .first [.use lever .up] 8 ++ Schedule.first [.use lever .up] 10

checkpoints state := schedule from circuit

/-- Is the output torch lit? -/
def lit (l : Level) : Option Bool := torchLit l out

/-- The circuit as built is at rest, with the output torch out. -/
theorem circuit_quiescent : circuit.Quiescent ∧ lit circuit = some false := by circuit_decide

assert_standard_axioms circuit_quiescent

/-- **No pulse on the rising edge.** The lever is switched on before game tick 1; the output
torch is out after each of the game ticks 1 to 8, and after game tick 8 the level is at rest
with the lever on. -/
theorem rising_edge_no_pulse :
    after lit schedule circuit [1, 2, 3, 4, 5, 6, 7, 8] = List.replicate 8 (some false) ∧
      leverOn (rules.runSchedule (schedule.take 8) circuit) lever = some true ∧
      (rules.runSchedule (schedule.take 8) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 8) circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 8
  circuit_decide

assert_standard_axioms rising_edge_no_pulse

/-- **While the lever stays on the output stays out**, for ever. The output torch stays in its
place, out. -/
theorem on_for_ever (n : ℕ) :
    lit (rules.steps n (rules.runSchedule (schedule.take 8) circuit)) = some false ∧
      (rules.steps n (rules.runSchedule (schedule.take 8) circuit)).blocksAt [out] =
        [blk% "minecraft:redstone_torch[lit=false]"] ∧
      (rules.steps n (rules.runSchedule (schedule.take 8) circuit)).overflow = false := by
  rw [state_run_8, rules.steps_of_quiescent (by circuit_decide)]
  simp only [lit, torchLit, Level.blockAt_advance, Level.blocksAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms on_for_ever

/-- **One pulse of six game ticks on the falling edge.** The lever is switched off before game
tick 9. The output torch is out after game tick 9, lit after the game ticks 10 to 15, and out
after the game ticks 16, 17 and 18. -/
theorem falling_edge_pulse :
    after lit schedule circuit [9, 10, 11, 12, 13, 14, 15, 16, 17, 18] =
        [some false] ++ List.replicate 6 (some true) ++ List.replicate 3 (some false) ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 9 18
  rw [state_run]
  circuit_decide

assert_standard_axioms falling_edge_pulse

/-- **Back to the start.** After game tick 18 the blocks are those the circuit was built with
and the level is at rest. -/
theorem back_to_start :
    (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [state_run]
  circuit_decide

assert_standard_axioms back_to_start

end Redstone.Theorems.Pulse.TorchFallingEdge
