import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# The piston pulse limiter: the line is cut by taking a block out of it

The input goes two ways. One way it passes a repeater, a stone block and a second repeater, the
output. The other way it passes two repeaters and reaches a sticky piston, which holds that
stone block on its face and pushes it out of the line. So the output sees the input for as long
as the piston is later than the line: one redstone tick. When the input goes off the piston
pulls the block back, and by then the line is off.

```
y = 1, seen from above, x to the right
z = -2:  #  >  #  .         #: stone   L: the stone block with the lever (the input) on top
z = -1:  ^  .  v  .         >: repeater, delay 1, pointing east   ^: repeater pointing north
z =  0:  L  >  S  O         v: sticky piston facing south   S: the stone block it moves
z =  1:  .  .  f  .         O: repeater, delay 1, pointing east (the output)
     x = 0 … 3              f: the cell the block is pushed to
The repeaters stand on stone.
```

Cutting a line with a piston is a standard way to limit a pulse; this layout, with repeaters in
place of dust, is this file's own.

The clock is explained in
`formal/RedstoneProps/RedstoneProps/ButtonGivesFixedLengthPulse/Trace.lean`. What is proved:

* **at rest** (`circuit_quiescent`).
* **one pulse of two game ticks on the rising edge** (`rising`): the lever is switched on at
  time 0; the output repeater is on from time 4 to time 6; the block starts to move in game
  tick 4 and is in the far cell from game tick 6 on; the level is then at rest, and the output
  stays off for as long as the lever stays on (`spent_for_ever`).
* **nothing on the falling edge** (`falling`): the lever is switched off at time 14; the block
  is back in the line after game tick 20 and the output repeater never switches on; the level
  is at rest with the blocks it started with.
* **an input of four game ticks** (`four`) gives the same pulse, and the level comes back to the
  blocks it started with.
* **an input of two game ticks breaks the limiter** (`two_breaks`, `broken_for_ever`): the
  output pulse is there, but the piston gets a signal of two game ticks, starts to retract
  while its head is still on its way out, and leaves the block behind in the far cell, as a
  sticky piston does with a short pulse. The line stays cut, with the lever off: no later input
  reaches the output.

The level is loaded raw and is at rest; the runs of `falling` and `four` end in exactly its
blocks.
-/

set_option Elab.async false

namespace Redstone.Theorems.Pulse.PistonLimiter

/-- The position of the lever: the input. -/
def lever : Pos := ⟨0, 2, 0⟩

/-- The cell of the line that holds the stone block while the piston is retracted. -/
def gap : Pos := ⟨2, 1, 0⟩

/-- The cell the stone block is pushed to. -/
def far : Pos := ⟨2, 1, 1⟩

/-- The position of the sticky piston. -/
def piston : Pos := ⟨2, 1, -1⟩

/-- The position of the output repeater. -/
def out : Pos := ⟨3, 1, 0⟩

/-- The limiter at rest with the lever off: the block is in the line. -/
def circuit : Level :=
  .ofCells [
    (⟨1, 0, -2⟩, .plain .stone),
    (⟨0, 0, -1⟩, .plain .stone),
    (⟨1, 0, 0⟩, .plain .stone),
    (⟨3, 0, 0⟩, .plain .stone),
    (⟨0, 1, -2⟩, .plain .stone),
    (⟨1, 1, -2⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
    (⟨2, 1, -2⟩, .plain .stone),
    (⟨0, 1, -1⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
    (⟨2, 1, -1⟩, blk% "minecraft:sticky_piston[extended=false,facing=south]"),
    (⟨0, 1, 0⟩, .plain .stone),
    (⟨1, 1, 0⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
    (⟨2, 1, 0⟩, .plain .stone),
    (⟨3, 1, 0⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
    (⟨0, 2, 0⟩, blk% "minecraft:lever[face=floor,facing=north,powered=false]")]

/-- What is observed: is the lever on, is the output repeater on, is the stone block in the
line, is it in the far cell. -/
def observe (l : Level) : Option (Bool × Bool × Bool × Bool) := do
  return (← leverOn l lever, ← repeaterOn l out, l.blockAt gap == .plain .stone,
    l.blockAt far == .plain .stone)

/-- The lever is switched on before game tick 1 and off before game tick 15; 28 game ticks. -/
def schedule : Schedule := .first [.use lever .up] 14 ++ Schedule.first [.use lever .up] 14

/-- The lever is on for four game ticks; 18 game ticks. -/
def fourSchedule : Schedule := .first [.use lever .up] 4 ++ Schedule.first [.use lever .up] 14

/-- The lever is on for two game ticks; 16 game ticks. -/
def twoSchedule : Schedule := .first [.use lever .up] 2 ++ Schedule.first [.use lever .up] 14

checkpoints long := schedule from circuit
checkpoints four := fourSchedule from circuit
checkpoints two := twoSchedule from circuit

/-- Before the lever is used the limiter is at rest, with the block in the line. -/
theorem circuit_quiescent : circuit.Quiescent ∧ observe circuit = some (false, false, true, false) ∧
    circuit.overflow = false := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **The rising edge: one pulse of two game ticks.** The lever is switched on before game tick
1. What is observed after each of the game ticks 1 to 14; after game tick 14 the level is at
rest with the lever on and the block in the far cell. -/
theorem rising :
    after observe schedule circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] =
        List.replicate 3 (some (true, false, true, false)) ++
          [some (true, true, false, false), some (true, true, false, false)] ++
          List.replicate 9 (some (true, false, false, true)) ∧
      (rules.runSchedule (schedule.take 14) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 14) circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs long 1 14
  circuit_decide

assert_standard_axioms rising

/-- **The input may stay on for ever**: after its pulse the output repeater stays off for as long as
the lever is on. The output repeater stays in its place, off. -/
theorem spent_for_ever (n : ℕ) :
    observe (rules.steps n (rules.runSchedule (schedule.take 14) circuit)) =
        some (true, false, false, true) ∧
      (rules.steps n (rules.runSchedule (schedule.take 14) circuit)).blocksAt [out] =
        [blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"] ∧
      (rules.steps n (rules.runSchedule (schedule.take 14) circuit)).overflow = false := by
  rw [long_run_14, rules.steps_of_quiescent (by circuit_decide)]
  simp only [observe, leverOn, repeaterOn, Level.blockAt_advance,
    Level.blocksAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms spent_for_ever

/-- **The falling edge: no pulse.** The lever is switched off before game tick 15. What is
observed after each of the game ticks 15 to 28; in the end the level is at rest with the blocks
it started with. -/
theorem falling :
    after observe schedule circuit [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] =
        List.replicate 3 (some (false, false, false, true)) ++
          [some (false, false, false, false), some (false, false, false, false)] ++
          List.replicate 9 (some (false, false, true, false)) ∧
      (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs long 15 28
  rw [long_run]
  circuit_decide

assert_standard_axioms falling

/-- **An input of four game ticks: the same pulse.** The lever is on after the game ticks 1 to
4. What is observed after each of the 18 game ticks; in the end the level is at rest with the
blocks it started with. -/
theorem four :
    after observe fourSchedule circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
      18] =
        List.replicate 3 (some (true, false, true, false)) ++
          [some (true, true, false, false), some (false, true, false, false),
            some (false, false, false, true), some (false, false, false, true),
            some (false, false, false, false), some (false, false, false, false)] ++
          List.replicate 9 (some (false, false, true, false)) ∧
      (rules.runSchedule fourSchedule circuit).world = circuit.world ∧
      (rules.runSchedule fourSchedule circuit).Quiescent ∧
      (rules.runSchedule fourSchedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs four 1 18
  rw [four_run]
  circuit_decide

assert_standard_axioms four

/-- **An input of two game ticks breaks the limiter.** The lever is on after the game ticks 1
and 2. What is observed after each of the 16 game ticks: the output pulse is there, and the
block ends in the far cell with the piston retracted and the line empty, at rest. -/
theorem two_breaks :
    after observe twoSchedule circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] =
        [some (true, false, true, false), some (true, false, true, false),
          some (false, false, true, false), some (false, true, false, false),
          some (false, true, false, false)] ++
          List.replicate 11 (some (false, false, false, true)) ∧
      (rules.runSchedule twoSchedule circuit).blockAt gap = .AIR ∧
      (rules.runSchedule twoSchedule circuit).blockAt far = .plain .stone ∧
      (rules.runSchedule twoSchedule circuit).blockAt piston =
        .pistonBase .sticky_piston ⟨false, .south⟩ ∧
      (rules.runSchedule twoSchedule circuit).Quiescent ∧
      (rules.runSchedule twoSchedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs two 1 16
  rw [two_run]
  circuit_decide

assert_standard_axioms two_breaks

/-- **The broken limiter stays broken**: the line is empty for ever, with the lever off. The lever
and the output repeater stay in their places, off. -/
theorem broken_for_ever (n : ℕ) :
    observe (rules.steps n (rules.runSchedule twoSchedule circuit)) =
        some (false, false, false, true) ∧
      (rules.steps n (rules.runSchedule twoSchedule circuit)).blocksAt [lever, out] =
        [.lever ⟨.floor, .north, false⟩,
          blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"] ∧
      (rules.steps n (rules.runSchedule twoSchedule circuit)).overflow = false := by
  rw [two_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [observe, leverOn, repeaterOn, Level.blockAt_advance,
    Level.blocksAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms broken_for_ever

end Redstone.Theorems.Pulse.PistonLimiter
