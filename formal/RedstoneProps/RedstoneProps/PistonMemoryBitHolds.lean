import RedstoneProps.RepeaterLatchFollowsAndHolds.Observe

/-!
# The piston-block memory bit

Two pistons (not sticky) that face each other across two cells, with one stone block in one
of the cells. A pulse on a piston pushes the block into the other cell and the piston goes
back without it; the block stays where it was put. Where the block is, is the bit. This is
the cell of the piston tapes and of the block-position memories: nothing in it is powered
while it remembers.

```
z = 0:  S  >  #  .  <  R     S: lever (set), >: piston facing east, #: stone (the near cell),
                             .: the far cell, <: piston facing west, R: lever (reset)
   x = -1  0  1  2  3  4     y = 1, seen from above, on a stone floor
```

A pulse is a lever switched on and, four game ticks later, off again. The bit is 0 with the
block in the near cell (`x = 1`) and 1 with the block in the far cell (`x = 2`).

What is proved, as the state-transition table of the two states against the two pulses:

* **Set from 0** (`set_moves_block`): the lever is used before game tick `k`; the block is
  under way after game ticks `k` and `k + 1` and is in the far cell after game tick `k + 2`.
  The lever is switched off before game tick `k + 4`, the piston is back after `k + 6`, and
  the block has stayed in the far cell.
* **Set from 1** (`set_again_keeps`): the piston extends into the empty near cell and goes
  back; the block does not move.
* **Reset from 1** (`reset_moves_block`) and **reset from 0** (`reset_again_keeps`): the
  mirror images, with the other piston.
* **Each state holds for ever** (`one_for_ever`, `zero_for_ever`): after a pulse the level is
  at rest, so the block stays in its cell for any number of game ticks.
* After the four pulses the blocks are those the circuit started with (`back_to_start`).

Not stated: both levers at once. The pistons then compete for the block and the outcome
depends on the order of the two inputs within the game tick.

The level is loaded raw and is at rest (`circuit_quiescent`). The model was not changed for
this file.
-/

set_option Elab.async false

namespace Redstone.Theorems.Memory.PistonMemoryBit

/-- The lever at the piston that sets the bit. -/
def setLever : Pos := ⟨-1, 1, 0⟩

/-- The piston that pushes the block to the far cell. -/
def setPiston : Pos := ⟨0, 1, 0⟩

/-- The cell in front of the set piston: the block is here when the bit is 0. -/
def near : Pos := ⟨1, 1, 0⟩

/-- The cell in front of the reset piston: the block is here when the bit is 1. -/
def far : Pos := ⟨2, 1, 0⟩

/-- The piston that pushes the block back to the near cell. -/
def resetPiston : Pos := ⟨3, 1, 0⟩

/-- The lever at the reset piston. -/
def resetLever : Pos := ⟨4, 1, 0⟩

/-- The block that is moved. -/
def stone : Block := .plain .stone

/-- An empty cell. -/
def air : Block := .plain .air

/-- The set piston at rest. -/
def setIn : Block := .pistonBase .piston ⟨false, .east⟩

/-- The set piston extended. -/
def setOut : Block := .pistonBase .piston ⟨true, .east⟩

/-- The reset piston at rest. -/
def resetIn : Block := .pistonBase .piston ⟨false, .west⟩

/-- The reset piston extended. -/
def resetOut : Block := .pistonBase .piston ⟨true, .west⟩

/-- A block or a piston head on its way east. -/
def movingEast : Block := .movingPiston ⟨.east, .normal⟩

/-- A block or a piston head on its way west. -/
def movingWest : Block := .movingPiston ⟨.west, .normal⟩

/-- The head of the set piston. -/
def headEast : Block := .pistonHead ⟨.east, false, .normal⟩

/-- The head of the reset piston. -/
def headWest : Block := .pistonHead ⟨.west, false, .normal⟩

/-- The stone floor under the circuit. -/
def floor : List (Pos × Block) :=
  (List.range 6).map fun x => (⟨(x : ℤ) - 1, 0, 0⟩, Block.plain .stone)

/-- The memory bit with the block in the near cell: the bit is 0. -/
def circuit : Level :=
  .ofCells (floor ++ [
    (setLever, .lever ⟨.floor, .north, false⟩), (setPiston, setIn), (near, stone),
    (resetPiston, resetIn), (resetLever, .lever ⟨.floor, .north, false⟩)])

/-- A pulse on the lever at `p`: on, four game ticks, off, six game ticks. -/
def pulse (p : Pos) : Schedule := .first [.use p .up] 4 ++ .first [.use p .up] 6

/-- Set, set, reset, reset: the pulses begin before game ticks 1, 11, 21 and 31; 40 game
ticks. -/
def schedule : Schedule := pulse setLever ++ pulse setLever ++ pulse resetLever ++ pulse resetLever

checkpoints state := schedule from circuit

/-- The four cells from the set piston to the reset piston. -/
def row (l : Level) : List Block := l.blocksAt [setPiston, near, far, resetPiston]

/-- The row when the bit is 0. -/
def zero : List Block := [setIn, stone, air, resetIn]

/-- The row when the bit is 1. -/
def one : List Block := [setIn, air, stone, resetIn]

/-- The circuit as built is at rest, with the bit 0. -/
theorem circuit_quiescent : circuit.Quiescent ∧ row circuit = zero := by circuit_decide

assert_standard_axioms circuit_quiescent

/-- **Set from 0: the block goes to the far cell and stays.** The set lever is used before
game tick 1. The piston pushes after game ticks 1 and 2, the block is in the far cell after
game tick 3. The lever is switched off before game tick 5; the piston goes back during game
ticks 5 and 6 and is at rest after game tick 7, and the block is still in the far cell. -/
theorem set_moves_block :
    row (rules.runSchedule (schedule.take 1) circuit) =
        [setOut, movingEast, movingEast, resetIn] ∧
      row (rules.runSchedule (schedule.take 2) circuit) =
        [setOut, movingEast, movingEast, resetIn] ∧
      row (rules.runSchedule (schedule.take 3) circuit) = [setOut, headEast, stone, resetIn] ∧
      row (rules.runSchedule (schedule.take 4) circuit) = [setOut, headEast, stone, resetIn] ∧
      row (rules.runSchedule (schedule.take 5) circuit) = [movingEast, air, stone, resetIn] ∧
      row (rules.runSchedule (schedule.take 6) circuit) = [movingEast, air, stone, resetIn] ∧
      row (rules.runSchedule (schedule.take 7) circuit) = one ∧
      (rules.runSchedule (schedule.take 8) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 8) circuit).overflow = false := by
  rw [state_run_1, state_run_2, state_run_3, state_run_4, state_run_5, state_run_6, state_run_7,
    state_run_8]
  circuit_decide

assert_standard_axioms set_moves_block

/-- **The bit 1 holds for ever.** After game tick 8 the level is at rest: the block stays in
the far cell and both pistons stay retracted, for any number of game ticks. -/
theorem one_for_ever (n : ℕ) :
    row (rules.steps n (rules.runSchedule (schedule.take 8) circuit)) = one ∧
      (rules.steps n (rules.runSchedule (schedule.take 8) circuit)).overflow = false := by
  rw [state_run_8, rules.steps_of_quiescent (by circuit_decide)]
  simp only [row, Level.blocksAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms one_for_ever

/-- **Set from 1: nothing moves but the piston.** The set lever is used before game tick 11
and again before game tick 15. The piston extends into the empty near cell and goes back; the
block is in the far cell after every game tick, and the row is as before after game tick
17. -/
theorem set_again_keeps :
    row (rules.runSchedule (schedule.take 10) circuit) = one ∧
      row (rules.runSchedule (schedule.take 11) circuit) = [setOut, movingEast, stone, resetIn] ∧
      row (rules.runSchedule (schedule.take 13) circuit) = [setOut, headEast, stone, resetIn] ∧
      row (rules.runSchedule (schedule.take 15) circuit) = [movingEast, air, stone, resetIn] ∧
      row (rules.runSchedule (schedule.take 17) circuit) = one ∧
      (rules.runSchedule (schedule.take 18) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 18) circuit).overflow = false := by
  rw [state_run_10, state_run_11, state_run_13, state_run_15, state_run_17, state_run_18]
  circuit_decide

assert_standard_axioms set_again_keeps

/-- **Reset from 1: the block goes back to the near cell and stays.** The reset lever is used
before game tick 21. The block is in the near cell after game tick 23. The lever is switched
off before game tick 25, and the piston is at rest after game tick 27. -/
theorem reset_moves_block :
    row (rules.runSchedule (schedule.take 20) circuit) = one ∧
      row (rules.runSchedule (schedule.take 21) circuit) =
        [setIn, movingWest, movingWest, resetOut] ∧
      row (rules.runSchedule (schedule.take 22) circuit) =
        [setIn, movingWest, movingWest, resetOut] ∧
      row (rules.runSchedule (schedule.take 23) circuit) = [setIn, stone, headWest, resetOut] ∧
      row (rules.runSchedule (schedule.take 25) circuit) = [setIn, stone, air, movingWest] ∧
      row (rules.runSchedule (schedule.take 27) circuit) = zero ∧
      (rules.runSchedule (schedule.take 28) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 28) circuit).overflow = false := by
  rw [state_run_20, state_run_21, state_run_22, state_run_23, state_run_25, state_run_27,
    state_run_28]
  circuit_decide

assert_standard_axioms reset_moves_block

/-- **The bit 0 holds for ever.** After game tick 28 the level is at rest: the block stays in
the near cell, for any number of game ticks. -/
theorem zero_for_ever (n : ℕ) :
    row (rules.steps n (rules.runSchedule (schedule.take 28) circuit)) = zero ∧
      (rules.steps n (rules.runSchedule (schedule.take 28) circuit)).overflow = false := by
  rw [state_run_28, rules.steps_of_quiescent (by circuit_decide)]
  simp only [row, Level.blocksAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms zero_for_ever

/-- **Reset from 0: nothing moves but the piston.** The reset lever is used before game tick
31 and again before game tick 35; the block is in the near cell throughout. -/
theorem reset_again_keeps :
    row (rules.runSchedule (schedule.take 30) circuit) = zero ∧
      row (rules.runSchedule (schedule.take 31) circuit) = [setIn, stone, movingWest, resetOut] ∧
      row (rules.runSchedule (schedule.take 33) circuit) = [setIn, stone, headWest, resetOut] ∧
      row (rules.runSchedule (schedule.take 35) circuit) = [setIn, stone, air, movingWest] ∧
      row (rules.runSchedule (schedule.take 37) circuit) = zero ∧
      (rules.runSchedule (schedule.take 38) circuit).overflow = false := by
  rw [state_run_30, state_run_31, state_run_33, state_run_35, state_run_37, state_run_38]
  circuit_decide

assert_standard_axioms reset_again_keeps

/-- **The four pulses return to the start.** After the whole schedule the blocks and the
block entities are those the circuit started with, and the level is at rest. -/
theorem back_to_start :
    (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).blockEntities = circuit.blockEntities ∧
      (rules.runSchedule schedule circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [state_run]
  circuit_decide

assert_standard_axioms back_to_start

end Redstone.Theorems.Memory.PistonMemoryBit
