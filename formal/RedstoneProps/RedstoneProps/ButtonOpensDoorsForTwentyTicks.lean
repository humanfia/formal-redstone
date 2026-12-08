import RedstoneProps.QuiescentLevelStaysForever.Circuit
import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# An iron door, an iron trapdoor and a fence gate on a button

The entrance every player builds first: a stone button on the wall next to an iron door. Here
the block that carries the button has all three kinds of openable block around it.

```
y = 2     T  D           T iron trapdoor, lying on the block     D upper half of the door
y = 1  G  #  D           # stone, with the button on its north face (at z = -1)
y = 0  #  #  #           G oak fence gate; the door, the gate and the block stand on stone
x =   -1  0  1
```

A pressed button powers the block it is attached to strongly, so the door (lower half), the
trapdoor and the gate, which touch that block, all have a signal while the button is down.

What is proved, the button being pressed before game tick 1:

* `open_for_twenty`: after each of the game ticks 1 to 19 the button is down and all three are
  open and `powered` (both halves of the door); after game tick 20 the button is up and all
  three are closed. **The door is open for 20 game ticks (one second)**, the pulse of a stone
  button, and it opens and closes with no delay of its own.
* `back_to_rest`: the level after game tick 20 has the blocks it started with, and one game
  tick later it is at rest, so everything stays closed for ever.

The level is loaded raw with everything closed and is at rest (`circuit_quiescent`). Each
opening and closing draws from the level's random number generator for the pitch of its
sound; the theorems are about the blocks.

Not here: a pressure plate in front of the door, which needs an entity to stand on it (entity
motion is `Float`, which the kernel does not evaluate), and a wooden button held down by an
arrow, for the same reason.

Checked against the server: the level is also a recorded scenario,
`conformance/data/scenarios/piston- door/button-doors.json`, with the inputs of this file (some of
them repeated), so the conformance driver compares the model with the real server on it, game tick
by game tick. That tests the model; it is not part of the proof.
-/

set_option Elab.async false

namespace Redstone.Theorems.PistonDoor.ButtonDoors

open Redstone.Theorems.Pulse

/-- The position of the button, on the north face of the stone block at `(0, 1, 0)`. -/
def button : Pos := ⟨0, 1, -1⟩

/-- The lower half of the door. -/
def doorLower : Pos := ⟨1, 1, 0⟩

/-- The upper half of the door. -/
def doorUpper : Pos := ⟨1, 2, 0⟩

/-- The position of the trapdoor, on top of the block that carries the button. -/
def trapdoor : Pos := ⟨0, 2, 0⟩

/-- The position of the fence gate. -/
def gate : Pos := ⟨-1, 1, 0⟩

/-- The observed blocks: button, lower and upper half of the door, trapdoor, gate. -/
def cells : List Pos := [button, doorLower, doorUpper, trapdoor, gate]

/-- The blocks of `cells` when the button is down (`on`) and all three follow it. -/
def following (on : Bool) : List Block :=
  [.button .stone_button ⟨.wall, .north, on⟩,
    .door .iron_door { facing := .north, half := .lower, hinge := .left, «open» := on,
                       powered := on },
    .door .iron_door { facing := .north, half := .upper, hinge := .left, «open» := on,
                       powered := on },
    .trapDoor .iron_trapdoor { facing := .north, half := .bottom, «open» := on, powered := on,
                               waterlogged := false },
    .fenceGate .oak_fence_gate { facing := .north, in_wall := false, «open» := on,
                                 powered := on }]

/-- The button on its block with the door, the trapdoor and the gate, all closed. -/
def circuit : Level :=
  .ofCells ([(⟨-1, 0, 0⟩, .plain .stone), (⟨0, 0, 0⟩, .plain .stone), (⟨1, 0, 0⟩, .plain .stone),
    (⟨0, 1, 0⟩, .plain .stone)] ++ cells.zip (following false))

/-- The button is pressed before game tick 1; 21 game ticks. -/
def schedule : Schedule := .first [.use button .north] 21

checkpoints state := schedule from circuit

/-- With the button up and everything closed the level is at rest. -/
theorem circuit_quiescent : circuit.Quiescent ∧ circuit.blocksAt cells = following false := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **Open for 20 game ticks.** After each of the game ticks 1 to 19 the button is down and the
door (both halves), the trapdoor and the gate are open; after game tick 20 the button is up
and all are closed. -/
theorem open_for_twenty :
    after (·.blocksAt cells) schedule circuit (List.range' 1 20) =
        List.replicate 19 (following true) ++ [following false] ∧
      (rules.runSchedule (schedule.take 20) circuit).overflow = false := by
  rw [show List.range' 1 20 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20] from by decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 20
  circuit_decide

assert_standard_axioms open_for_twenty

/-- **Closed again, for ever.** The level after game tick 20 has the blocks it started with;
one game tick later it is at rest, and the door, the trapdoor and the gate stay closed until
the button is pressed again. -/
theorem back_to_rest (n : ℕ) :
    (rules.runSchedule (schedule.take 20) circuit).world = circuit.world ∧
      (rules.steps n (rules.runSchedule schedule circuit)).blocksAt cells = following false ∧
      (rules.steps n (rules.runSchedule schedule circuit)).overflow = false := by
  rw [state_run_20, state_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [Level.blocksAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms back_to_rest

end Redstone.Theorems.PistonDoor.ButtonDoors
