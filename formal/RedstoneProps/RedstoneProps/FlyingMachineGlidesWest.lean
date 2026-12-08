import RedstoneProps.FlyingMachineGlides

/-!
# The two-way flying machine, the other way

`FlyingMachine.lean` starts the two-way engine (two observers, two slime blocks, two sticky
pistons) at its west observer and follows it east. The engine is its own image under a half
turn, and an update at the *east* observer sends it west. That direction is stated here, on
the same six blocks (`FlyingMachine.machine`).

```
y = 2      Ow S  P←           the machine as built
y = 1      .  P→ S  Oe  X     X: a stone block in front of the east observer
       -2 -1  0  1  2   3 = x
```

`X` is broken before game tick 1; the east observer sees it and fires. Everything then goes as
in the eastward flight with the two halves exchanged: the upper piston pushes the rear half
(upper slime block, west observer, lower piston) west, the west observer fires, and the lower
piston pulls the front half after it.

* `at_rest`: with the stone block in place the machine is at rest.
* `first_cycle`, `second_cycle`: after game tick 10 the level consists of exactly the six
  blocks of the machine, each one cell *west* of where it was built, with one scheduled tick
  (the east observer's, two game ticks ahead) and nothing moving; after game tick 20 the same
  two cells west.
* `glides`: the certificate `Rules.Glide` for the vector `(-1, 0, 0)`: ten game ticks take the
  level after game tick 10 to itself, one block west and ten game ticks later, with five more
  ticks scheduled, up to the state of the random number generator.

So the engine is two-way in the model as in the game: which observer is updated decides the
direction, and the speed is the same, one block in ten game ticks.

Not proved: that the half turn is a symmetry of the rules (the two directions are two
evaluations; nothing here derives one from the other), and that the machine flies for ever
(see `FlyingMachine.lean` and the top of
`formal/RedstoneProps/RedstoneProps/QuiescentLevelStaysForever/Translate.lean`: translation
invariance of the game tick is not proved for any block).

Checked against the server: the level is also a recorded scenario,
`conformance/data/scenarios/piston/flying-machine-west.json`, with the inputs of this file (some of
them repeated), so the conformance driver compares the model with the real server on it, game tick
by game tick. That tests the model; it is not part of the proof.
-/

set_option Elab.async false

namespace Redstone.Theorems.PistonStructure.FlyingMachineWest

open FlyingMachine (machine)

/-- The stone block that the east observer watches while the machine is at rest. -/
def stop : Pos := ⟨3, 1, 0⟩

/-- The machine at rest: the six blocks, and the stone block in front of the east observer. -/
def circuit : Level := .ofCells ((stop, .plain .stone) :: machine 0)

/-- The stone block is broken before game tick 1; twenty game ticks. -/
def schedule : Schedule := .first [.destroy stop] 20

checkpoints state := schedule from circuit

/-- With the stone block in place the machine is at rest. -/
theorem at_rest : circuit.Quiescent := by circuit_decide

assert_standard_axioms at_rest

/-- The scheduled ticks of the machine `dx` cells east (so `dx` is negative here) at the end
of a westward cycle: the tick of the east observer, which has just been moved, two game ticks
ahead. -/
def pendingAt (dx : ℤ) : List (Pos × BlockId × ℕ × TickPriority) :=
  [(⟨2 + dx, 1, 0⟩, .observer, 2, .normal)]

/-- **The first cycle: one block west in ten game ticks.** After game tick 10 the blocks of
the level are exactly the six blocks of the machine, each one cell west of where it was
built; the stone block is gone. The only scheduled tick is the east observer's, two game
ticks ahead; no block is moving and no block event is waiting. -/
theorem first_cycle :
    (rules.runSchedule (schedule.take 10) circuit).world = World.ofList (machine (-1)) ∧
      (rules.runSchedule (schedule.take 10) circuit).pending = pendingAt (-1) ∧
      (rules.runSchedule (schedule.take 10) circuit).blockEntityTickers = [] ∧
      (rules.runSchedule (schedule.take 10) circuit).blockEvents = [] ∧
      (rules.runSchedule (schedule.take 10) circuit).overflow = false := by
  rw [state_run_10]
  circuit_decide

assert_standard_axioms first_cycle

/-- **The second cycle: one more block in ten more game ticks.** After game tick 20 the level
is what it was after game tick 10, one block further west. -/
theorem second_cycle :
    (rules.runSchedule schedule circuit).world = World.ofList (machine (-2)) ∧
      (rules.runSchedule schedule circuit).pending = pendingAt (-2) ∧
      (rules.runSchedule schedule circuit).blockEntityTickers = [] ∧
      (rules.runSchedule schedule circuit).blockEvents = [] ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [state_run]
  circuit_decide

assert_standard_axioms second_cycle

/-- **The certificate of the westward stroke.** Ten game ticks take the level after game tick
10 to itself, moved one block west and ten game ticks on in time, with five more ticks
scheduled, up to the state of the random number generator. This is one stroke; see
`FlyingMachine.glides` for what it does and does not say about the strokes after it. -/
theorem glides :
    rules.Glide (rules.runSchedule (schedule.take 10) circuit) ⟨-1, 0, 0⟩ 10 5 := by
  rw [state_run_10]
  exact ⟨state_20.random,
    (Rules.steps_of_runs (k := 10) (m := 10) state_run_10 state_run_20 (by circuit_decide)).trans
      (Level.eq_of_beqBlocks (by circuit_decide))⟩

assert_standard_axioms glides

end Redstone.Theorems.PistonStructure.FlyingMachineWest
