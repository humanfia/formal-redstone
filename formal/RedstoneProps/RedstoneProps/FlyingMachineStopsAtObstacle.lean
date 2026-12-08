import RedstoneProps.FlyingMachineGlides

/-!
# The flying machine stops at an obstacle

The two-way flying machine of `FlyingMachine.lean`, started towards the east, with a block of
obsidian in its way. Obsidian cannot be pushed, which is how a flying machine is parked: a
station is an immovable block at each end of the track.

```
y = 2   X  Ow S  P←                  the machine as built, X the stone block that holds it
y = 1   .  .  P→ S  Oe  .  .  #      # obsidian, three cells east of the east observer
       -2 -1  0  1  2   3  4  5 = x
```

The stone block `X` is broken before game tick 1. The machine makes two full strokes; then its
east observer stands against the obsidian.

* `at_rest`: with the stone block in place the level is at rest.
* `two_strokes`: after game tick 10 the machine is one cell east, after game tick 20 two
  cells east, whole, with the obsidian where it was.
* `third_stroke_fails`: the west observer has been moved by the second stroke and fires once
  more: after game tick 22 it is on, and the lower piston, which it powers through its slime
  block, has *not* extended. The blocks it would have to push are its slime block, the east
  observer in front of it and the upper piston stuck to it, and the east observer has the
  obsidian in front: `PistonStructureResolver.resolve` fails, and a piston that cannot push
  stays as it is. Nothing has moved, so no observer is updated again.
* `parked_for_ever`: after game tick 26 the level is at rest, with exactly the six blocks of
  the machine two cells east of where it was built and the obsidian, for ever. The machine is
  whole: it has not left a half behind, and it can be sent back by an update at its east
  observer, as in `FlyingMachineWest.lean` (the obsidian has to go first, or a block has to
  change in front of it; that restart is not evaluated here).

Not proved: the stop for an obstacle at any distance (it is one level, with the obsidian
three cells ahead, so that two strokes fit), and the stop in the middle of a stroke, with the
obstacle in front of the half that is pulled.

Checked against the server: the level is also a recorded scenario,
`conformance/data/scenarios/piston/flying-machine-stop.json`, with the inputs of this file (some of
them repeated), so the conformance driver compares the model with the real server on it, game tick
by game tick. That tests the model; it is not part of the proof.
-/

set_option Elab.async false

namespace Redstone.Theorems.PistonStructure.FlyingMachineStop

open FlyingMachine (machine)

/-- The stone block that the west observer watches while the machine is at rest. -/
def stop : Pos := ⟨-2, 2, 0⟩

/-- The obsidian in the way of the east observer. -/
def wall : Pos := ⟨5, 1, 0⟩

/-- The blocks of the level when the machine is `dx` cells east: the obsidian and the six
blocks of the machine. -/
def parked (dx : ℤ) : List (Pos × Block) := (wall, .plain .obsidian) :: machine dx

/-- The machine at rest behind its stone block, with the obsidian three cells ahead. -/
def circuit : Level := .ofCells ((stop, .plain .stone) :: parked 0)

/-- The stone block is broken before game tick 1; thirty game ticks. -/
def schedule : Schedule := .first [.destroy stop] 30

checkpoints state := schedule from circuit

/-- With the stone block in place the level is at rest. -/
theorem at_rest : circuit.Quiescent := by circuit_decide

assert_standard_axioms at_rest

/-- **Two strokes fit.** After game tick 10 the machine is one cell east, after game tick 20
two cells east; the stone block is gone and the obsidian is where it was. -/
theorem two_strokes :
    (rules.runSchedule (schedule.take 10) circuit).world = World.ofList (parked 1) ∧
      (rules.runSchedule (schedule.take 20) circuit).world = World.ofList (parked 2) ∧
      (rules.runSchedule (schedule.take 20) circuit).overflow = false := by
  rw [state_run_10, state_run_20]
  circuit_decide

assert_standard_axioms two_strokes

/-- The machine two cells east with its west observer on. -/
def firing : List (Pos × Block) :=
  (wall, .plain .obsidian) :: (⟨1, 2, 0⟩, .observer ⟨.west, true⟩) :: (machine 2).tail

/-- **The third stroke does not happen.** After game tick 22 the west observer is on and
nothing else has changed: the lower piston is powered and has not extended, because the east
observer cannot be pushed into the obsidian. After game tick 24 the observer is off again and
the blocks are those of the machine at rest. -/
theorem third_stroke_fails :
    (rules.runSchedule (schedule.take 22) circuit).world = World.ofList firing ∧
      (rules.runSchedule (schedule.take 22) circuit).blockAt ⟨2, 1, 0⟩ =
        .pistonBase .sticky_piston ⟨false, .east⟩ ∧
      (rules.runSchedule (schedule.take 22) circuit).blockEvents = [] ∧
      (rules.runSchedule (schedule.take 24) circuit).world = World.ofList (parked 2) := by
  rw [state_run_22, state_run_24]
  circuit_decide

assert_standard_axioms third_stroke_fails

/-- **Parked for ever.** After game tick 26 the level is at rest; from game tick 30 on, for any
number of further game ticks, its blocks are exactly the obsidian and the six blocks of the
machine two cells east of where it was built, and the model has reached no bound. -/
theorem parked_for_ever (n : ℕ) :
    (rules.runSchedule (schedule.take 26) circuit).Quiescent ∧
      (rules.steps n (rules.runSchedule schedule circuit)).world = World.ofList (parked 2) ∧
      (rules.steps n (rules.runSchedule schedule circuit)).overflow = false := by
  rw [state_run_26, state_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [Level.world_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms parked_for_ever

end Redstone.Theorems.PistonStructure.FlyingMachineStop
