import RedstoneProps.QuiescentLevelStaysForever.Circuit

/-!
# A double iron door opened by one line of dust

Two iron doors side by side with their hinges on the outer sides, so that they swing apart
like the two wings of one door, and one line of redstone dust on the lintel above them.

```
y = 4     L  d  d        L lever (on the block at x = -1)   d redstone dust on the lintel
y = 3     #  #  #        # stone: the lintel
y = 2        A  B        A the west door, hinge left         B the east door, hinge right
y = 1        A  B
y = 0        #  #        the floor
x =      -1  0  1
```

Dust on a block powers that block, and a door looks for a signal at both of its halves
(`DoorBlock.neighborChanged`), so each door is switched by the piece of dust above it: the
upper half touches the powered lintel. The lower halves follow in the same game tick.

What is proved:

* `circuit_quiescent`: the level as loaded (lever off, both doors closed) is at rest.
* `on_opens`: in the game tick in which the lever is switched on, all four halves are open and
  `powered`, with the dust at 15 and 14; the level is at rest, and the doors stay open for
  ever. The hinges stay where they are: `left` on the west door, `right` on the east one. In
  the game the hinge decides to which side a door swings, so the two open away from each
  other; the model has no geometry of an open door, and the theorem is about the block states.
* `off_closes`: in the game tick in which the lever is switched off again, all four halves
  are closed; the blocks are those of the start, for ever.

There is no delay anywhere: the dust, the lintel and the doors all switch within the game tick
of the lever.

The layout is the usual one for a double door wired from above. Double doors opened by
pressure plates are not here: a plate needs an entity (`formal/RedstoneProps/README.md`).

Checked against the server: the level is also a recorded scenario,
`conformance/data/scenarios/piston- door/double-door.json`, with the inputs of this file (some of
them repeated), so the conformance driver compares the model with the real server on it, game tick
by game tick. That tests the model; it is not part of the proof.
-/

set_option Elab.async false

namespace Redstone.Theorems.PistonDoor.DoubleDoor

/-- The position of the lever. -/
def lever : Pos := ⟨-1, 4, 0⟩

/-- A half of an iron door that faces north. -/
def doorState (half : DoubleBlockHalf) (hinge : DoorHingeSide) (on : Bool) : Block :=
  .door .iron_door { facing := .north, half := half, hinge := hinge, «open» := on,
                     powered := on }

/-- The four halves: the west door from below, then the east door from below. -/
def halves : List Pos := [⟨0, 1, 0⟩, ⟨0, 2, 0⟩, ⟨1, 1, 0⟩, ⟨1, 2, 0⟩]

/-- The four halves, all open and powered (`on`) or all closed. -/
def doors (on : Bool) : List Block :=
  [doorState .lower .left on, doorState .upper .left on, doorState .lower .right on,
    doorState .upper .right on]

/-- The two pieces of dust on the lintel. -/
def dust : List Pos := [⟨0, 4, 0⟩, ⟨1, 4, 0⟩]

/-- The two doors under their lintel, closed, with the lever off. -/
def circuit : Level :=
  .ofCells ([(⟨0, 0, 0⟩, .plain .stone), (⟨1, 0, 0⟩, .plain .stone),
    (⟨-1, 3, 0⟩, .plain .stone), (⟨0, 3, 0⟩, .plain .stone), (⟨1, 3, 0⟩, .plain .stone),
    (lever, .lever ⟨.floor, .north, false⟩),
    (⟨0, 4, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
    (⟨1, 4, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]")]
    ++ halves.zip (doors false))

/-- The lever is switched on before game tick 1; two game ticks. -/
def switchOn : Schedule := .first [.use lever .up] 2

/-- The lever is switched on before game tick 1 and off again before game tick 3; four game
ticks. -/
def onAndOff : Schedule := .first [.use lever .up] 2 ++ .first [.use lever .up] 2

checkpoints opened := switchOn from circuit

checkpoints toggled := onAndOff from circuit

/-- With the lever off and both doors closed the level is at rest. -/
theorem circuit_quiescent : circuit.Quiescent ∧ circuit.blocksAt halves = doors false := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **One lever opens both doors at once.** After the game tick in which the lever is used all
four halves are open and the level is at rest; the dust has the powers 15 and 14, and all
stays so for ever. -/
theorem on_opens (n : ℕ) :
    (rules.runSchedule (switchOn.take 1) circuit).blocksAt halves = doors true ∧
      (rules.runSchedule (switchOn.take 1) circuit).Quiescent ∧
      (rules.steps n (rules.runSchedule switchOn circuit)).blocksAt halves = doors true ∧
      (dust.map (rules.steps n (rules.runSchedule switchOn circuit)).dustPower) =
        [some 15, some 14] ∧
      (rules.steps n (rules.runSchedule switchOn circuit)).overflow = false := by
  rw [opened_run_1, opened_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [dust, List.map_cons, List.map_nil, Level.blocksAt_advance, Level.dustPower_advance,
    Level.overflow_advance]
  circuit_decide

assert_standard_axioms on_opens

/-- **And closes both at once.** After the game tick in which the lever is switched off (game
tick 3) all four halves are closed and the level has the blocks it started with; they stay
closed for ever. -/
theorem off_closes (n : ℕ) :
    (rules.runSchedule (onAndOff.take 3) circuit).blocksAt halves = doors false ∧
      (rules.runSchedule onAndOff circuit).world = circuit.world ∧
      (rules.steps n (rules.runSchedule onAndOff circuit)).blocksAt halves = doors false ∧
      (rules.steps n (rules.runSchedule onAndOff circuit)).overflow = false := by
  rw [toggled_run_3, toggled_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [Level.blocksAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms off_closes

end Redstone.Theorems.PistonDoor.DoubleDoor
