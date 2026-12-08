import RedstoneProps.QuiescentLevelStaysForever.Circuit

/-!
# Two pistons, one cell, one piece of dust: the winner depends on where the circuit stands

Two pistons whose heads would extend into the same cell, both powered by one piece of redstone
dust. When the dust changes its power it tells its surroundings: itself and its six neighbours
each send neighbour updates around them. The game collects these seven positions in a hash set
and goes through them in the order of that set (`DefaultRedstoneWireEvaluator`'s
`updatePowerStrength`, here `Component.Dust.updatePowerStrength` with `hashSetOrder`). The
order of a hash set depends on the hash codes of the positions, that is on the coordinates:
the same circuit, moved by one block, can behave differently. Players call this locational.

The circuit, around the dust `D` at `d`:

* a stone block `F` under the dust, at `d` down. The dust powers it;
* a lever east of the dust, on a stone block of its own;
* the *side piston* north of `F` (at `d` down north), facing down. It touches `F` and the
  cell north of the dust;
* the *bottom piston* under `F` (at `d` down down), facing north. It touches `F` only.

Both pistons face the cell at `d` down down north. Seen from the east (z to the right, y up),
the layer of the dust; the lever and its block are one layer further east:

```
y = d.y       .  D          D dust
y = d.y - 1   P↓ F          F stone, P↓ the side piston (facing down)
y = d.y - 2   *  P←         P← the bottom piston (facing north), * the shared cell
            z-1  z
```

Among the seven positions the dust goes through, the side piston is next to two: the cell
north of the dust and `F`. The bottom piston is next to `F` only. When `F` sends its updates,
it tells its neighbours in the fixed order west, east, down, up, north, south: the bottom
piston first. So:

* if the cell north of the dust comes before `F` in the hash set, the side piston is told
  first, its block event is queued first, and it extends;
* if `F` comes first, the bottom piston is told first and extends.

Whoever is told second finds the cell taken when its block event is carried out, and stays
retracted.

`circuitEast` has the dust at `(1, 2, 2)`; `circuitWest` is the same circuit one block further
west, with the dust at `(0, 2, 2)`. The hash set puts the positions in different orders
(`order_east`, `order_west`): at `(1, 2, 2)` the cell north of the dust comes before `F`, at
`(0, 2, 2)` it comes after `F`.

What the theorems say, in game ticks (one redstone tick is two game ticks). The lever is
switched on before game tick 1.

* `side_piston_wins_east`: in `circuitEast` the side piston is extending after game tick 1 and
  extended after game tick 3; the bottom piston stays retracted, for ever
  (`loser_stays_retracted_east`).
* `bottom_piston_wins_west`: in `circuitWest` the bottom piston extends instead, and the side
  piston stays retracted for ever (`loser_stays_retracted_west`).

Both levels are loaded raw and are at rest (`circuitEast_quiescent`, `circuitWest_quiescent`).

The same two circuits were recorded on the real server, at other coordinates with the same two
orders (`conformance/data/scenarios/piston/dust-order-side-first.json` and
`dust-order-below-first.json`).
-/

set_option Elab.async false

namespace Redstone.Theorems.PistonStructure.DustEventOrder

open Component

/-- The dust between the lever to its east and nothing to its west: a line from east to west. -/
def dust (power : Fin 16) : Block := .redstoneWire ⟨.side, .none, power, .none, .side⟩

/-- The circuit with the dust at `(1, 2, 2)`: the side piston at `(1, 1, 1)`, the bottom piston
at `(1, 0, 2)`, the shared cell `(1, 0, 1)`, the lever at `(2, 2, 2)`. -/
def circuitEast : Level :=
  .ofCells [(⟨1, 1, 2⟩, .plain .stone), (⟨2, 1, 2⟩, .plain .stone),
    (⟨1, 2, 2⟩, dust 0), (⟨2, 2, 2⟩, .lever ⟨.floor, .north, false⟩),
    (⟨1, 1, 1⟩, .pistonBase .piston ⟨false, .down⟩),
    (⟨1, 0, 2⟩, .pistonBase .piston ⟨false, .north⟩)]

/-- `circuitEast` moved one block west: the dust at `(0, 2, 2)`, the side piston at
`(0, 1, 1)`, the bottom piston at `(0, 0, 2)`, the shared cell `(0, 0, 1)`, the lever at
`(1, 2, 2)`. -/
def circuitWest : Level :=
  .ofCells [(⟨0, 1, 2⟩, .plain .stone), (⟨1, 1, 2⟩, .plain .stone),
    (⟨0, 2, 2⟩, dust 0), (⟨1, 2, 2⟩, .lever ⟨.floor, .north, false⟩),
    (⟨0, 1, 1⟩, .pistonBase .piston ⟨false, .down⟩),
    (⟨0, 0, 2⟩, .pistonBase .piston ⟨false, .north⟩)]

/-- In `circuitEast` the lever is switched on before game tick 1; four game ticks. -/
def scheduleEast : Schedule := .first [.use ⟨2, 2, 2⟩ .up] 4

/-- In `circuitWest` the lever is switched on before game tick 1; four game ticks. -/
def scheduleWest : Schedule := .first [.use ⟨1, 2, 2⟩ .up] 4

checkpoints east := scheduleEast from circuitEast

checkpoints west := scheduleWest from circuitWest

/-- The order in which dust at `(1, 2, 2)` goes through itself and its neighbours: the cell
north of it second, the block under it fifth. -/
theorem order_east :
    Dust.hashSetOrder ((⟨1, 2, 2⟩ : Pos) :: Direction.values.map (Pos.step ⟨1, 2, 2⟩)) =
      [⟨1, 3, 2⟩, ⟨1, 2, 1⟩, ⟨0, 2, 2⟩, ⟨1, 2, 2⟩, ⟨1, 1, 2⟩, ⟨1, 2, 3⟩, ⟨2, 2, 2⟩] := by
  circuit_decide

assert_standard_axioms order_east

/-- The order in which dust at `(0, 2, 2)` goes through itself and its neighbours: the block
under it second, the cell north of it sixth. -/
theorem order_west :
    Dust.hashSetOrder ((⟨0, 2, 2⟩ : Pos) :: Direction.values.map (Pos.step ⟨0, 2, 2⟩)) =
      [⟨0, 2, 2⟩, ⟨0, 1, 2⟩, ⟨0, 2, 3⟩, ⟨1, 2, 2⟩, ⟨0, 3, 2⟩, ⟨0, 2, 1⟩, ⟨-1, 2, 2⟩] := by
  circuit_decide

assert_standard_axioms order_west

/-- `circuitEast` is at rest as built. -/
theorem circuitEast_quiescent : circuitEast.Quiescent := by circuit_decide

assert_standard_axioms circuitEast_quiescent

/-- `circuitWest` is at rest as built. -/
theorem circuitWest_quiescent : circuitWest.Quiescent := by circuit_decide

assert_standard_axioms circuitWest_quiescent

/-- **With the dust at `(1, 2, 2)` the side piston wins.** After game tick 1 the dust has power
15, the side piston is extended and its head is on the way into the shared cell, and the bottom
piston is still retracted. After game tick 3 the whole level is: the lever on, the dust at 15,
the side piston extended with its head in the shared cell, the bottom piston retracted. The
level is at rest after game tick 4. -/
theorem side_piston_wins_east :
    (rules.runSchedule (scheduleEast.take 1) circuitEast).blocksAt
        [⟨1, 2, 2⟩, ⟨1, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 0, 2⟩] =
        [dust 15, .pistonBase .piston ⟨true, .down⟩, .movingPiston ⟨.down, .normal⟩,
          .pistonBase .piston ⟨false, .north⟩] ∧
      (rules.runSchedule (scheduleEast.take 3) circuitEast).world =
        World.ofList [(⟨1, 1, 2⟩, .plain .stone), (⟨2, 1, 2⟩, .plain .stone),
          (⟨1, 2, 2⟩, dust 15), (⟨2, 2, 2⟩, .lever ⟨.floor, .north, true⟩),
          (⟨1, 1, 1⟩, .pistonBase .piston ⟨true, .down⟩),
          (⟨1, 0, 1⟩, .pistonHead ⟨.down, false, .normal⟩),
          (⟨1, 0, 2⟩, .pistonBase .piston ⟨false, .north⟩)] ∧
      (rules.runSchedule scheduleEast circuitEast).Quiescent ∧
      (rules.runSchedule scheduleEast circuitEast).overflow = false := by
  rw [east_run_1, east_run_3, east_run]
  circuit_decide

assert_standard_axioms side_piston_wins_east

/-- In `circuitEast` the bottom piston stays retracted for ever, although the block above it
stays powered: the cell in front of it holds the head of the side piston. -/
theorem loser_stays_retracted_east (n : ℕ) :
    (rules.steps n (rules.runSchedule scheduleEast circuitEast)).blocksAt
        [⟨1, 2, 2⟩, ⟨1, 0, 1⟩, ⟨1, 0, 2⟩] =
        [dust 15, .pistonHead ⟨.down, false, .normal⟩, .pistonBase .piston ⟨false, .north⟩] ∧
      (rules.steps n (rules.runSchedule scheduleEast circuitEast)).overflow = false := by
  rw [east_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [Level.blocksAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms loser_stays_retracted_east

/-- **One block further west the bottom piston wins.** With the dust at `(0, 2, 2)`, after game
tick 1 the dust has power 15, the bottom piston is extended and its head is on the way into the
shared cell, and the side piston is still retracted. After game tick 3 the whole level is: the
lever on, the dust at 15, the bottom piston extended with its head in the shared cell, the side
piston retracted. The level is at rest after game tick 4. -/
theorem bottom_piston_wins_west :
    (rules.runSchedule (scheduleWest.take 1) circuitWest).blocksAt
        [⟨0, 2, 2⟩, ⟨0, 1, 1⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩] =
        [dust 15, .pistonBase .piston ⟨false, .down⟩, .movingPiston ⟨.north, .normal⟩,
          .pistonBase .piston ⟨true, .north⟩] ∧
      (rules.runSchedule (scheduleWest.take 3) circuitWest).world =
        World.ofList [(⟨0, 1, 2⟩, .plain .stone), (⟨1, 1, 2⟩, .plain .stone),
          (⟨0, 2, 2⟩, dust 15), (⟨1, 2, 2⟩, .lever ⟨.floor, .north, true⟩),
          (⟨0, 1, 1⟩, .pistonBase .piston ⟨false, .down⟩),
          (⟨0, 0, 1⟩, .pistonHead ⟨.north, false, .normal⟩),
          (⟨0, 0, 2⟩, .pistonBase .piston ⟨true, .north⟩)] ∧
      (rules.runSchedule scheduleWest circuitWest).Quiescent ∧
      (rules.runSchedule scheduleWest circuitWest).overflow = false := by
  rw [west_run_1, west_run_3, west_run]
  circuit_decide

assert_standard_axioms bottom_piston_wins_west

/-- In `circuitWest` the side piston stays retracted for ever. -/
theorem loser_stays_retracted_west (n : ℕ) :
    (rules.steps n (rules.runSchedule scheduleWest circuitWest)).blocksAt
        [⟨0, 2, 2⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩] =
        [dust 15, .pistonHead ⟨.north, false, .normal⟩, .pistonBase .piston ⟨false, .down⟩] ∧
      (rules.steps n (rules.runSchedule scheduleWest circuitWest)).overflow = false := by
  rw [west_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [Level.blocksAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms loser_stays_retracted_west

end Redstone.Theorems.PistonStructure.DustEventOrder
