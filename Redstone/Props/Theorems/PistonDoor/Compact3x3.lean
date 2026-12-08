import Redstone.Props.Proof.Circuit
import Redstone.Props.Lemmas.Spec.PistonDoor
-- Heavy chain: imported only so that the memory-heavy files of the repository are checked one
-- after the other (about 7 GB here, for the line of dust under the doorway that goes out); see
-- "What it costs" in `Redstone/Props/Proof/README.md`.
import Redstone.Props.Theorems.PistonDoor.Door3x3

/-!
# A compact 3×3 piston door: two sticky sheets and a double piston extender

A doorway three blocks wide and three blocks high, closed by nine blocks of stone and opened
by one lever, in a box of 10 by 5 by 4 blocks: five sticky pistons, four slime blocks, five
honey blocks, two repeaters and twelve pieces of redstone dust. `Door3x3.lean` has the first
3×3 door of this repository, in a box of 462 blocks; this one fills 200.

**Where the design comes from.** It is not a copy of a published door. The small 3×3 doors of
the community are built around a double piston extender for the middle column and are wired
with tricks (block update detectors, zero-tick pulses) that could not be reproduced from
memory faithfully enough to claim one of them. This door is designed here, for the model, from
two things the community uses everywhere: blocks carried on slime and honey, which do not
stick to each other, and the double piston extender. It is checked against the real server
(see below). It is certainly not the smallest possible: `minVolume_le` is an upper bound.

## How it works

The door stands in the plane `z = 0`; the doorway is `x = 0 .. 2`, `y = 1 .. 3`. No block of
the door is moved by a piston of its own.

* **The left column** (`x = 0`) hangs on a column of three honey blocks beside it (`x = -1`,
  in the plane of the door). One sticky piston at `(-3, 1, 0)` pulls the honey one cell west,
  and the honey takes the three stones along.
* **The other six blocks** have a sticky block behind each of them, in the plane `z = 1`: four
  slime blocks behind the upper two rows, two honey blocks behind the lower row. Slime and
  honey do not stick to each other, so these are two separate sheets, each carrying its
  stones: the slime sheet with four stones (eight blocks), the honey sheet with two (four
  blocks). Each sheet is pulled two cells east, out of the way, by a **double piston
  extender** behind the wall: an *outer* sticky piston at `x = 6` that pushes an *inner*
  sticky piston, whose head holds the sheet. The two extenders lie one above the other, in
  the rows `y = 2` and `y = 1`.
* **Two cells with one-cell pistons.** To pull a sheet two cells, the inner piston retracts
  (the sheet comes one cell), the outer piston retracts (the inner piston comes one cell and
  leaves the sheet behind), and the inner piston extends and retracts once more to fetch the
  sheet. The three steps are three signals that go off one after the other, each at one
  place: the dust at `(4, 2, 2)` powers the inner pistons where they are when the door is
  closed (at `x = 4`), the repeater at `(6, 2, 2)` powers the outer pistons four game ticks
  later, and the repeater at `(5, 2, 2)` powers the cell `x = 5`, where the inner pistons are
  after the outer ones have pulled them, eight game ticks later. An inner piston that arrives
  at `x = 5` finds itself powered, extends, and is released two game ticks later. Closing is
  the same in reverse order of places: the outer pistons push the inner ones (with their
  sheets) back to `x = 4`, where the dust is already on.
* **One signal for two pistons.** Each signal is given to the upper piston of a pair. The
  lower one receives it through the cell above it (quasi-connectivity), and through the block
  under the dust at `x = 4`; it looks again because the upper piston moves, or because the
  repeater updates the neighbours of the cell it points at.
* **The left piston** is powered by the block under it, at the end of a line of dust that
  runs under the doorway (`y = 0`). The lever is *on* when the door is closed: every piston
  is extended, and switching the lever off opens the door.
* The block of obsidian at `(4, 1, 2)` carries the dust and touches the honey sheet when the
  door is open: a block that could be moved would be taken along. The one at `(3, 2, 2)`
  keeps the dust beside it, at `(4, 2, 2)`, from connecting to the dust below, at `(3, 1, 2)`:
  connected, the upper piece would turn the corner and no longer point at the piston.

## The level

Layer by layer, from below; in each layer north (`-z`) is at the top and west (`-x`) on the
left. The level is shown closed, as it is loaded:

```
(in every row, x = -3 on the left to x = 6 on the right)

y = -1
  z = 0   .  ## ## ## ## ## ## .  .  .
  z = 1   .  .  .  .  .  .  ## .  .  .
  z = 2   .  .  .  .  .  .  .  .  .  .
  z = 3   .  .  .  .  .  .  .  .  .  .

y = 0
  z = 0   ## d8 d9 da db dc dd .  .  .
  z = 1   .  .  .  .  .  .  de .  .  .
  z = 2   .  .  .  .  .  .  ## .  .  .
  z = 3   .  .  .  .  .  .  .  .  .  .

y = 1
  z = 0   S> h> HO ## ## ## .  .  .  .
  z = 1   .  .  .  .  HO HO h< S< h< S<
  z = 2   .  .  .  .  .  .  df OB ## ##
  z = 3   .  .  .  .  .  .  ## ## ## ##

y = 2
  z = 0   .  .  HO ## ## ## .  .  .  .
  z = 1   .  .  .  .  SL SL h< S< h< S<
  z = 2   .  .  .  .  .  .  OB de R4 R2
  z = 3   .  .  .  .  .  .  L1 df de dd

y = 3
  z = 0   .  .  HO ## ## ## .  .  .  .
  z = 1   .  .  .  .  SL SL .  .  .  .
  z = 2   .  .  .  .  .  .  .  .  .  .
  z = 3   .  .  .  .  .  .  .  .  .  .
```

`##` stone; `OB` obsidian; `SL` slime block; `HO` honey block; `S>` a sticky piston with the
direction it faces (`<` west, `>` east) and `h>` a piston head, likewise; `d` and a
hexadecimal digit, redstone dust and its power; `R` and a digit, a repeater that is on and
its delay; `L1` the lever, on; `. ` air.

## What is proved

* `works`, `isPistonDoor`: this is a working 3 by 3 door (`Spec.PistonDoor.Works`): it
  is closed and at rest; 11 game ticks after the lever is switched off it is at rest
  with nothing left in the way through the doorway; 10 game ticks after the lever is
  switched on again it is at rest with the blocks it started with; the model reached none of
  its bounds.
* `opening_times`: the way through is clear from game tick 8 after the lever is used, and
  not before; the level is at rest from game tick 11.
* `closing_times`: the doorway is closed from game tick 9 after the lever is used again, and
  not before; the level is at rest from game tick 10.
* `stays_open`, `stays_closed`: for ever, as long as the lever is left alone.
* `volume`, `minVolume_le`: the cells the door ever occupies fill a box of 10 by 5 by 4
  blocks, so **the least volume of a working 3 by 3 door is at most 200** (it was 462).

## Checked against the server

The level is also a recorded scenario, `tests/scenarios/piston-door/compact-3x3.json`: the
real server opens and closes it twice, and `lake test` checks that the model does the same,
game tick by game tick. That tests the model on this level; it is not part of the proof.

## What is not proved

* **That 200 is the least volume.** It is an upper bound. The box is 10 wide because the
  extender needs four cells beside the doorway and the left piston three; it is 5 high for
  the line of dust under the doorway and the blocks that carry it; it is 4 deep for the
  line that feeds the repeaters. A lower bound is a statement about every level and is out of
  reach of evaluation.
* **That this is a door of the community.** It is this file's design; see above.
* That the door works for ever: `works` is one opening and one closing, which ends with the
  blocks of the start in a level at rest. See `Redstone/Defs/Spec/PistonDoor.lean`.
* Anything about a player walking through: the model has no player.
-/

set_option Elab.async false

namespace Redstone.Theorems.PistonDoor.Compact3x3

open Spec

/-- Stone: the block of the door and of what carries the redstone. -/
def stone : Block := .plain .stone

/-- Obsidian, which no piston and no sticky block moves. -/
def obsidian : Block := .plain .obsidian

/-- A slime block. -/
def slime : Block := .plain .slime_block

/-- A honey block. -/
def honey : Block := .plain .honey_block

/-- The position of the lever. -/
def lever : Pos := ⟨3, 2, 3⟩

/-- The door, closed, with the lever on. -/
def circuit : Level :=
  .ofCells [
    -- y = -1
    (⟨-2, -1, 0⟩, stone),
    (⟨-1, -1, 0⟩, stone),
    (⟨0, -1, 0⟩, stone),
    (⟨1, -1, 0⟩, stone),
    (⟨2, -1, 0⟩, stone),
    (⟨3, -1, 0⟩, stone),
    (⟨3, -1, 1⟩, stone),
    -- y = 0
    (⟨-3, 0, 0⟩, stone),
    (⟨-2, 0, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=8,south=none,west=side]"),
    (⟨-1, 0, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=9,south=none,west=side]"),
    (⟨0, 0, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=10,south=none,west=side]"),
    (⟨1, 0, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=11,south=none,west=side]"),
    (⟨2, 0, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=12,south=none,west=side]"),
    (⟨3, 0, 0⟩, blk% "minecraft:redstone_wire[east=none,north=none,power=13,south=side,west=side]"),
    (⟨3, 0, 1⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=14,south=up,west=none]"),
    (⟨3, 0, 2⟩, stone),
    -- y = 1
    (⟨-3, 1, 0⟩, .pistonBase .sticky_piston ⟨true, .east⟩),
    (⟨-2, 1, 0⟩, .pistonHead ⟨.east, false, .sticky⟩),
    (⟨-1, 1, 0⟩, honey),
    (⟨0, 1, 0⟩, stone),
    (⟨1, 1, 0⟩, stone),
    (⟨2, 1, 0⟩, stone),
    (⟨1, 1, 1⟩, honey),
    (⟨2, 1, 1⟩, honey),
    (⟨3, 1, 1⟩, .pistonHead ⟨.west, false, .sticky⟩),
    (⟨4, 1, 1⟩, .pistonBase .sticky_piston ⟨true, .west⟩),
    (⟨5, 1, 1⟩, .pistonHead ⟨.west, false, .sticky⟩),
    (⟨6, 1, 1⟩, .pistonBase .sticky_piston ⟨true, .west⟩),
    (⟨3, 1, 2⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=15,south=side,west=none]"),
    (⟨4, 1, 2⟩, obsidian),
    (⟨5, 1, 2⟩, stone),
    (⟨6, 1, 2⟩, stone),
    (⟨3, 1, 3⟩, stone),
    (⟨4, 1, 3⟩, stone),
    (⟨5, 1, 3⟩, stone),
    (⟨6, 1, 3⟩, stone),
    -- y = 2
    (⟨-1, 2, 0⟩, honey),
    (⟨0, 2, 0⟩, stone),
    (⟨1, 2, 0⟩, stone),
    (⟨2, 2, 0⟩, stone),
    (⟨1, 2, 1⟩, slime),
    (⟨2, 2, 1⟩, slime),
    (⟨3, 2, 1⟩, .pistonHead ⟨.west, false, .sticky⟩),
    (⟨4, 2, 1⟩, .pistonBase .sticky_piston ⟨true, .west⟩),
    (⟨5, 2, 1⟩, .pistonHead ⟨.west, false, .sticky⟩),
    (⟨6, 2, 1⟩, .pistonBase .sticky_piston ⟨true, .west⟩),
    (⟨3, 2, 2⟩, obsidian),
    (⟨4, 2, 2⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=14,south=side,west=none]"),
    (⟨5, 2, 2⟩, blk% "minecraft:repeater[delay=4,facing=south,locked=false,powered=true]"),
    (⟨6, 2, 2⟩, blk% "minecraft:repeater[delay=2,facing=south,locked=false,powered=true]"),
    (⟨3, 2, 3⟩, .lever ⟨.floor, .north, true⟩),
    (⟨4, 2, 3⟩, blk% "minecraft:redstone_wire[east=side,north=side,power=15,south=none,west=side]"),
    (⟨5, 2, 3⟩, blk% "minecraft:redstone_wire[east=side,north=side,power=14,south=none,west=side]"),
    (⟨6, 2, 3⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=13,south=none,west=side]"),
    -- y = 3
    (⟨-1, 3, 0⟩, honey),
    (⟨0, 3, 0⟩, stone),
    (⟨1, 3, 0⟩, stone),
    (⟨2, 3, 0⟩, stone),
    (⟨1, 3, 1⟩, slime),
    (⟨2, 3, 1⟩, slime)]

/-- The door: the doorway is the box from `lo` to `hi`, one walks through it along the axis
`z`, it is operated by the lever, and it takes 11 game ticks to open and 10 to
close. -/
def door : PistonDoor where
  level := circuit
  input := lever
  face := .up
  lo := ⟨0, 1, 0⟩
  hi := ⟨2, 3, 0⟩
  through := .z
  door := stone
  openTicks := 11
  closeTicks := 10

/-- The lever is switched off before game tick 1 and on again before game tick 12;
21 game ticks in all. -/
def schedule : Schedule := door.cycle

checkpoints state := schedule from circuit

/-- The level after the door has been opened is the checkpoint after game tick 11. -/
theorem opened_eq : door.opened = state_11 := by
  rw [PistonDoor.opened_eq]
  exact state_run_11

assert_standard_axioms opened_eq

/-- The level after the door has been opened and closed is the last checkpoint. -/
theorem closedAgain_eq : door.closedAgain = state_21 := by
  rw [PistonDoor.closedAgain_eq]
  exact state_run

assert_standard_axioms closedAgain_eq

/-- **The door works.** It is closed and at rest; 11 game ticks after the lever is
switched off the level is at rest and nothing is left in the way through the doorway;
10 game ticks after the lever is switched on again the level is at rest with the
blocks it started with. The model reached none of its bounds. -/
theorem works : door.Works where
  wellFormed := by circuit_decide
  input_outside := by circuit_decide
  door_ne_air := by circuit_decide
  rest := by circuit_decide
  closed := by circuit_decide
  opens := by
    rw [opened_eq]
    circuit_decide
  opened_rest := by
    rw [opened_eq]
    circuit_decide
  opened_ok := by
    rw [opened_eq]
    circuit_decide
  returns := by
    rw [closedAgain_eq]
    circuit_decide
  closed_rest := by
    rw [closedAgain_eq]
    circuit_decide
  closed_ok := by
    rw [closedAgain_eq]
    circuit_decide

assert_standard_axioms works

/-- **A working 3 by 3 piston door.** -/
theorem isPistonDoor : door.IsPistonDoor 3 3 := ⟨by circuit_decide, works⟩

assert_standard_axioms isPistonDoor

/-- **Opening, game tick by game tick.** The lever is switched off before game tick 1. After
game tick 7 something is still in the way; after game tick 8 the way is clear (the inner
pistons are fetching the two sheets, which are already beside the doorway). The level is not
yet at rest after game tick 10 and is at rest after game tick 11. -/
theorem opening_times :
    ¬ door.IsOpen (rules.runSchedule (schedule.take 7) circuit) ∧
      door.IsOpen (rules.runSchedule (schedule.take 8) circuit) ∧
      ¬ (rules.runSchedule (schedule.take 10) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 11) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 11) circuit).overflow = false := by
  rw [state_run_7, state_run_8, state_run_10, state_run_11]
  circuit_decide

assert_standard_axioms opening_times

/-- **Closing, game tick by game tick.** The lever is switched on before game tick
12. After game tick 19 the doorway is not yet closed; after game tick
20 every cell of it holds stone (the inner pistons have pushed the sheets into
place). The level is not yet at rest after game tick 20 and is at rest after game
tick 21. -/
theorem closing_times :
    ¬ door.IsClosed (rules.runSchedule (schedule.take 19) circuit) ∧
      door.IsClosed (rules.runSchedule (schedule.take 20) circuit) ∧
      ¬ (rules.runSchedule (schedule.take 20) circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [state_run_19, state_run_20, state_run]
  circuit_decide

assert_standard_axioms closing_times

/-- With the lever off, the door stays open for ever. -/
theorem stays_open (n : ℕ) : door.IsOpen (rules.steps n door.opened) := works.stays_open n

assert_standard_axioms stays_open

/-- After it has been closed, the door stays closed for ever. -/
theorem stays_closed (n : ℕ) : door.IsClosed (rules.steps n door.closedAgain) :=
  works.stays_closed_again n

assert_standard_axioms stays_closed

/-- The levels of one opening and closing are the checkpoints. -/
theorem trace_eq : door.trace = [
    circuit, state_1, state_2, state_3, state_4, state_5, state_6, state_7, state_8,
    state_9, state_10, state_11, state_12, state_13, state_14, state_15, state_16, state_17,
    state_18, state_19, state_20, state_21] := by
  refine door.trace_eq_of _ rfl fun k hk => ?_
  have hk' : k < 22 := hk
  interval_cases k
  · rfl
  · exact state_run_1
  · exact state_run_2
  · exact state_run_3
  · exact state_run_4
  · exact state_run_5
  · exact state_run_6
  · exact state_run_7
  · exact state_run_8
  · exact state_run_9
  · exact state_run_10
  · exact state_run_11
  · exact state_run_12
  · exact state_run_13
  · exact state_run_14
  · exact state_run_15
  · exact state_run_16
  · exact state_run_17
  · exact state_run_18
  · exact state_run_19
  · exact state_run_20
  · exact state_run_21

assert_standard_axioms trace_eq

/-- **The size of the door**: the cells that hold a block at some game tick of an opening and
a closing fill a bounding box of 10 by 5 by 4 blocks, 200 in all. -/
theorem volume : door.volume = 200 := by
  rw [PistonDoor.volume, trace_eq]
  circuit_decide

assert_standard_axioms volume

/-- The least volume of a working 3 by 3 door is at most 200. -/
theorem minVolume_le : minVolume 3 3 ≤ 200 :=
  volume ▸ Spec.minVolume_le isPistonDoor

assert_standard_axioms minVolume_le

end Redstone.Theorems.PistonDoor.Compact3x3
