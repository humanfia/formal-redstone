import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# The two-piston T flip-flop

Two pistons (not sticky) face each other across two cells, with one stone block in one of the
cells, as in `PistonMemoryBit.lean`: where the block is, is the bit. Here one input drives both
pistons, and **the block itself selects which piston fires**: the input is sent into both
cells, and only the cell that holds the block passes it on, to the piston behind the block. So
every rising edge of the input pushes the block to the other cell: a T flip-flop.

```
          y = 1                         y = 0
z = -2:   L  i  i  .                    #  #  #  #
z = -1:   .  r1 r2 .                    #  #  #  #
z =  0:   P1 n  f  P2                   #  #  w  S
z =  1:   K  d  .  .                    .  #  .  .
      x = 0  1  2  3                    0  1  2  3      and one stone under `w`, at y = -1

L: the lever (the input)        i: two pieces of dust        r1, r2: repeaters pointing south
P1, P2: pistons facing east and west        n, f: the near and the far cell; the block is in one
d: dust beside the near cell    K: stone beside the piston P1
w: dust under the far cell      S: stone under the piston P2
```

* The lever powers the two pieces of dust `i`, and each repeater points into one cell. A
  repeater that points into the stone block powers it; a repeater that points into an empty
  cell does nothing.
* With the block in the near cell, the powered block gives its power to the dust `d` beside it,
  which points into the stone `K` beside the piston `P1`: `P1` pushes the block to the far cell.
  (A piston takes no power through its front, so the block cannot power `P1` directly.)
* With the block in the far cell, the powered block gives its power to the dust `w` below it,
  which points into the stone `S` under the piston `P2`: `P2` pushes the block back.
* The two pieces of dust `d` and `w` are on different levels and do not touch, so each piston
  hears only of its own cell.

The layout is this file's own: the designs usually built have the same idea (two pistons
facing each other across a block whose position selects the piston that fires) with other
wiring.

**Why it toggles once, however long the input lasts.** When the block arrives in the far cell
while the input is still on, the far repeater powers it at once, and the piston `P2` is
powered. But in that game tick the head of `P1` is still in the near cell, and a piston cannot
push a block into a piston head: `P2` does not move. `P1`, whose block has left, goes back,
and nothing tells `P2` that the near cell is free now: no block next to `P2` changes. So `P2`
stays powered without extending until the input goes off. That it is powered and does not
move is the theorem `held_for_ever`; why, is the explanation just given, read off the levels
of the run. This is the state of a piston that the game leaves behind when no block update
reaches it; a block update next to `P2` in that state, from outside this circuit, would make
it push.

What is proved, about the real rules of the model, with `bit` the position of the block
(`some false`: near cell, `some true`: far cell, `none`: under way):

* `circuit_quiescent`: the level as built, with the block in the near cell, is at rest.
* `toggles_held`: the lever is switched on before game tick 1, off before game tick 11, on
  again before game tick 17 and off before game tick 27. The bit after every game tick: the
  block is under way for three game ticks and is in the other cell from the fifth game tick of
  each rising edge on; the falling edges change nothing.
* `held_for_ever`, `released_for_ever`: with the lever on, and after it has gone off, the
  level is at rest with the block in the far cell: the bit is 1 for ever.
* `back_to_start`: after the second pulse the blocks are those the circuit was built with and
  the level is at rest.
* `toggles_short`: the same with pulses of two game ticks (lever on, two game ticks, lever
  off): each pulse toggles, and the block is in the other cell from the fourth game tick on.

Not proved: a second rising edge before the pistons are back (the runs here leave twelve game
ticks or more between two rising edges), and what an outside block update does to the piston
that is powered without extending.
-/

set_option Elab.async false

namespace Redstone.Theorems.Memory.TwoPistonTFF

open Redstone.Theorems.Pulse

/-- The lever: the input. -/
def lever : Pos := ⟨0, 1, -2⟩

/-- The cell in front of the piston `P1`: the block is here when the bit is 0. -/
def near : Pos := ⟨1, 1, 0⟩

/-- The cell in front of the piston `P2`: the block is here when the bit is 1. -/
def far : Pos := ⟨2, 1, 0⟩

/-- The piston that pushes the block to the far cell. -/
def piston1 : Pos := ⟨0, 1, 0⟩

/-- The piston that pushes the block back to the near cell. -/
def piston2 : Pos := ⟨3, 1, 0⟩

/-- The dust under the far cell, which points into the stone under the piston `P2`. -/
def farDust : Pos := ⟨2, 0, 0⟩

/-- The flip-flop with the lever off and the block in the near cell: the bit is 0. -/
def circuit : Level :=
  .ofCells [
    (⟨2, -1, 0⟩, .plain .stone),
    (⟨0, 0, -2⟩, .plain .stone),
    (⟨1, 0, -2⟩, .plain .stone),
    (⟨2, 0, -2⟩, .plain .stone),
    (⟨3, 0, -2⟩, .plain .stone),
    (⟨0, 0, -1⟩, .plain .stone),
    (⟨1, 0, -1⟩, .plain .stone),
    (⟨2, 0, -1⟩, .plain .stone),
    (⟨3, 0, -1⟩, .plain .stone),
    (⟨0, 0, 0⟩, .plain .stone),
    (⟨1, 0, 0⟩, .plain .stone),
    (farDust, blk% "minecraft:redstone_wire[east=side,north=side,power=0,south=side,west=side]"),
    (⟨3, 0, 0⟩, .plain .stone),
    (⟨1, 0, 1⟩, .plain .stone),
    (lever, blk% "minecraft:lever[face=floor,facing=north,powered=false]"),
    (⟨1, 1, -2⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=side,west=side]"),
    (⟨2, 1, -2⟩, blk% "minecraft:redstone_wire[east=none,north=none,power=0,south=side,west=side]"),
    (⟨1, 1, -1⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
    (⟨2, 1, -1⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
    (piston1, blk% "minecraft:piston[extended=false,facing=east]"),
    (near, .plain .stone),
    (piston2, blk% "minecraft:piston[extended=false,facing=west]"),
    (⟨0, 1, 1⟩, .plain .stone),
    (⟨1, 1, 1⟩, blk% "minecraft:redstone_wire[east=side,north=side,power=0,south=side,west=side]")]

/-- Where the block is: `some false` in the near cell, `some true` in the far cell, `none`
while it is under way or a piston head is in one of the cells. -/
def bit (l : Level) : Option Bool :=
  if l.blocksAt [near, far] = [.plain .stone, .plain .air] then some false
  else if l.blocksAt [near, far] = [.plain .air, .plain .stone] then some true
  else none

/-- The two pistons, extended or not; `none` unless both are in their places. -/
def extended (l : Level) : Option (List Bool) :=
  [piston1, piston2].mapM fun p =>
    match l.blockAt p with
    | .pistonBase _ s => some s.extended
    | _ => none

/-- The lever is switched on before game tick 1, off before game tick 11, on before game tick
17 and off before game tick 27; 32 game ticks. -/
def held : Schedule :=
  .first [.use lever .up] 10 ++ Schedule.first [.use lever .up] 6 ++
    Schedule.first [.use lever .up] 10 ++ Schedule.first [.use lever .up] 6

/-- Two pulses of two game ticks: the lever is switched on before game tick 1, off before game
tick 3, on before game tick 13 and off before game tick 15; 24 game ticks. -/
def short : Schedule :=
  .first [.use lever .up] 2 ++ Schedule.first [.use lever .up] 10 ++
    Schedule.first [.use lever .up] 2 ++ Schedule.first [.use lever .up] 10

checkpoints state := held from circuit
checkpoints quick := short from circuit

theorem bit_advance (l : Level) (n : ℕ) : bit (l.advance n) = bit l := rfl

assert_standard_axioms bit_advance

theorem extended_advance (l : Level) (n : ℕ) : extended (l.advance n) = extended l := rfl

assert_standard_axioms extended_advance

/-- The circuit as built is at rest, with the bit 0. -/
theorem circuit_quiescent : circuit.Quiescent ∧ bit circuit = some false := by circuit_decide

assert_standard_axioms circuit_quiescent

/-- **Every rising edge toggles; the falling edges do nothing.** The bit after each of the 32
game ticks: the block leaves in the second game tick of a rising edge, is under way for three
game ticks, and is in the other cell from the fifth game tick on. -/
theorem toggles_held :
    after bit held circuit (List.range' 1 32) =
        [some false, none, none, none] ++ List.replicate 12 (some true) ++
          [some true, none, none, none] ++ List.replicate 12 (some false) ∧
      (rules.runSchedule held circuit).overflow = false := by
  rw [show List.range' 1 32 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32] from by decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 32
  rw [state_run]
  circuit_decide

assert_standard_axioms toggles_held

/-- **While the input stays on the bit stays 1**, for ever: after game tick 10 the level is at
rest with the lever on, the block in the far cell, the dust under it at 15, and neither piston
extended: the piston `P2` is powered and does not move. -/
theorem held_for_ever (n : ℕ) :
    leverOn (rules.runSchedule (held.take 10) circuit) lever = some true ∧
      (rules.runSchedule (held.take 10) circuit).dustPower farDust = some 15 ∧
      bit (rules.steps n (rules.runSchedule (held.take 10) circuit)) = some true ∧
      extended (rules.steps n (rules.runSchedule (held.take 10) circuit)) = some [false, false] ∧
      (rules.steps n (rules.runSchedule (held.take 10) circuit)).overflow = false := by
  rw [state_run_10, rules.steps_of_quiescent (by circuit_decide), bit_advance,
    extended_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms held_for_ever

/-- **After the input has gone off the bit stays 1**, for ever: after game tick 16 the level
is at rest with the lever off and the block in the far cell. -/
theorem released_for_ever (n : ℕ) :
    leverOn (rules.runSchedule (held.take 16) circuit) lever = some false ∧
      bit (rules.steps n (rules.runSchedule (held.take 16) circuit)) = some true ∧
      (rules.steps n (rules.runSchedule (held.take 16) circuit)).overflow = false := by
  rw [state_run_16, rules.steps_of_quiescent (by circuit_decide), bit_advance,
    Level.overflow_advance]
  circuit_decide

assert_standard_axioms released_for_ever

/-- **Back to the start.** After the second pulse the blocks are those the circuit was built
with and the level is at rest. -/
theorem back_to_start :
    (rules.runSchedule held circuit).world = circuit.world ∧
      (rules.runSchedule held circuit).Quiescent ∧
      (rules.runSchedule held circuit).overflow = false := by
  rw [state_run]
  circuit_decide

assert_standard_axioms back_to_start

/-- **Pulses of two game ticks toggle too.** The bit after each of the 24 game ticks of two
such pulses: the block is in the other cell from the fourth game tick of each pulse on, and
after the second pulse the blocks are those the circuit was built with. -/
theorem toggles_short :
    after bit short circuit (List.range' 1 24) =
        [some false, none, none] ++ List.replicate 9 (some true) ++
          [some true, none, none] ++ List.replicate 9 (some false) ∧
      (rules.runSchedule short circuit).world = circuit.world ∧
      (rules.runSchedule short circuit).Quiescent ∧
      (rules.runSchedule short circuit).overflow = false := by
  rw [show List.range' 1 24 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24] from by decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs quick 1 24
  rw [quick_run]
  circuit_decide

assert_standard_axioms toggles_short

end Redstone.Theorems.Memory.TwoPistonTFF
