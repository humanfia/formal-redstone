import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# A dual-edge detector without an observer: a block of redstone on a sticky piston

A lever drives a sticky piston that carries a block of redstone, so the block is in one of two
cells: the near one while the lever is off, the far one while it is on. Along the two cells
lie two pieces of redstone dust, joined, so that the dust has power wherever the block is. While
the block is on its way from one cell to the other it is a moving block and powers nothing: the
dust is dark for two game ticks on every change of the lever. A torch on the side of the block
under the dust inverts that: it is lit for one redstone tick after each edge of the input.

```
y = 1, seen from above, x to the right          y = 0
z = -1:  L  .  .  .                             #  .  .  .
z =  0:  >  R  f  .                             .  .  .  .
z =  1:  .  d  d  .                             .  #  #  t
     x = 0 … 3                                  x = 0 … 3

L: lever (the input), on a stone block    >: sticky piston facing east    R: block of redstone
f: the cell the block is pushed to    d: redstone dust, on stone
t: torch on the east side of the stone block under the eastern dust (the output)
```

The idea, a signal that is interrupted while a block of redstone moves, is a known way to build
an edge detector without observers; this layout is this file's own. The observer version is
`DualEdge.lean`.

The clock is explained in
`formal/RedstoneProps/RedstoneProps/ButtonGivesFixedLengthPulse/Trace.lean`. What is proved
(`both_edges`):

* **rising edge**: the lever is switched on at time 0; the dust is dark after the game ticks 1
  and 2, and the torch is lit from time 3 to time 5: a pulse of two game ticks that starts three
  game ticks after the edge.
* **falling edge**: the lever is switched off at time 12; the same pulse, from time 15 to
  time 17.
* between and after the pulses the level is at rest (`rests_on`, and the last part of
  `both_edges`), and in the end it has the blocks it started with.

The level is loaded raw and is at rest (`circuit_quiescent`).
-/

set_option Elab.async false

namespace Redstone.Theorems.Pulse.BlockDualEdge

/-- The position of the lever: the input. -/
def lever : Pos := ⟨0, 1, -1⟩

/-- The cell of the block of redstone while the piston is retracted. -/
def near : Pos := ⟨1, 1, 0⟩

/-- The cell the block of redstone is pushed to. -/
def far : Pos := ⟨2, 1, 0⟩

/-- The dust next to the near cell. -/
def dustNear : Pos := ⟨1, 1, 1⟩

/-- The dust next to the far cell; the block under it carries the torch. -/
def dustFar : Pos := ⟨2, 1, 1⟩

/-- The position of the torch: the output. -/
def out : Pos := ⟨3, 0, 1⟩

/-- A block of redstone. -/
def redstoneBlock : Block := blk% "minecraft:redstone_block"

/-- The detector at rest with the lever off: the block of redstone is in the near cell, the
dust has power and the torch is out. -/
def circuit : Level :=
  .ofCells [
    (⟨0, 0, -1⟩, .plain .stone),
    (⟨1, 0, 1⟩, .plain .stone),
    (⟨2, 0, 1⟩, .plain .stone),
    (⟨3, 0, 1⟩, blk% "minecraft:redstone_wall_torch[facing=east,lit=false]"),
    (⟨0, 1, -1⟩, blk% "minecraft:lever[face=floor,facing=north,powered=false]"),
    (⟨0, 1, 0⟩, blk% "minecraft:sticky_piston[extended=false,facing=east]"),
    (⟨1, 1, 0⟩, blk% "minecraft:redstone_block"),
    (⟨1, 1, 1⟩, blk% "minecraft:redstone_wire[east=side,north=side,power=15,south=none,west=none]"),
    (⟨2, 1, 1⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=14,south=none,west=side]")]

/-- What is observed: is the lever on, is the block of redstone in the near cell, is it in the
far cell, the powers of the two pieces of dust, is the torch lit. -/
def observe (l : Level) : Option (Bool × Bool × Bool × ℕ × ℕ × Bool) := do
  return (← leverOn l lever, l.blockAt near == redstoneBlock, l.blockAt far == redstoneBlock,
    ← l.dustPower dustNear, ← l.dustPower dustFar, ← torchLit l out)

/-- The lever is switched on before game tick 1 and off before game tick 13; 24 game ticks. -/
def schedule : Schedule := .first [.use lever .up] 12 ++ Schedule.first [.use lever .up] 12

checkpoints state := schedule from circuit

/-- Before the lever is used the detector is at rest. -/
theorem circuit_quiescent :
    circuit.Quiescent ∧ observe circuit = some (false, true, false, 15, 14, false) ∧
      circuit.overflow = false := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **One pulse on each edge.** What is observed after each of the 24 game ticks. The lever is
switched on before game tick 1 and off before game tick 13; the torch is lit after the game
ticks 3 and 4 and after the game ticks 15 and 16, and at no other time. In the end the level is
at rest with the blocks it started with. -/
theorem both_edges :
    after observe schedule circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
      19, 20, 21, 22, 23, 24] =
        [some (true, false, false, 0, 0, false), some (true, false, false, 0, 0, false),
          some (true, false, true, 14, 15, true), some (true, false, true, 14, 15, true)] ++
          List.replicate 8 (some (true, false, true, 14, 15, false)) ++
          [some (false, false, false, 0, 0, false), some (false, false, false, 0, 0, false),
            some (false, true, false, 15, 14, true), some (false, true, false, 15, 14, true)] ++
          List.replicate 8 (some (false, true, false, 15, 14, false)) ∧
      (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 24
  rw [state_run]
  circuit_decide

assert_standard_axioms both_edges

/-- **Between the edges the detector rests with the torch out**, for as long as the lever
stays on. -/
theorem rests_on (n : ℕ) :
    observe (rules.steps n (rules.runSchedule (schedule.take 12) circuit)) =
        some (true, false, true, 14, 15, false) ∧
      (rules.steps n (rules.runSchedule (schedule.take 12) circuit)).overflow = false := by
  rw [state_run_12, rules.steps_of_quiescent (by circuit_decide)]
  simp only [observe, leverOn, torchLit, Level.blockAt_advance, Level.dustPower_advance,
    Level.overflow_advance]
  circuit_decide

assert_standard_axioms rests_on

end Redstone.Theorems.Pulse.BlockDualEdge
