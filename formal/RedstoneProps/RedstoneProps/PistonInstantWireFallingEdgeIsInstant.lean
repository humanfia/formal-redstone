import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# Piston instant wire: the falling edge crosses fifteen blocks in one game tick

A line of five sticky pistons, each with a block of redstone in front of it, three blocks
apart; a lamp at the far end. This is the **piston repeater** of the Minecraft Wiki
(`Redstone circuits/Transmission`, "Piston repeater", in the variation the wiki gives where
"the moving block can be replaced with a block of redstone", 1×3×1), chained five times. The
chaining and the lamp are this file's; the stage is the wiki's.

```
y = 1, seen from above (x to the east), one row:

x =  -1   0   1   2   3   4   5   6   7   8   9  10  11  12  13  14  15
      L   P>  #   .   P>  #   .   P>  #   .   P>  #   .   P>  #   .   M

L  lever (on a stone block at y = 0)      P> sticky piston facing east
#  block of redstone (in front of its piston)      .  air      M  redstone lamp
```

A piston that is powered pushes its block of redstone one block east, where it touches the
next piston, which pushes its own block, and so on. Switched off, a sticky piston pulls its
block back, and the moment the block starts to move it is a moving block, which gives no
power: the next piston loses its power in the same game tick, and retracts in the same game
tick too, because a piston's movement is a block event and the game runs the block events
until there are none left.

What is proved, the lever being switched on before game tick 1 and off before game tick 21:

* **rising edge, three game ticks per stage** (`rising`): the block of redstone of stage
  `k` (`k = 1, …, 5`) is in its extended place after game tick `3 k` and not before; the lamp
  lights after game tick 15;
* **falling edge, one game tick for the whole line** (`falling`): after game tick 21, the
  game tick in which the lever goes off, every one of the five blocks has left its extended
  place and the lamp has no power any more (it goes dark four game ticks later, after game
  tick 25, as every lamp does); after game tick 23 the five blocks are back in front of their
  pistons;
* at the end the level has its initial blocks and is at rest.

The line is fifteen blocks long (lever to lamp, sixteen). The statement is for these five
stages; a line of `n` stages is not a variable here (no frame rule).

The level is loaded raw and is at rest. The dropping of the block by a sticky piston that is
powered for less than three game ticks, which the wiki mentions, is not stated.
-/

set_option Elab.async false

namespace Redstone.Theorems.PistonBasic.InstantWire

open Redstone.Theorems.Pulse

/-- The lever. -/
def lever : Pos := ⟨-1, 1, 0⟩

/-- The lamp at the far end. -/
def lamp : Pos := ⟨15, 1, 0⟩

/-- The extended place of the block of redstone of stage `k` (from 0): where it touches the
next piston. -/
def out (k : ℕ) : Pos := ⟨3 * k + 2, 1, 0⟩

/-- The sticky piston of stage `k` (from 0). -/
def base (k : ℕ) : Pos := ⟨3 * k, 1, 0⟩

/-- The cell in front of the piston of stage `k` (from 0), where its block of redstone is
while the piston is retracted. -/
def front (k : ℕ) : Pos := ⟨3 * k + 1, 1, 0⟩

/-- The circuit, all pistons retracted. -/
def circuit : Level :=
  .ofCells ([(⟨-1, 0, 0⟩, .plain .stone), (lever, .lever ⟨.floor, .north, false⟩)] ++
    ((List.range 5).flatMap fun k =>
      [(base k, Block.pistonBase .sticky_piston ⟨false, .east⟩),
        (front k, .plain .redstone_block)]) ++
    [(lamp, .redstoneLamp ⟨false⟩)])

/-- The lever on before game tick 1 and off before game tick 21; 30 game ticks. -/
def schedule : Schedule := .first [.use lever .up] 20 ++ .first [.use lever .up] 10

/-- Which of the five blocks of redstone are in their extended place, from the lever to the
lamp. -/
def extended (l : Level) : List Bool :=
  (List.range 5).map fun k => decide (l.blockAt (out k) = .plain .redstone_block)

/-- What is observed: which blocks are extended, whether the lamp has power (`powered`), and
the lamp itself. -/
def observe (l : Level) : List Bool × Bool × Block :=
  (extended l, l.powered lamp, l.blockAt lamp)

/-- For each stage, from the lever: the kind of block of the piston and of the cell in front of
it, and the block in the extended place. -/
def stroke (l : Level) : List (BlockId × BlockId × Block) :=
  (List.range 5).map fun k =>
    ((l.blockAt (base k)).id, (l.blockAt (front k)).id, l.blockAt (out k))

checkpoints state := schedule from circuit

/-- The circuit as built is at rest, with nothing extended. -/
theorem circuit_quiescent :
    circuit.Quiescent ∧
      observe circuit = ([false, false, false, false, false], false, .redstoneLamp ⟨false⟩) := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **The rising edge: three game ticks per stage.** The state after each of the game ticks 1
to 20: stage `k` arrives after game tick `3 k`, and the lamp lights with the fifth, after game
tick 15. -/
theorem rising :
    after observe schedule circuit (List.range' 1 20) =
        List.replicate 2 ([false, false, false, false, false], false, .redstoneLamp ⟨false⟩) ++
        List.replicate 3 ([true, false, false, false, false], false, .redstoneLamp ⟨false⟩) ++
        List.replicate 3 ([true, true, false, false, false], false, .redstoneLamp ⟨false⟩) ++
        List.replicate 3 ([true, true, true, false, false], false, .redstoneLamp ⟨false⟩) ++
        List.replicate 3 ([true, true, true, true, false], false, .redstoneLamp ⟨false⟩) ++
        List.replicate 6 ([true, true, true, true, true], true, .redstoneLamp ⟨true⟩) ∧
      (rules.runSchedule (schedule.take 20) circuit).overflow = false := by
  rw [show List.range' 1 20 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20] from by decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 20
  circuit_decide

assert_standard_axioms rising

/-- **The falling edge: one game tick for fifteen blocks.** The state after each of the game
ticks 21 to 30: after game tick 21 no block of redstone is in its extended place and the lamp
has no power; the lamp goes dark after game tick 25. At the end the level has its initial
blocks and is at rest. -/
theorem falling :
    after observe schedule circuit (List.range' 21 10) =
        List.replicate 4 ([false, false, false, false, false], false, .redstoneLamp ⟨true⟩) ++
        List.replicate 6 ([false, false, false, false, false], false, .redstoneLamp ⟨false⟩) ∧
      (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [show List.range' 21 10 = [21, 22, 23, 24, 25, 26, 27, 28, 29, 30] from by decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 21 30
  rw [state_run]
  circuit_decide

assert_standard_axioms falling

/-- **Where the blocks are in the game tick of the falling edge.** After game tick 21 each of
the five pistons and the block in front of it are moving blocks (the piston retracts and pulls
its block), and the five extended places are air; after game tick 23 each sticky piston is
retracted with its block of redstone in front of it. -/
theorem retract_together :
    stroke (rules.runSchedule (schedule.take 21) circuit) =
        List.replicate 5 (.moving_piston, .moving_piston, .AIR) ∧
      stroke (rules.runSchedule (schedule.take 23) circuit) =
        List.replicate 5 (.sticky_piston, .redstone_block, .AIR) := by
  rw [state_run_21, state_run_23]
  circuit_decide

assert_standard_axioms retract_together

end Redstone.Theorems.PistonBasic.InstantWire
