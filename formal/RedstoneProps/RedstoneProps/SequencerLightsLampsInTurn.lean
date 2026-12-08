import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# A redstone sequencer: four lamps light one after another, and reset

The sequencer of every tutorial: a line of repeaters with a block after each, and an output
beside each block. When the input goes on, the outputs come on one after another, each after
the delay of the repeaters before it; when it goes off they go out in the same order; and the
circuit is then as it was, ready for the next run. The delays 1, 2, 3 and 4 (redstone ticks)
are chosen here to make every step of the sequence different; the layout is this file's own
and is the usual one.

```
y = 1, seen from above (x to the east, z to the south); stone at y = 0 under the row
z = 0, nothing under the lamps:

x =     0    1    2    3    4    5    6    7    8
z = 0:  L    R1   S    R2   S    R3   S    R4   S        L lever   Rk repeater east, delay k
z = 1:            M1        M2        M3        M4      S stone   Mk redstone lamp
```

Each repeater powers the stone block in front of it strongly, the block lights the lamp beside
it and feeds the next repeater.

What is proved (`sequence`), the lever being switched on before game tick 1 and off before
game tick 27:

* the lamps light after game ticks 2, 6, 12 and 20: **2, 4, 6 and 8 game ticks apart**, the
  delays of the four repeaters;
* the lamps go dark after game ticks 32, 36, 42 and 50: the same steps of 4, 6 and 8 game
  ticks. The repeaters switch off 2, 6, 12 and 20 game ticks after the lever, as they switched
  on, and each lamp goes dark four game ticks after its repeater (a lamp waits four game ticks
  of its own before it goes dark);
* **reset:** after game tick 52 the level has the blocks it started with and is at rest, so the
  next time the lever is switched on the same sequence runs again.

The level is loaded raw and is at rest.
-/

set_option Elab.async false

namespace Redstone.Theorems.Misc.Sequencer

open Redstone.Theorems.Pulse

/-- The lever: the input. -/
def lever : Pos := ⟨0, 1, 0⟩

/-- The four lamps, in the order in which they light. -/
def lamps : List Pos := [⟨2, 1, 1⟩, ⟨4, 1, 1⟩, ⟨6, 1, 1⟩, ⟨8, 1, 1⟩]

/-- A repeater east with the given delay, off. -/
def rep (delay : IntRange 1 4) : Block :=
  .repeater { delay, facing := .west, locked := false, powered := false }

/-- The circuit, everything off. -/
def circuit : Level :=
  .ofCells ((List.range 9).map (fun x => ((⟨x, 0, 0⟩ : Pos), Block.plain .stone)) ++
    [(lever, .lever ⟨.floor, .north, false⟩),
      (⟨1, 1, 0⟩, rep ⟨1, by decide, by decide⟩), (⟨2, 1, 0⟩, .plain .stone),
      (⟨3, 1, 0⟩, rep ⟨2, by decide, by decide⟩), (⟨4, 1, 0⟩, .plain .stone),
      (⟨5, 1, 0⟩, rep ⟨3, by decide, by decide⟩), (⟨6, 1, 0⟩, .plain .stone),
      (⟨7, 1, 0⟩, rep ⟨4, by decide, by decide⟩), (⟨8, 1, 0⟩, .plain .stone)] ++
    lamps.map fun p => (p, .redstoneLamp ⟨false⟩))

/-- The lever on before game tick 1 and off before game tick 27; 52 game ticks. -/
def schedule : Schedule := .first [.use lever .up] 26 ++ .first [.use lever .up] 26

/-- The four lamps (the blocks themselves: a dark lamp is a lamp in its place). -/
def observe (l : Level) : List Block := l.blocksAt lamps

/-- The lamps with the first `n` lit. -/
def litFirst (n : ℕ) : List Block :=
  (List.range 4).map fun i => .redstoneLamp ⟨decide (i < n)⟩

/-- The lamps with the first `n` dark and the others lit. -/
def darkFirst (n : ℕ) : List Block :=
  (List.range 4).map fun i => .redstoneLamp ⟨decide (n ≤ i)⟩

checkpoints state := schedule from circuit

/-- The circuit as built is at rest, with every lamp dark. -/
theorem circuit_quiescent : circuit.Quiescent ∧ observe circuit = litFirst 0 := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **The sequence.** The lamps after each of the 52 game ticks: they light after game ticks
2, 6, 12 and 20, and go dark after game ticks 32, 36, 42 and 50. At the end the level has its
initial blocks and is at rest. -/
theorem sequence :
    after observe schedule circuit (List.range' 1 52) =
        [litFirst 0] ++ List.replicate 4 (litFirst 1) ++ List.replicate 6 (litFirst 2) ++
          List.replicate 8 (litFirst 3) ++ List.replicate 12 (litFirst 4) ++
          List.replicate 4 (darkFirst 1) ++ List.replicate 6 (darkFirst 2) ++
          List.replicate 8 (darkFirst 3) ++ List.replicate 3 (darkFirst 4) ∧
      (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [show List.range' 1 52 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
    42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52] from by decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 52
  rw [state_run]
  circuit_decide

assert_standard_axioms sequence

end Redstone.Theorems.Misc.Sequencer
