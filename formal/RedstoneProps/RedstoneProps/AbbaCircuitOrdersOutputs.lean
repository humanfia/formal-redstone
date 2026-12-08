import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# The ABBA circuit: on in the order A, B, off in the order B, A

An ABBA circuit has one input and several outputs. When the input goes on, the outputs go on
one after the other (A, then B); when it goes off, they go off in the reverse order (B, then
A). It is what drives piston extenders and doors that must retract in the opposite order.

This is the **"Horizontal Wall ABBA"** of the Minecraft Wiki
(`Redstone circuits/Miscellaneous`, schematic gallery "ABBA Circuit"), with two outputs, laid
flat on stone. The wiki's schematic ends each output in a cell marked "output"; here
that cell is a repeater (delay 1) pointing away from the circuit, with a redstone lamp in front
of it, so that the output can be seen and drives a mechanism the way the schematic's arrow
says. That output stage is the only addition.

```
y = 1, seen from above (x to the east, z to the south); stone at y = 0 under the rows
z = 0 to 2, nothing under the lamps:

          x = -1  0    1    2    3    4
z = 0:        L   d    R>   S    R>   S        L lever (the input)   d dust
z = 1:                      a    <R   b        R> repeater east (delay 1)   S stone
z = 2:                      Rv        Rv       a, b dust (a points east and south, b west and south)
z = 3:                      A         B        <R repeater west (delay 1)
                                               Rv repeater south (delay 1)   A, B lamps
```

How it works: the forward chain `R> S R> S` powers the two stone blocks one after the other,
and each powers the dust beside it, so `a` comes on before `b`. Going back, the repeater `<R`
carries the power of `b` to `a`. When the input goes off, `a` is still held by `<R` until `b`
has gone off: the outputs go off from the far end back.

What is proved (`abba`), the lever being switched on before game tick 1 and off before game
tick 21:

* on: the dust `a` has power after game tick 2, `b` after game tick 4; the output repeaters
  switch on after game ticks 4 (A) and 6 (B), and so do the lamps;
* off: `b` loses its power after game tick 24 and `a` after game tick 26 (B before A); the
  output repeaters switch off after game ticks 26 (B) and 28 (A), and the lamps, which wait
  four game ticks of their own, go dark after game ticks 30 (B) and 32 (A);
* after game tick 40 the level has the blocks it started with and is at rest
  (`Level.Quiescent`): it stays so for ever, and the next input repeats the run.

The level is loaded raw and is at rest (`circuit_quiescent`). Only two outputs are built; the
wiki's design repeats the pair of a stone block and two repeaters for every further output.
-/

set_option Elab.async false

namespace Redstone.Theorems.Misc.ABBA

open Redstone.Theorems.Pulse

/-- The lever: the input. -/
def lever : Pos := ⟨-1, 1, 0⟩

/-- The dust beside the first stone block, which feeds output A. -/
def dustA : Pos := ⟨2, 1, 1⟩

/-- The dust beside the second stone block, which feeds output B. -/
def dustB : Pos := ⟨4, 1, 1⟩

/-- The repeater of output A. -/
def outA : Pos := ⟨2, 1, 2⟩

/-- The repeater of output B. -/
def outB : Pos := ⟨4, 1, 2⟩

/-- The lamp of output A. -/
def lampA : Pos := ⟨2, 1, 3⟩

/-- The lamp of output B. -/
def lampB : Pos := ⟨4, 1, 3⟩

/-- A repeater with delay 1 whose input is on the side `facing`. -/
def rep (facing : HorizontalDirection) : Block :=
  .repeater { delay := ⟨1, by decide, by decide⟩, facing, locked := false, powered := false }

/-- The stone floor under the lever and the two rows of the circuit. -/
def floor : List (Pos × Block) :=
  [-1, 0, 1, 2, 3, 4].flatMap fun x =>
    [0, 1, 2].map fun z => ((⟨x, 0, z⟩ : Pos), Block.plain .stone)

/-- The circuit, everything off. -/
def circuit : Level :=
  .ofCells (floor ++ [
    (lever, .lever ⟨.floor, .north, false⟩),
    (⟨0, 1, 0⟩, .redstoneWire ⟨.side, .none, 0, .none, .side⟩),
    (⟨1, 1, 0⟩, rep .west), (⟨2, 1, 0⟩, .plain .stone),
    (⟨3, 1, 0⟩, rep .west), (⟨4, 1, 0⟩, .plain .stone),
    (dustA, .redstoneWire ⟨.side, .none, 0, .side, .none⟩),
    (⟨3, 1, 1⟩, rep .east),
    (dustB, .redstoneWire ⟨.none, .none, 0, .side, .side⟩),
    (outA, rep .north), (outB, rep .north),
    (lampA, .redstoneLamp ⟨false⟩), (lampB, .redstoneLamp ⟨false⟩)])

/-- The lever is switched on before game tick 1 and off before game tick 21; 40 game ticks. -/
def schedule : Schedule := .first [.use lever .up] 20 ++ .first [.use lever .up] 20

/-- What is observed: the power of the dust `a` and `b`, whether the output repeaters A and B
are on, and the two lamps (the blocks themselves, so that a dark lamp is a lamp in its
place). -/
def observe (l : Level) : Option (ℕ × ℕ × Bool × Bool × Block × Block) := do
  return (← l.dustPower dustA, ← l.dustPower dustB, ← repeaterOn l outA, ← repeaterOn l outB,
    l.blockAt lampA, l.blockAt lampB)

/-- A dark lamp. -/
abbrev dark : Block := .redstoneLamp ⟨false⟩

/-- A lit lamp. -/
abbrev lit : Block := .redstoneLamp ⟨true⟩

checkpoints state := schedule from circuit

/-- The circuit as built is at rest, with everything off. -/
theorem circuit_quiescent :
    circuit.Quiescent ∧ observe circuit = some (0, 0, false, false, dark, dark) := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **On in the order A, B; off in the order B, A.** The state after each of the 40 game
ticks: the lever is on after game ticks 1 to 20. Output A switches on after game tick 4 and
output B after game tick 6; output B switches off after game tick 26 and output A after game
tick 28. At the end the level has its initial blocks and is at rest. -/
theorem abba :
    after observe schedule circuit (List.range' 1 40) =
        [some (0, 0, false, false, dark, dark)] ++
        List.replicate 2 (some (15, 0, false, false, dark, dark)) ++
        List.replicate 2 (some (15, 15, true, false, lit, dark)) ++
        List.replicate 18 (some (15, 15, true, true, lit, lit)) ++
        List.replicate 2 (some (15, 0, true, true, lit, lit)) ++
        List.replicate 2 (some (0, 0, true, false, lit, lit)) ++
        List.replicate 2 (some (0, 0, false, false, lit, lit)) ++
        List.replicate 2 (some (0, 0, false, false, lit, dark)) ++
        List.replicate 9 (some (0, 0, false, false, dark, dark)) ∧
      (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [show List.range' 1 40 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]
    from by decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 40
  rw [state_run]
  circuit_decide

assert_standard_axioms abba

end Redstone.Theorems.Misc.ABBA
