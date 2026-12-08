import Redstone.Props.Theorems.Memory.Observe
import Redstone.Props.Theorems.Pulse.Trace

/-!
# A three-stage shift register of repeater latches

Three edge-triggered D flip-flops (`DFlipFlop.lean`) in a row, each taking the output of the
one before as its data, all on one clock. Every rising edge of the clock moves the bits one
stage on: `Q1 := D`, `Q2 := Q1`, `Q3 := Q2`.

Each flip-flop is two repeaters in a row, a *master* that is locked while the clock is high and
a *slave* that is locked while it is low, each locked by a repeater that points at its side.
The six repeaters of the data path stand in one line and read each other directly. Each stage
has a stone block `C` that feeds the lock repeater of its master, and a torch on the east side
of `C` that feeds the lock repeater of its slave with the inverted clock, as in
`DFlipFlop.lean`. The clock lever is on a stone block `P1`, and a chain of repeaters carries
the clock on to `P3` and `P5`; a repeater in front of each `P` powers its `C`. There is no
redstone dust in the circuit.

```
y = 1, seen from above, x to the right (the clock lever is on top of P1):

z = -4:     P1 >  P3 >  P5             P: stone; >: repeaters of the clock, pointing east
z = -3:     v     v     v              v: repeaters pointing south, into the C below
z = -2:     C  t  C  t  C  t           C: stone; t: wall torches on the east side of each C
z = -1:     v  v  v  v  v  v           the lock repeaters, pointing south
z =  0:  D  M1 S1 M2 S2 M3 S3 L        D: the data lever; M, S: the latches, pointing east;
   x = 0  1  2  3  4  5  6  7          L: a lamp that shows Q3
```

All repeaters have the least delay. The clock reaches each stage two game ticks after the one
before it, so the stages switch one after the other, the first first: the slaves of a rising
edge given before game tick `k` switch in the game ticks `k + 7`, `k + 9` and `k + 11`.

A rising edge locks the master of a stage before it opens the slave (lock repeater, against
torch and lock repeater), so the slave takes what its master held at the edge. The next stage
gets the clock two game ticks later, and has locked its master before the slave in front of it
changes: no bit moves two stages in one edge. A falling edge opens the masters and locks the
slaves; the slaves' own ticks come too late to pass the lock. That the row of flip-flops shifts
at all is checked here, not assumed.

What is proved, about the real rules of the model (`Q1`, `Q2`, `Q3` are the `powered`
properties of the slaves):

* `circuit_quiescent`: the level as built, clock low, `D = 0`, all stages 0, is at rest.
* `shifts`: **the state after every clock pulse.** The run feeds `D = 1, 0, 1, 1, 1, 0` into six
  pulses; after each pulse the stages hold `100`, `010`, `101`, `110`, `111`, `011`, the level is
  at rest, the lamp shows `Q3`, and the model has reached no bound.
* `rising_edge`: in each of the six pulses the stages hold the old state six game ticks after
  the game tick of the lever, and the new one eleven game ticks after it.
* `falling_edge`: a falling edge shifts nothing: the state is the same just before each falling
  edge, six game ticks after it and at the end of the pulse, and for the first pulse in every
  game tick of its low half.
* `holds_for_ever`: after the run the register keeps `011` for ever.

The level is loaded raw, in the state the circuit itself returns to with the clock low.

Carrying the clock on a line of redstone dust with three branches instead, a layout of the
same size, made the file take about twenty minutes to build (twelve edges, each switching nine
pieces of dust), against about a minute with the chain of repeaters.

Checked on its own (`tools/theorem_times.py measure`), the file takes 54 s of processor time,
41 s of it in the kernel, and 1.5 GB.

## Not proved here

* More stages, and every sequence of bits: the run feeds one sequence of six bits. Each edge
  is the same local event in each stage, but there is no frame rule to compose them
  (`Redstone/Props/Proof/README.md`).
* A pulse that is shorter than the latches: each half of the clock here lasts twelve game
  ticks, which the last stage needs (its slave locks eleven game ticks after a falling edge).
* The state in between, while the stages switch one after the other.
-/

set_option Elab.async false

namespace Redstone.Theorems.Memory.ShiftRegister

open Redstone.Theorems.Pulse (after)

/-- The data lever. -/
def dataLever : Pos := ⟨0, 1, 0⟩

/-- The clock lever. -/
def clockLever : Pos := ⟨1, 2, -4⟩

/-- The slave of the stage `i` (0, 1, 2): its `powered` property is `Q(i+1)`. -/
def slave (i : ℕ) : Pos := ⟨2 * (i : ℤ) + 2, 1, 0⟩

/-- The lamp that shows `Q3`. -/
def lamp : Pos := ⟨7, 1, 0⟩

/-- A repeater with the least delay. -/
def repeater (f : HorizontalDirection) (locked powered : Bool) : Block :=
  .repeater { delay := ⟨1, by decide, by decide⟩, facing := f, locked, powered }

/-- The shift register with the clock low, `D = 0` and every stage 0. -/
def circuit : Level :=
  .ofCells (
    ((List.range 8).flatMap fun x => (List.range 5).map fun z =>
      (⟨(x : ℤ), 0, (z : ℤ) - 4⟩, Block.plain .stone)) ++
    [(⟨1, 1, -4⟩, .plain .stone), (⟨3, 1, -4⟩, .plain .stone), (⟨5, 1, -4⟩, .plain .stone),
      (clockLever, .lever ⟨.floor, .north, false⟩),
      (⟨2, 1, -4⟩, repeater .west false false), (⟨4, 1, -4⟩, repeater .west false false),
      (⟨1, 1, -3⟩, repeater .north false false), (⟨3, 1, -3⟩, repeater .north false false),
      (⟨5, 1, -3⟩, repeater .north false false),
      (⟨1, 1, -2⟩, .plain .stone), (⟨3, 1, -2⟩, .plain .stone), (⟨5, 1, -2⟩, .plain .stone),
      (⟨2, 1, -2⟩, .redstoneWallTorch ⟨.east, true⟩),
      (⟨4, 1, -2⟩, .redstoneWallTorch ⟨.east, true⟩),
      (⟨6, 1, -2⟩, .redstoneWallTorch ⟨.east, true⟩),
      (dataLever, .lever ⟨.floor, .north, false⟩), (lamp, .redstoneLamp ⟨false⟩)] ++
    -- the lock repeaters: those of the slaves are powered by the torches
    ((List.range 6).map fun x => (⟨(x : ℤ) + 1, 1, -1⟩, repeater .north false (x % 2 == 1))) ++
    -- the latches: the slaves are locked
    ((List.range 6).map fun x => (⟨(x : ℤ) + 1, 1, 0⟩, repeater .west (x % 2 == 1) false)))

/-- The clock lever is used twice, twelve game ticks apart: one pulse, 24 game ticks. -/
def pulse : Schedule := .first [.use clockLever .up] 12 ++ .first [.use clockLever .up] 12

/-- The data lever is used; ten game ticks. -/
def flipData : Schedule := .first [.use dataLever .up] 10

/-- `D := 1`, pulse; `D := 0`, pulse; `D := 1`, pulse, pulse, pulse; `D := 0`, pulse. 184 game
ticks; the rising edges are applied before the game ticks 11, 45, 79, 103, 127 and 161, the
falling edges twelve game ticks later. -/
def schedule : Schedule :=
  flipData ++ pulse ++ flipData ++ pulse ++ flipData ++ pulse ++ pulse ++ pulse ++ flipData ++ pulse

checkpoints state := schedule from circuit

/-- The three stages `Q1`, `Q2`, `Q3`, each `none` if its slave is not in its place. -/
def stages (l : Level) : List (Option Bool) :=
  [0, 1, 2].map fun i => (repeaterAt? l (slave i)).map (·.1)

/-- The stages as they should be. -/
def bits (q1 q2 q3 : Bool) : List (Option Bool) := [some q1, some q2, some q3]

/-- Is the level at rest? -/
def atRest (l : Level) : Bool := decide l.Quiescent

/-- The circuit as built is at rest with every stage 0. -/
theorem circuit_quiescent :
    circuit.Quiescent ∧ stages circuit = bits false false false ∧
      leverAt? circuit dataLever = some false ∧ leverAt? circuit clockLever = some false := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **The state after every pulse.** Six pulses with `D` = 1, 0, 1, 1, 1, 0 leave the stages
at `100`, `010`, `101`, `110`, `111`, `011`; each time the level is at rest, and the lamp shows
`Q3`. -/
theorem shifts :
    after stages schedule circuit [34, 68, 102, 126, 150, 184] =
        [bits true false false, bits false true false, bits true false true,
          bits true true false, bits true true true, bits false true true] ∧
      after atRest schedule circuit [34, 68, 102, 126, 150, 184] = List.replicate 6 true ∧
      after (fun l => lampAt? l lamp) schedule circuit [34, 68, 102, 126, 150, 184] =
        [some false, some false, some true, some false, some true, some true] ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw [state_run_34, state_run_68, state_run_102, state_run_126, state_run_150, state_run_184,
    state_run]
  circuit_decide

assert_standard_axioms shifts

/-- **The rising edge.** For each pulse the lever is used before game tick `k` (11, 45, 79, 103,
127, 161): after game tick `k + 6` the stages still hold the old state, after game tick
`k + 11` they hold the new one. -/
theorem rising_edge :
    after stages schedule circuit [17, 22, 51, 56, 85, 90, 109, 114, 133, 138, 167, 172] =
      [bits false false false, bits true false false,
        bits true false false, bits false true false,
        bits false true false, bits true false true,
        bits true false true, bits true true false,
        bits true true false, bits true true true,
        bits true true true, bits false true true] := by
  simp only [after, List.map_cons, List.map_nil]
  rw [state_run_17, state_run_22, state_run_51, state_run_56, state_run_85, state_run_90,
    state_run_109, state_run_114, state_run_133, state_run_138, state_run_167, state_run_172]
  circuit_decide

assert_standard_axioms rising_edge

/-- **The falling edge shifts nothing.** The falling edges are applied before the game ticks 23,
57, 91, 115, 139 and 173. The stages are the same just before each of them, six game ticks
after it and at the end of the pulse, and in every game tick of the low half of the first
pulse. -/
theorem falling_edge :
    after stages schedule circuit [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] =
        List.replicate 13 (bits true false false) ∧
      after stages schedule circuit [56, 62, 68] = List.replicate 3 (bits false true false) ∧
      after stages schedule circuit [90, 96, 102] = List.replicate 3 (bits true false true) ∧
      after stages schedule circuit [114, 120, 126] = List.replicate 3 (bits true true false) ∧
      after stages schedule circuit [138, 144, 150] = List.replicate 3 (bits true true true) ∧
      after stages schedule circuit [172, 178, 184] = List.replicate 3 (bits false true true) := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 22 34
  rw [state_run_56, state_run_62, state_run_68, state_run_90, state_run_96, state_run_102,
    state_run_114, state_run_120, state_run_126, state_run_138, state_run_144, state_run_150,
    state_run_172, state_run_178, state_run_184]
  circuit_decide

assert_standard_axioms falling_edge

/-- **For ever.** After the run the register holds `011` and nothing changes any more. -/
theorem holds_for_ever (n : ℕ) :
    stages (rules.steps n (rules.runSchedule schedule circuit)) = bits false true true ∧
      (rules.steps n (rules.runSchedule schedule circuit)).overflow = false := by
  rw [state_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [stages, repeaterAt?, Level.blockAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms holds_for_ever

end Redstone.Theorems.Memory.ShiftRegister
