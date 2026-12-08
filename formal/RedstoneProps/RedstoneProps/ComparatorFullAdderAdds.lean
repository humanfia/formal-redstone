import RedstoneProps.ComparatorOutputIsClosedForm
import RedstoneProps.ComparatorDelayIsTwoTicks.Common
import RedstoneProps.RepeaterLatchFollowsAndHolds.Observe
import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# A full adder of comparators: count the inputs, then split the count into two bits

The full adder of the torch cells (`FullAdder.lean`) is made of NOR gates. This one is made of
comparators in subtract mode and works with signal strength: it counts how many of its three
inputs are on, as a strength `n` from 0 to 3, and reads the two bits of `n` off it, the sum
`n mod 2` and the carry `n / 2`.

* **Weights.** Each input is a lever on top of a stone block. A comparator `X` reads that block
  (15 or 0) and has a whole cake (14) at its side, through a comparator `K` that reads the cake:
  `X = 15 - 14 = 1` while the lever is on, 0 while it is off.
* **Count.** `T1`, `T2`, `T3` are subtract comparators in a row, each reading the one before
  directly; `T1` has 15 behind it, and the three `X` point at their sides. So `T3` emits
  `15 - n`. A piece of dust `D` takes that to the side of `I`, a subtract comparator with a block
  of redstone behind it, which emits `15 - (15 - n) = n` into the dust `Q`.
* **Two bits.** `t` reads a composter of level 4 with `Q` at its side: `4 - n`. `W` reads a
  composter of level 2 in compare mode with `t` at its side: it emits 2 exactly when
  `4 - n ≤ 2`, that is when `n ≥ 2` (**the carry**). `F` reads `Q` with `W` at its side:
  `n - 2·carry`, which is **the sum**, and a lamp in front of it shows it.

```
y = 1, seen from above (x to the right, z down):

        x = -2  -1   0   1   2   3   4   5   6
z = -2:              A   B                          A, B, C: stone with the levers on top
z = -1:     ck  KA   XA  XB  KB  ck  R              ck: cakes, K: comparators that read them
z =  0:         S    T1  T2  T3  D   I   c4         S: stone with a lit torch under it (15)
z =  1:              ck  KC  XC      Q   t          R: block of redstone, D, Q: dust
z =  2:                      C       F   W   c2     c4, c2: composters of level 4 and 2
z =  3:                              L              L: the lamp of the sum
```

`T1`, `T2`, `T3` read west and emit east; `XA`, `XB` read north, `XC` south; `I` and `t` read
north; `W` reads east; `F` reads north and emits into the lamp. Behind `T1` is a stone block
powered by a redstone torch below it, not a block of redstone, because a block of redstone
there would be a side input of `KA`.

This is the analog way of adding, with the comparators of the analog adder
(`AnalogAdder.lean`: `15 - (15 - a) - b`) and one stage of the strength-to-binary encoder
(`formal/RedstoneProps/RedstoneProps/SignalStrengthEncodesToFourBits.lean`). Builders call several
compact full adders made of comparators "comparator full adders", most of them XOR gates of two
subtracting comparators; this layout is this file's own and is not claimed to be any one of them.

What is proved, about the real rules of the model:

* `circuit_quiescent`: the level as built, all levers off, is at rest, the sum lamp is dark and
  the carry comparator off.
* `table`: **the truth table, all eight rows.** One run switches one lever at a time, in the
  order of a Gray code (`rows`: 000, 100, 110, 010, 011, 111, 101, 001, 000); twenty game ticks
  after each switch the lamp shows `a xor b xor c`, the comparator `W` is on exactly when at
  least two inputs are on, `I` emits the count, every component is in its place and the level
  is at rest. `rows_complete`: every row of the table is in the run.
* `settles`: one switch followed game tick by game tick (`b` on, with `a` on: the carry comes
  in): the lamp of the sum goes dark after game tick 18 of the twenty, and no comparator
  changes in the last two. The other switches are only read after their twenty game ticks.
* `rests_for_ever`: after the run, back at 000, the level stays as it is for ever.

Checked on its own, the file takes 29 s of processor time,
17 s of it in the kernel (160 game ticks), and 1.5 GB.

## Not proved here

* Two levers in the same game tick, and a switch before the circuit has come to rest.
* What the outputs show while a change is on its way, except for the one switch of
  `settles`: the run is read at its settled levels. (A lamp goes dark four game ticks after
  its signal, so the sum lamp lags the comparator `F` on the way down.)
-/

set_option Elab.async false
-- The statements are conjunctions of comparisons of tuples; finding their `Decidable`
-- instance takes more steps than the default allows.
set_option synthInstance.maxSize 4096

namespace Redstone.Theorems.Arithmetic.ComparatorFullAdder

open Redstone.Theorems.Analog (floor emitted)
open Redstone.Theorems.Memory (leverAt? lampAt? comparatorAt?)
open Redstone.Theorems.Pulse (after)

/-- A comparator. -/
def cmp (f : HorizontalDirection) (m : ComparatorMode) (on : Bool := false) : Block :=
  .comparator ⟨f, m, on⟩

/-- The lever of the input `a`. -/
def leverA : Pos := ⟨0, 2, -2⟩

/-- The lever of the input `b`. -/
def leverB : Pos := ⟨1, 2, -2⟩

/-- The lever of the input `c` (the carry in). -/
def leverC : Pos := ⟨2, 2, 2⟩

/-- `I`: the count `n`. -/
def count : Pos := ⟨4, 1, 0⟩

/-- `W`: on exactly when the carry out is 1. -/
def carry : Pos := ⟨5, 1, 2⟩

/-- `F`: emits the sum. -/
def sum : Pos := ⟨4, 1, 2⟩

/-- The lamp of the sum. -/
def sumLamp : Pos := ⟨4, 1, 3⟩

/-- The comparators of the circuit. -/
def comparators : List Pos :=
  [⟨0, 1, 0⟩, ⟨1, 1, 0⟩, ⟨2, 1, 0⟩, ⟨0, 1, -1⟩, ⟨1, 1, -1⟩, ⟨2, 1, 1⟩, ⟨-1, 1, -1⟩,
    ⟨2, 1, -1⟩, ⟨1, 1, 1⟩, count, ⟨5, 1, 1⟩, carry, sum]

/-- The full adder with all three levers off. -/
def circuit : Level :=
  .ofCells (floor [-2, -1, 0, 1, 2, 3, 4, 5, 6] [-2, -1, 0, 1, 2, 3] ++ [
      -- the constant 15 behind `T1`: stone over a lit torch
      (⟨-1, -1, 0⟩, .plain .stone), (⟨-1, 0, 0⟩, .redstoneTorch ⟨true⟩),
      (⟨-1, 1, 0⟩, .plain .stone),
      -- the chain `T1`, `T2`, `T3`
      (⟨0, 1, 0⟩, cmp .west .subtract true), (⟨1, 1, 0⟩, cmp .west .subtract true),
      (⟨2, 1, 0⟩, cmp .west .subtract true),
      -- the input `a`: block, lever, weight `XA`, cake and `KA`
      (⟨0, 1, -2⟩, .plain .stone), (leverA, .lever ⟨.floor, .north, false⟩),
      (⟨0, 1, -1⟩, cmp .north .subtract), (⟨-1, 1, -1⟩, cmp .west .compare true),
      (⟨-2, 1, -1⟩, .cake ⟨0⟩),
      -- the input `b`
      (⟨1, 1, -2⟩, .plain .stone), (leverB, .lever ⟨.floor, .north, false⟩),
      (⟨1, 1, -1⟩, cmp .north .subtract), (⟨2, 1, -1⟩, cmp .east .compare true),
      (⟨3, 1, -1⟩, .cake ⟨0⟩)] ++ [
      -- the input `c`
      (⟨2, 1, 2⟩, .plain .stone), (leverC, .lever ⟨.floor, .north, false⟩),
      (⟨2, 1, 1⟩, cmp .south .subtract), (⟨1, 1, 1⟩, cmp .west .compare true),
      (⟨0, 1, 1⟩, .cake ⟨0⟩),
      -- `D`, `I` with its block of redstone, `Q`
      (⟨3, 1, 0⟩,
        blk% "minecraft:redstone_wire[east=side,north=none,power=15,south=none,west=side]"),
      (count, cmp .north .subtract), (⟨4, 1, -1⟩, .plain .redstone_block),
      (⟨4, 1, 1⟩,
        blk% "minecraft:redstone_wire[east=side,north=side,power=0,south=side,west=none]"),
      -- the two bits
      (⟨5, 1, 1⟩, cmp .north .subtract true), (⟨5, 1, 0⟩, .composter ⟨4⟩),
      (carry, cmp .east .compare), (⟨6, 1, 2⟩, .composter ⟨2⟩),
      (sum, cmp .north .subtract), (sumLamp, .redstoneLamp ⟨false⟩)])
    [(⟨0, 1, 0⟩, .comparator { output := 15 }), (⟨1, 1, 0⟩, .comparator { output := 15 }),
      (⟨2, 1, 0⟩, .comparator { output := 15 }), (⟨-1, 1, -1⟩, .comparator { output := 14 }),
      (⟨2, 1, -1⟩, .comparator { output := 14 }), (⟨1, 1, 1⟩, .comparator { output := 14 }),
      (⟨5, 1, 1⟩, .comparator { output := 4 })]

/-- The lever is used; twenty game ticks. -/
def use (p : Pos) : Schedule := .first [.use p .up] 20

/-- The levers `a`, `b`, `a`, `c`, `a`, `b`, `a`, `c`, twenty game ticks apart: the rows of
`rows` in turn. -/
def schedule : Schedule :=
  use leverA ++ use leverB ++ use leverA ++ use leverC ++ use leverA ++ use leverB ++
    use leverA ++ use leverC

checkpoints state := schedule from circuit

/-- The rows `(a, b, c)` reached after each switch, in the order of the run. -/
def rows : List (Bool × Bool × Bool) :=
  [(true, false, false), (true, true, false), (false, true, false), (false, true, true),
    (true, true, true), (true, false, true), (false, false, true), (false, false, false)]

/-- Every row of the truth table is reached. -/
theorem rows_complete (a b c : Bool) : (a, b, c) ∈ rows := by
  cases a <;> cases b <;> cases c <;> decide

assert_standard_axioms rows_complete

/-- What a full adder gives for a row: the three inputs, the sum `a xor b xor c`, the carry
(at least two inputs on), and the count. -/
def adder (r : Bool × Bool × Bool) : Option Bool × Option Bool × Option Bool × Option Bool ×
    Option Bool × Option ℕ :=
  let (a, b, c) := r
  (some a, some b, some c, some (xor a (xor b c)),
    some ((a && b) || (c && (a || b))), some (a.toNat + b.toNat + c.toNat))

/-- What is read off a level: the three levers, the sum lamp, whether `W` (the carry) is on,
and the count that `I` emits. -/
def reading (l : Level) : Option Bool × Option Bool × Option Bool × Option Bool ×
    Option Bool × Option ℕ :=
  (leverAt? l leverA, leverAt? l leverB, leverAt? l leverC, lampAt? l sumLamp,
    comparatorAt? l carry, emitted l count)

/-- All thirteen comparators are in their places. -/
def inPlace (l : Level) : Bool :=
  comparators.all fun p => (comparatorAt? l p).isSome

/-- Is the level at rest? -/
def atRest (l : Level) : Bool := decide l.Quiescent

/-- The level as built is at rest: all inputs off, the lamp dark, `W` off. -/
theorem circuit_quiescent :
    circuit.Quiescent ∧ reading circuit = adder (false, false, false) ∧
      inPlace circuit = true := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **The truth table.** Twenty game ticks after each switch of the run, the levers are in the
state of the row, the lamp shows the sum, `W` is on exactly for a carry, `I` emits the count,
every comparator is in its place and the level is at rest; the model has reached no bound. -/
theorem table :
    after reading schedule circuit [20, 40, 60, 80, 100, 120, 140, 160] = rows.map adder ∧
      after inPlace schedule circuit [20, 40, 60, 80, 100, 120, 140, 160] =
        List.replicate 8 true ∧
      after atRest schedule circuit [20, 40, 60, 80, 100, 120, 140, 160] =
        List.replicate 8 true ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw [state_run_20, state_run_40, state_run_60, state_run_80, state_run_100, state_run_120,
    state_run_140, state_run_160, state_run]
  circuit_decide

assert_standard_axioms table

/-- **One switch, game tick by game tick.** `b` is switched on before game tick 21, with `a` on:
the count goes from 1 to 2 and the carry comes in. The lamp of the sum is still lit after game
tick 37 and dark after game tick 38; the comparators after game tick 38 are those after game
tick 40. -/
theorem settles :
    lampAt? (rules.runSchedule (schedule.take 37) circuit) sumLamp = some true ∧
      lampAt? (rules.runSchedule (schedule.take 38) circuit) sumLamp = some false ∧
      (rules.runSchedule (schedule.take 38) circuit).blocksAt comparators =
        (rules.runSchedule (schedule.take 40) circuit).blocksAt comparators := by
  rw [state_run_37, state_run_38, state_run_40]
  circuit_decide

assert_standard_axioms settles

/-- **Back at rest for ever.** After the run, with all levers off again, the level stays as it
is: no lamp, no carry, the count 0. -/
theorem rests_for_ever (n : ℕ) :
    reading (rules.steps n (rules.runSchedule schedule circuit)) =
        adder (false, false, false) ∧
      (rules.steps n (rules.runSchedule schedule circuit)).overflow = false := by
  rw [state_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [reading, leverAt?, lampAt?, comparatorAt?, Level.blockAt_advance,
    Redstone.Theorems.Analog.emitted_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms rests_for_ever

end Redstone.Theorems.Arithmetic.ComparatorFullAdder
