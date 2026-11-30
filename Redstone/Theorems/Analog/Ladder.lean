import Redstone.Theorems.Analog.Common
import Redstone.Theorems.Arithmetic.Cell
-- Not a dependency: this file needs 3.6 GB and the clock 3.8 GB, and this import keeps the two
-- from being checked at the same time.
import Redstone.Theorems.Clock.ComparatorFader

/-!
# The signal-strength ladder: a strength as a thermometer code

Fifteen lamps in a row, of which the first `s` are lit when the signal has the strength `s`:
the display that shows a signal strength, and the first step of every conversion of a strength
to bits. It is a line of fifteen pieces of redstone dust behind a comparator. The comparator
gives the first piece the strength `s`, every further piece has one less, so the `k`-th piece
has power exactly when `k ≤ s`; each piece lies on a stone block with a lamp under it, and a
lamp is lit while the block above it is powered by its dust.

```
side view, x to the right
y =  1:  i1 i2 …  i15 >  d1 d2 …  d15      i: the input line     >: the comparator
y =  0:  #  #  …  #   #  #  #  …  #        d: the ladder         #: stone
y = -1:                  l1 l2 …  l15      l: the fifteen lamps
     x = 1  2  …  15  16 17 18 …  31
```

The lamps are under the stone and not in its place: a lamp that carried the dust would also
light its two neighbours, since a block with powered dust on it powers the lamps beside it.

**The input.** Next to each piece `i_j` of the input line stands a lever (at `z = 1`). The
lever `j` gives the piece `i_j` 15, the line loses one per piece, and the comparator at its end
reads `15 - (15 - j) = j`. So using the lever `j` on the circuit at rest sets the strength `j`,
for every `j` from 1 to 15; with no lever the strength is 0.

What is proved, about the real rules of the model:

* `circuit_quiescent`: the level as built, with all levers off, is at rest; the strength is 0
  and all lamps are dark, for ever (`dark_for_ever`).
* `ladder`: for every strength `s` from 1 to 15, when the lever `s` is used on the circuit at
  rest, then after three game ticks, and after any number of game ticks more, the comparator
  emits `s` and exactly the first `s` lamps are lit.

Each of the fifteen strengths is one evaluation of the whole level. The layout (the row of
levers as the input) is this file's own; the ladder itself, dust over a row of lamps, is the
usual one. Not proved: the ladder built of fifteen comparators with constants at their sides
(`Thermometer.lean` has four such stages), the conversion of a strength to four binary bits,
and what the lamps show while a strength changes (a lamp goes dark four game ticks late).
-/

set_option Elab.async false

namespace Redstone.Theorems.Analog.Ladder

open Redstone.Theorems.Arithmetic (lampStates lamp runSchedule_first_of_quiescent)

/-- The lever that sets the strength `j`: next to the `j`-th piece of the input line. -/
def lever (j : ℕ) : Pos := ⟨j, 1, 1⟩

/-- The comparator between the input line and the ladder. -/
def cmp : Pos := ⟨16, 1, 0⟩

/-- The fifteen lamps, the first first. -/
def lamps : List Pos := (List.range 15).map fun k => ⟨(k : ℤ) + 17, -1, 0⟩

/-- The ladder with all levers off. -/
def circuit : Level :=
  .ofCells (
    ((List.range 31).map fun j => (⟨(j : ℤ) + 1, 0, 0⟩, Block.plain .stone)) ++
    ((List.range 15).map fun j => (⟨(j : ℤ) + 1, 0, 1⟩, Block.plain .stone)) ++
    (lamps.map fun p => (p, lamp false)) ++
    [(⟨1, 1, 0⟩,
      blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=side,west=none]")] ++
    ((List.range 14).map fun j => (⟨(j : ℤ) + 2, 1, 0⟩,
      blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=side,west=side]")) ++
    [(cmp, .comparator ⟨.west, .compare, false⟩)] ++
    ((List.range 15).map fun k => (⟨(k : ℤ) + 17, 1, 0⟩,
      blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]")) ++
    ((List.range 15).map fun j => (lever (j + 1), Block.lever ⟨.floor, .north, false⟩)))

/-- What is observed: the strength the comparator emits, and which of the fifteen lamps are
lit; `none` unless the comparator and all fifteen lamps are in their places, so that a dark
lamp or a strength of 0 is never read off a missing block. -/
def observe (l : Level) : Option (ℕ × List Bool) :=
  match l.blockAt cmp, lampStates l lamps with
  | .comparator _, some lit => some (emitted l cmp, lit)
  | _, _ => none

theorem observe_advance (l : Level) (n : ℕ) : observe (l.advance n) = observe l := rfl

assert_standard_axioms observe_advance

/-- The thermometer code of the strength `s`: the first `s` of fifteen lamps. -/
def thermometer (s : ℕ) : List Bool := (List.range 15).map fun k => decide (k < s)

/-- The lever of the strength 1 is used; three game ticks. -/
def schedule1 : Schedule := .first [.use (lever 1) .up] 3

/-- The lever of the strength 2 is used; three game ticks. -/
def schedule2 : Schedule := .first [.use (lever 2) .up] 3

/-- The lever of the strength 3 is used; three game ticks. -/
def schedule3 : Schedule := .first [.use (lever 3) .up] 3

/-- The lever of the strength 4 is used; three game ticks. -/
def schedule4 : Schedule := .first [.use (lever 4) .up] 3

/-- The lever of the strength 5 is used; three game ticks. -/
def schedule5 : Schedule := .first [.use (lever 5) .up] 3

/-- The lever of the strength 6 is used; three game ticks. -/
def schedule6 : Schedule := .first [.use (lever 6) .up] 3

/-- The lever of the strength 7 is used; three game ticks. -/
def schedule7 : Schedule := .first [.use (lever 7) .up] 3

/-- The lever of the strength 8 is used; three game ticks. -/
def schedule8 : Schedule := .first [.use (lever 8) .up] 3

/-- The lever of the strength 9 is used; three game ticks. -/
def schedule9 : Schedule := .first [.use (lever 9) .up] 3

/-- The lever of the strength 10 is used; three game ticks. -/
def schedule10 : Schedule := .first [.use (lever 10) .up] 3

/-- The lever of the strength 11 is used; three game ticks. -/
def schedule11 : Schedule := .first [.use (lever 11) .up] 3

/-- The lever of the strength 12 is used; three game ticks. -/
def schedule12 : Schedule := .first [.use (lever 12) .up] 3

/-- The lever of the strength 13 is used; three game ticks. -/
def schedule13 : Schedule := .first [.use (lever 13) .up] 3

/-- The lever of the strength 14 is used; three game ticks. -/
def schedule14 : Schedule := .first [.use (lever 14) .up] 3

/-- The lever of the strength 15 is used; three game ticks. -/
def schedule15 : Schedule := .first [.use (lever 15) .up] 3

checkpoints run1 := schedule1 from circuit
checkpoints run2 := schedule2 from circuit
checkpoints run3 := schedule3 from circuit
checkpoints run4 := schedule4 from circuit
checkpoints run5 := schedule5 from circuit
checkpoints run6 := schedule6 from circuit
checkpoints run7 := schedule7 from circuit
checkpoints run8 := schedule8 from circuit
checkpoints run9 := schedule9 from circuit
checkpoints run10 := schedule10 from circuit
checkpoints run11 := schedule11 from circuit
checkpoints run12 := schedule12 from circuit
checkpoints run13 := schedule13 from circuit
checkpoints run14 := schedule14 from circuit
checkpoints run15 := schedule15 from circuit

/-- The circuit as built is at rest; the strength is 0 and all lamps are dark. -/
theorem circuit_quiescent : circuit.Quiescent ∧ observe circuit = some (0, thermometer 0) := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **Strength 0.** With no lever used the comparator emits nothing and all lamps are dark,
for ever. -/
theorem dark_for_ever (n : ℕ) :
    observe (rules.steps n circuit) = some (0, thermometer 0) ∧
      (rules.steps n circuit).overflow = false := by
  rw [rules.steps_of_quiescent circuit_quiescent.1, observe_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms dark_for_ever

/-- What the ladder says about the strength `s`: from game tick 3 on the comparator emits `s`
and the first `s` lamps are lit, and the model has reached no bound. -/
def Shows (s n : ℕ) : Prop :=
  observe (rules.runSchedule (.first [.use (lever s) .up] (3 + n)) circuit) =
      some (s, thermometer s) ∧
    (rules.runSchedule (.first [.use (lever s) .up] (3 + n)) circuit).overflow = false

theorem shows1 (n : ℕ) : Shows 1 n := by
  have h := runSchedule_first_of_quiescent (m := n) (by decide) run1_run (by circuit_decide)
  unfold Shows
  rw [h, observe_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows1

theorem shows2 (n : ℕ) : Shows 2 n := by
  have h := runSchedule_first_of_quiescent (m := n) (by decide) run2_run (by circuit_decide)
  unfold Shows
  rw [h, observe_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows2

theorem shows3 (n : ℕ) : Shows 3 n := by
  have h := runSchedule_first_of_quiescent (m := n) (by decide) run3_run (by circuit_decide)
  unfold Shows
  rw [h, observe_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows3

theorem shows4 (n : ℕ) : Shows 4 n := by
  have h := runSchedule_first_of_quiescent (m := n) (by decide) run4_run (by circuit_decide)
  unfold Shows
  rw [h, observe_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows4

theorem shows5 (n : ℕ) : Shows 5 n := by
  have h := runSchedule_first_of_quiescent (m := n) (by decide) run5_run (by circuit_decide)
  unfold Shows
  rw [h, observe_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows5

theorem shows6 (n : ℕ) : Shows 6 n := by
  have h := runSchedule_first_of_quiescent (m := n) (by decide) run6_run (by circuit_decide)
  unfold Shows
  rw [h, observe_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows6

theorem shows7 (n : ℕ) : Shows 7 n := by
  have h := runSchedule_first_of_quiescent (m := n) (by decide) run7_run (by circuit_decide)
  unfold Shows
  rw [h, observe_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows7

theorem shows8 (n : ℕ) : Shows 8 n := by
  have h := runSchedule_first_of_quiescent (m := n) (by decide) run8_run (by circuit_decide)
  unfold Shows
  rw [h, observe_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows8

theorem shows9 (n : ℕ) : Shows 9 n := by
  have h := runSchedule_first_of_quiescent (m := n) (by decide) run9_run (by circuit_decide)
  unfold Shows
  rw [h, observe_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows9

theorem shows10 (n : ℕ) : Shows 10 n := by
  have h := runSchedule_first_of_quiescent (m := n) (by decide) run10_run (by circuit_decide)
  unfold Shows
  rw [h, observe_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows10

theorem shows11 (n : ℕ) : Shows 11 n := by
  have h := runSchedule_first_of_quiescent (m := n) (by decide) run11_run (by circuit_decide)
  unfold Shows
  rw [h, observe_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows11

theorem shows12 (n : ℕ) : Shows 12 n := by
  have h := runSchedule_first_of_quiescent (m := n) (by decide) run12_run (by circuit_decide)
  unfold Shows
  rw [h, observe_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows12

theorem shows13 (n : ℕ) : Shows 13 n := by
  have h := runSchedule_first_of_quiescent (m := n) (by decide) run13_run (by circuit_decide)
  unfold Shows
  rw [h, observe_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows13

theorem shows14 (n : ℕ) : Shows 14 n := by
  have h := runSchedule_first_of_quiescent (m := n) (by decide) run14_run (by circuit_decide)
  unfold Shows
  rw [h, observe_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows14

theorem shows15 (n : ℕ) : Shows 15 n := by
  have h := runSchedule_first_of_quiescent (m := n) (by decide) run15_run (by circuit_decide)
  unfold Shows
  rw [h, observe_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows15

/-- **The ladder, for every strength from 1 to 15.** When the lever `s` is used on the circuit
at rest, then after three game ticks, and after any number of game ticks more, the comparator
emits the strength `s` and exactly the first `s` of the fifteen lamps are lit. -/
theorem ladder (s : ℕ) (h1 : 1 ≤ s) (h15 : s ≤ 15) (n : ℕ) :
    observe (rules.runSchedule (.first [.use (lever s) .up] (3 + n)) circuit) =
        some (s, thermometer s) ∧
      (rules.runSchedule (.first [.use (lever s) .up] (3 + n)) circuit).overflow = false := by
  interval_cases s
  exacts [shows1 n, shows2 n, shows3 n, shows4 n, shows5 n, shows6 n, shows7 n, shows8 n,
    shows9 n, shows10 n, shows11 n, shows12 n, shows13 n, shows14 n, shows15 n]

assert_standard_axioms ladder

end Redstone.Theorems.Analog.Ladder
