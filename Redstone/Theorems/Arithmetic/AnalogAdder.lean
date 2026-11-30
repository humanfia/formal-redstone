import Redstone.Lemmas.Comparator
import Redstone.Theorems.Analog.Common
import Redstone.Theorems.Pulse.Trace

/-!
# The analog (hexadecimal) adder: `min (a + b) 15` with three comparators

The adder of two signal strengths that redstone builders call the analog or hex adder. Signal
strength cannot be added directly, but it can be subtracted, and `a + b` is `15 - ((15 - a) - b)`
as long as it does not pass 15:

* `C1`, a comparator in subtract mode with a block of redstone behind it, turns the side input
  `a` into `15 - a` (the analog inverter);
* `C2`, in subtract mode directly behind `C1`, takes `b` off: `(15 - a) - b`, never below zero;
* `C3`, in subtract mode with a block of redstone behind it, has `C2` pointing at its side and
  inverts once more: `15 - ((15 - a) - b) = min (a + b) 15`.

So the sum saturates at 15: when `a + b ≥ 15` the middle comparator is off and the output is 15.

```
z = -2:      A                      A, B: the sources of a and b (composter or respawn anchor)
z = -1:      Sa      R3             Sa, Sb: comparators that read them (compare mode), pointing
z =  0:  R1  C1  C2  C3                     at the sides of C1 and C2
z =  1:          Sb                 R1, R3: blocks of redstone
z =  2:          B                  C1, C2: read west, emit east; C3: reads north, emits south
x =     -1   0   1   2              y = 1, on a stone floor
```

`C2` reads `C1` directly: a comparator behind a comparator gets exactly the strength the first
one emits, and a comparator that points at a side is a side input of exactly its output, so no
strength is lost to dust. The layout is this file's own arrangement of the usual design.

**The inputs.** Each input is the block that `Sa` or `Sb` reads, set by the schedule (`.set`):
a composter of level `v` gives `v` for `v` in `0..8` except 7, and a respawn anchor with two
charges gives 7 (a composter of level 7 is not a source of 7 for long: it ripens to 8 twenty
game ticks after it is placed). These are the strengths 0 to 8.

What is proved, about the real rules of the model:

* `circuit_quiescent`: the level as built, with both inputs 0, is at rest and gives 0.
* `adds`: **the table for all 81 pairs `a, b ∈ 0..8`.** One run changes one input at a time,
  walking through the 9 × 9 grid row by row (`pairs`, a boustrophedon); after each change and
  six game ticks (eight when `a` changes) the side comparators read `a` and `b`, the output
  comparator `C3` emits `min (a + b) 15`, all five comparators are in their places, and the
  level is at rest. The sums 15 and 16 (`7 + 8`, `8 + 7`, `8 + 8`) show the saturation.
* `pairs_complete`: every pair `a, b ≤ 8` is in the walk.
* `formula`: what the three comparators compute is `min (a + b) 15` for **all** strengths
  `a, b ≤ 15`, from the closed form of the comparator (`Comparator.output`,
  `Redstone/Lemmas/Comparator.lean`).

Checked on its own (`tools/theorem_times.py measure`), the file takes 44 s of processor time,
29 s of it in the kernel (498 game ticks), and 1.5 GB.

## Not proved here

* **Inputs from 9 to 15 on this level.** No block that `.set` can place gives the strengths 9
  and 13 to a comparator (composters give 0..8, cakes 2..14 in steps of two, respawn anchors
  0, 3, 7, 11, 15); a container could, but it has to be filled with items. For those inputs the
  statement is `formula`, the arithmetic of the three comparators, not a run on the level.
* **Both inputs changing in the same game tick**, and what the output shows while a change is
  on its way (the run looks only at the settled levels).
-/

set_option Elab.async false
set_option maxRecDepth 100000

namespace Redstone.Theorems.Arithmetic.AnalogAdder

open Redstone.Theorems.Analog (floor emitted)
open Redstone.Theorems.Pulse (after)
open Redstone.Component

/-- The inverter of `a`: subtract mode, a block of redstone behind it. -/
def c1 : Pos := ⟨0, 1, 0⟩

/-- `(15 - a) - b`: subtract mode, reads `c1` directly. -/
def c2 : Pos := ⟨1, 1, 0⟩

/-- The output, `15 - c2`: subtract mode, a block of redstone behind it, `c2` at its side. -/
def c3 : Pos := ⟨2, 1, 0⟩

/-- The comparator that reads the source of `a` and points at the side of `c1`. -/
def sa : Pos := ⟨0, 1, -1⟩

/-- The comparator that reads the source of `b` and points at the side of `c2`. -/
def sb : Pos := ⟨1, 1, 1⟩

/-- The source of `a`. -/
def pa : Pos := ⟨0, 1, -2⟩

/-- The source of `b`. -/
def pb : Pos := ⟨1, 1, 2⟩

/-- The block that gives a comparator the strength `v`, for `v ≤ 8`: a composter of level `v`,
or for 7 a respawn anchor with two charges. -/
def source (v : ℕ) : Block :=
  if v = 7 then .respawnAnchor ⟨2⟩ else .composter ⟨⟨v % 9, Nat.mod_lt _ (by decide)⟩⟩

/-- The adder with both inputs 0: `c1` and `c2` emit 15, `c3` nothing. -/
def circuit : Level :=
  .ofCells (floor [-1, 0, 1, 2] [-2, -1, 0, 1, 2] ++
    [(⟨-1, 1, 0⟩, .plain .redstone_block), (⟨2, 1, -1⟩, .plain .redstone_block),
      (c1, .comparator ⟨.west, .subtract, true⟩), (c2, .comparator ⟨.west, .subtract, true⟩),
      (c3, .comparator ⟨.north, .subtract, false⟩), (sa, .comparator ⟨.north, .compare, false⟩),
      (sb, .comparator ⟨.south, .compare, false⟩), (pa, source 0), (pb, source 0)])
    [(c1, .comparator { output := 15 }), (c2, .comparator { output := 15 })]

/-- The 81 pairs `(a, b)`, `a` and `b` from 0 to 8, in the order of the run: `b` goes up for
even `a` and down for odd `a`, so that one input changes at a time. -/
def pairs : List (ℕ × ℕ) :=
  (List.range 9).flatMap fun a =>
    ((if a % 2 = 0 then List.range 9 else (List.range 9).reverse).map fun b => (a, b))

/-- Every pair of strengths up to 8 is in the walk. -/
theorem pairs_complete : ∀ a b : Fin 9, ((a : ℕ), (b : ℕ)) ∈ pairs := by decide

assert_standard_axioms pairs_complete

/-- The change from one pair of the walk to the next: the source of the input that changes is
set, and eight game ticks follow if it is `a`, six if it is `b` (eight for the first change,
the first time the output comparator `C3` reacts). -/
def change : (ℕ × ℕ) → (ℕ × ℕ) → Schedule
  | (a, b), (a', b') =>
    if a = a' then .first [.set pb (source b')] (if (a, b) = (0, 0) then 8 else 6)
    else .first [.set pa (source a')] 8

/-- The whole walk, 498 game ticks. -/
def schedule : Schedule :=
  ((pairs.zip pairs.tail).map fun (p, q) => change p q).flatten

checkpoints state := schedule from circuit

/-- What is read off a level: what `Sa` and `Sb` emit (the inputs `a` and `b`) and what `C3`
emits (the sum). -/
def reading (l : Level) : ℕ × ℕ × ℕ := (emitted l sa, emitted l sb, emitted l c3)

/-- The five comparators are in their places. -/
def inPlace (l : Level) : Bool :=
  [c1, c2, c3, sa, sb].all fun p => match l.blockAt p with
    | .comparator _ => true
    | _ => false

/-- Is the level at rest? -/
def atRest (l : Level) : Bool := decide l.Quiescent

/-- The game ticks after which the pairs of the walk, from the second on, are read. -/
def times : List ℕ :=
  [8, 14, 20, 26, 32, 38, 44, 50, 58, 64, 70, 76, 82, 88, 94, 100, 106, 114, 120, 126, 132, 138,
    144, 150, 156, 162, 170, 176, 182, 188, 194, 200, 206, 212, 218, 226, 232, 238, 244, 250, 256,
    262, 268, 274, 282, 288, 294, 300, 306, 312, 318, 324, 330, 338, 344, 350, 356, 362, 368, 374,
    380, 386, 394, 400, 406, 412, 418, 424, 430, 436, 442, 450, 456, 462, 468, 474, 480, 486, 492,
    498]

/-- The sum the adder should show. -/
def expected (p : ℕ × ℕ) : ℕ × ℕ × ℕ := (p.1, p.2, min (p.1 + p.2) 15)

/-- The level as built is at rest and shows `0 + 0 = 0`. -/
theorem circuit_quiescent :
    circuit.Quiescent ∧ reading circuit = (0, 0, 0) ∧ inPlace circuit = true := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **The table of the adder for all 81 pairs `a, b ∈ 0..8`.** After each change of the walk
the comparators read `a` and `b` and the output is `min (a + b) 15`; all five comparators are
in their places, the level is at rest, and the model has reached no bound. -/
theorem adds :
    after reading schedule circuit times = pairs.tail.map expected ∧
      after inPlace schedule circuit times = List.replicate 80 true ∧
      after atRest schedule circuit times = List.replicate 80 true ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, times, List.map_cons, List.map_nil]
  rw [state_run_8, state_run_14, state_run_20, state_run_26, state_run_32, state_run_38,
    state_run_44, state_run_50, state_run_58, state_run_64, state_run_70, state_run_76,
    state_run_82, state_run_88, state_run_94, state_run_100, state_run_106, state_run_114,
    state_run_120, state_run_126, state_run_132, state_run_138, state_run_144, state_run_150,
    state_run_156, state_run_162, state_run_170, state_run_176, state_run_182, state_run_188,
    state_run_194, state_run_200, state_run_206, state_run_212, state_run_218, state_run_226,
    state_run_232, state_run_238, state_run_244, state_run_250, state_run_256, state_run_262,
    state_run_268, state_run_274, state_run_282, state_run_288, state_run_294, state_run_300,
    state_run_306, state_run_312, state_run_318, state_run_324, state_run_330, state_run_338,
    state_run_344, state_run_350, state_run_356, state_run_362, state_run_368, state_run_374,
    state_run_380, state_run_386, state_run_394, state_run_400, state_run_406, state_run_412,
    state_run_418, state_run_424, state_run_430, state_run_436, state_run_442, state_run_450,
    state_run_456, state_run_462, state_run_468, state_run_474, state_run_480, state_run_486,
    state_run_492, state_run_498, state_run]
  circuit_decide

assert_standard_axioms adds

/-- **For ever.** The level after the walk, `8 + 8`, stays at rest with the output 15. -/
theorem saturated_for_ever (n : ℕ) :
    reading (rules.steps n (rules.runSchedule schedule circuit)) = (8, 8, 15) ∧
      (rules.steps n (rules.runSchedule schedule circuit)).overflow = false := by
  rw [state_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [reading, Redstone.Theorems.Analog.emitted_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms saturated_for_ever

/-- **The formula for all strengths.** Three comparators in subtract mode, the first and the
last with 15 at the back, compute `min (a + b) 15` from the side inputs `a` and `b`, for all
`a, b ≤ 15`. -/
theorem formula (a b : ℕ) (ha : a ≤ 15) (hb : b ≤ 15) :
    Comparator.output .subtract 15 (Comparator.output .subtract
      (Comparator.output .subtract 15 a) b) = min (a + b) 15 := by
  simp only [Comparator.output_subtract]
  omega

assert_standard_axioms formula

end Redstone.Theorems.Arithmetic.AnalogAdder
