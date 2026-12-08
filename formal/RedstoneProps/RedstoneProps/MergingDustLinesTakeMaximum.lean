import RedstoneProps.ComparatorDelayIsTwoTicks.Common
import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# The analog maximum of two lines of dust that merge

`Max.lean` has the maximum of two comparator outputs in one piece of dust. Here two *lines* of
dust meet: each comes from a comparator that reads a cake, they have different lengths, and
from the piece where they meet a third line leads away.

```
y = 1, seen from above, x to the right, on a stone floor
z = 0:  A  >  a1 a2 J  b1 <  B      A, B: two cakes     >, <: the comparators that read them
z = 1:              s               a1, a2: the line from A      b1: the line from B
z = 2:              o               J: where they meet      s, o: the line that leads away
    x = -4 … 3
```

Dust loses one for every piece. The piece `a1` has the strength `a` of the first comparator,
`b1` the strength `b` of the second, so the two lines arrive at `J` with `a - 2` and `b - 1`,
and `J` takes the stronger:

  `J = max (a - 2) (b - 1)`,   `o = J - 2`.

The weaker line does not add anything, and it is itself fed back from `J`: with `a = 14` and
`b = 10` the piece `b1` shows 11, one less than `J`, not 10.

A comparator reads `14 - 2 * bites` from a cake. The cakes are eaten in the order B, B, A, A,
A, B, B, A, four game ticks apart, so that now the one line and now the other is the stronger
at `J`.

What is proved, about the real rules of the model:

* `circuit_quiescent`: the level as built, with two whole cakes, is at rest: the strengths are
  14 and 14, `J` has 13 and `o` has 11.
* `table`: four game ticks after each of the eight bites, the two strengths and the powers of
  `J` and `o`; the level is at rest each time.
* `is_max`: in the level as built and in every row of the table, `J = max (a - 2) (b - 1)` and
  `o = J - 2`; the line from A is the stronger in four of the nine rows and the line from B in
  five.
* `fed_back`: after the second bite, with `a = 14` and `b = 10`, the piece `b1` next to the
  weaker comparator has 11.

The statement about one piece of dust for all strengths (the power of a piece of dust is the
strongest signal it is given and one less than the strongest neighbouring dust) is
`formal/RedstoneProps/RedstoneProps/DustPowersOnlyWhereConnected.lean`; here it is seen on lines,
for nine pairs of even strengths. Not proved: odd strengths and 15 at the sources (they are cakes),
and lines of other lengths.

The level is loaded raw, with the block entities of the comparators as the model leaves them
when the circuit is built block by block and the cakes are placed last.
-/

set_option Elab.async false

namespace Redstone.Theorems.Analog.MaxLines

open Redstone.Theorems.Pulse

/-- The first cake. -/
def cakeA : Pos := ⟨-4, 1, 0⟩

/-- The comparator that reads the first cake. -/
def cmpA : Pos := ⟨-3, 1, 0⟩

/-- The second cake. -/
def cakeB : Pos := ⟨3, 1, 0⟩

/-- The comparator that reads the second cake. -/
def cmpB : Pos := ⟨2, 1, 0⟩

/-- The piece of dust where the two lines meet. -/
def join : Pos := ⟨0, 1, 0⟩

/-- The piece of dust next to the second comparator. -/
def b1 : Pos := ⟨1, 1, 0⟩

/-- The end of the line that leads away: the output. -/
def out : Pos := ⟨0, 1, 2⟩

/-- Two whole cakes, two comparators, and the three lines of dust. -/
def circuit : Level :=
  .ofCells (floor [-4, -3, -2, -1, 0, 1, 2, 3] [0] ++ floor [0] [1, 2] ++ [
    (cakeA, blk% "minecraft:cake[bites=0]"),
    (cmpA, blk% "minecraft:comparator[facing=west,mode=compare,powered=true]"),
    (⟨-2, 1, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=14,south=none,west=side]"),
    (⟨-1, 1, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=13,south=none,west=side]"),
    (join, blk% "minecraft:redstone_wire[east=side,north=none,power=13,south=side,west=side]"),
    (b1, blk% "minecraft:redstone_wire[east=side,north=none,power=14,south=none,west=side]"),
    (cmpB, blk% "minecraft:comparator[facing=east,mode=compare,powered=true]"),
    (cakeB, blk% "minecraft:cake[bites=0]"),
    (⟨0, 1, 1⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=12,south=side,west=none]"),
    (out, blk% "minecraft:redstone_wire[east=none,north=side,power=11,south=side,west=none]")])
  [
    (cmpA, .comparator { output := 14 }),
    (cmpB, .comparator { output := 14 })]

/-- What is observed: the strengths `a` and `b` of the two comparators, and the powers of the
dust at `join` and at `out`. -/
def observe (l : Level) : Option (ℕ × ℕ × ℕ × ℕ) := do
  return (← emitted l cmpA, ← emitted l cmpB, ← l.dustPower join, ← l.dustPower out)

/-- Is the level at rest? -/
def atRest (l : Level) : Bool := decide l.Quiescent

/-- One bite of the first cake and four game ticks. -/
def biteA : Schedule := .first [.use cakeA .up] 4

/-- One bite of the second cake and four game ticks. -/
def biteB : Schedule := .first [.use cakeB .up] 4

/-- Eight bites, four game ticks apart; 32 game ticks. -/
def schedule : Schedule := biteB ++ biteB ++ biteA ++ biteA ++ biteA ++ biteB ++ biteB ++ biteA

checkpoints state := schedule from circuit

/-- The level as built is at rest: both strengths are 14, the dust where the lines meet has 13
and the output 11. -/
theorem circuit_quiescent : circuit.Quiescent ∧ observe circuit = some (14, 14, 13, 11) := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- The rows of the table: `(a, b, J, o)` four game ticks after each bite. -/
def rows : List (ℕ × ℕ × ℕ × ℕ) :=
  [(14, 12, 12, 10), (14, 10, 12, 10), (12, 10, 10, 8), (10, 10, 9, 7), (8, 10, 9, 7),
    (8, 8, 7, 5), (8, 6, 6, 4), (6, 6, 5, 3)]

/-- **The table.** The two strengths and the powers of the dust at `join` and at `out`, four
game ticks after each of the eight bites; the level is at rest each time. -/
theorem table :
    after observe schedule circuit [4, 8, 12, 16, 20, 24, 28, 32] = rows.map some ∧
      after atRest schedule circuit [4, 8, 12, 16, 20, 24, 28, 32] = List.replicate 8 true ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw [state_run_4, state_run_8, state_run_12, state_run_16, state_run_20, state_run_24,
    state_run_28, state_run_32, state_run]
  circuit_decide

assert_standard_axioms table

/-- **The dust where the lines meet has the maximum of what arrives.** In the level as built
and in every row of the table, `J = max (a - 2) (b - 1)` and `o = J - 2`. The line from A is
the stronger in four of the nine rows, the line from B in five. -/
theorem is_max :
    ((14, 14, 13, 11) :: rows).all
        (fun t => t.2.2.1 == max (t.1 - 2) (t.2.1 - 1) && t.2.2.2 == t.2.2.1 - 2) = true ∧
      (((14, 14, 13, 11) :: rows).filter fun t => decide (t.2.1 - 1 < t.1 - 2)).length = 4 ∧
      (((14, 14, 13, 11) :: rows).filter fun t => decide (t.1 - 2 < t.2.1 - 1)).length = 5 := by
  decide

assert_standard_axioms is_max

/-- **The weaker line is fed back.** After the second bite the strengths are 14 and 10, and
the piece of dust next to the weaker comparator has 11: one less than the dust where the lines
meet, not the 10 of its own comparator. -/
theorem fed_back :
    observe (rules.runSchedule (schedule.take 8) circuit) = some (14, 10, 12, 10) ∧
      (rules.runSchedule (schedule.take 8) circuit).dustPower b1 = some 11 := by
  rw [state_run_8]
  circuit_decide

assert_standard_axioms fed_back

end Redstone.Theorems.Analog.MaxLines
