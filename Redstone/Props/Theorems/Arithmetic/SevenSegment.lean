import Redstone.Props.Theorems.Arithmetic.Cell

/-!
# Binary to seven segments, for a 2-bit input

Two levers spell a number from 0 to 3 in binary (`b0` is worth 1, `b1` is worth 2), and seven
lamps are the seven segments of a display that shows that digit. The segments have their usual
names: `a` top, `b` upper right, `c` lower right, `d` bottom, `e` lower left, `f` upper left,
`g` middle.

| digit | `b1 b0` | lit segments |
|---|---|---|
| 0 | 0 0 | `a b c d e f` |
| 1 | 0 1 | `b c` |
| 2 | 1 0 | `a b d e g` |
| 3 | 1 1 | `a b c d g` |

For these four digits the segments are, as functions of the input,

  `a = d = b1 ∨ ¬b0`,  `b = 1`,  `c = ¬b1 ∨ b0`,  `e = ¬b0`,  `f = ¬(b1 ∨ b0)`,  `g = b1`.

A lamp is lit when any of its neighbours gives it a signal, so each "or" is a lamp with two
neighbours and needs no gate. Each lever is on the side of a stone block, and the block carries
torches, which are lit while the lever is off: one on the block of `b1`, two on the block of
`b0`.

```
        y = 1        y = 0                  y = -1
z = -1  .  .         .  t1 c  .  b  R       .  .  .
z =  0  .  .         g  X1 L0 .  .  .       .  .  .
z =  1  d  T0        .  L1 X0 tf f  .       w  w  Y
z =  2  .  .         .  a  t0 .  .  .       .  .  .
z =  3  .  .         .  .  e  .  .  .       .  .  .
    x = 0  1        -1  0  1  2  3  4       0  1  2

X1, X0: stone, with the levers L1 (`b1`) and L0 (`b0`) on their sides
t1: torch on the north side of X1          t0, T0: torches on the south side and on top of X0
w: two pieces of redstone dust, the first under the lever L1, the second under X0
Y: stone at the end of the dust            tf: torch on top of Y
R: a block of redstone                     a … g: the seven lamps
```

* `g` touches the block `X1`, which the lever `b1` powers.
* `a` touches the lever `b1` and the torch `t0`; `d` is above the lever `b1` and beside the
  torch `T0`.
* `c` touches the lever `b0` and the torch `t1`.
* `e` touches the torch `t0` only.
* The two pieces of dust have power when a lever is on: the first is under the lever `b1`, the
  second under the block that the lever `b0` powers. They point into `Y`, so the torch on `Y`
  is lit when neither lever is on, and `f` is next to it.
* `b` is lit in all four digits: it stands beside a block of redstone.

The layout is this file's own, made to need no line of dust; the lamps do not stand in the
shape of a display. The decoder for a 4-bit input and the digits 0 to 9 is
`SevenSegmentDecimal.lean`: each of its segments is a sum of products of up to four inputs,
where this one has at most two.

What is proved, about the real rules of the model:

* `circuit_quiescent`: the level as built, with both levers off and the digit 0 on the lamps,
  is at rest.
* `shows`: the truth table. For each of the four inputs, the levers that are on are used on the
  circuit at rest, and from game tick 8 on, for ever, exactly the segments of the digit
  `b0 + 2 b1` are lit.
* `segments_of_digit`: the table above in the form the theorem uses.
* `one_shows_late`: from 0 to 1 the four segments that go dark do so in game tick 6: the
  torches go out in game tick 2, and a lamp goes dark four game ticks after its signal.

The level is loaded raw, with both levers off.
-/

set_option Elab.async false

namespace Redstone.Theorems.Arithmetic.SevenSegment

/-- The lever of the bit `b0`, worth 1. -/
def lever0 : Pos := ⟨1, 0, 0⟩

/-- The lever of the bit `b1`, worth 2. -/
def lever1 : Pos := ⟨0, 0, 1⟩

/-- The lamps of the segments `a`, `b`, `c`, `d`, `e`, `f`, `g`, in this order. -/
def segmentLamps : List Pos :=
  [⟨0, 0, 2⟩, ⟨3, 0, -1⟩, ⟨1, 0, -1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 3⟩, ⟨3, 0, 1⟩, ⟨-1, 0, 0⟩]

/-- The decoder with both levers off: the digit 0, all segments but `g`. -/
def circuit : Level :=
  .ofCells [
    (⟨0, -2, 1⟩, stone),
    (⟨1, -2, 1⟩, stone),
    (⟨0, -1, 1⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
    (⟨1, -1, 1⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
    (⟨2, -1, 1⟩, stone),
    (⟨0, 0, -1⟩, blk% "minecraft:redstone_wall_torch[facing=north,lit=true]"),
    (⟨1, 0, -1⟩, lamp true),
    (⟨3, 0, -1⟩, lamp true),
    (⟨4, 0, -1⟩, blk% "minecraft:redstone_block"),
    (⟨-1, 0, 0⟩, lamp false),
    (⟨0, 0, 0⟩, stone),
    (lever0, blk% "minecraft:lever[face=wall,facing=north,powered=false]"),
    (lever1, blk% "minecraft:lever[face=wall,facing=south,powered=false]"),
    (⟨1, 0, 1⟩, stone),
    (⟨2, 0, 1⟩, blk% "minecraft:redstone_torch[lit=true]"),
    (⟨3, 0, 1⟩, lamp true),
    (⟨0, 0, 2⟩, lamp true),
    (⟨1, 0, 2⟩, blk% "minecraft:redstone_wall_torch[facing=south,lit=true]"),
    (⟨1, 0, 3⟩, lamp true),
    (⟨0, 1, 1⟩, lamp true),
    (⟨1, 1, 1⟩, blk% "minecraft:redstone_torch[lit=true]")]

/-- Which of the seven segments are lit, in the order `a` to `g`. -/
def lit (l : Level) : Option (List Bool) := lampStates l segmentLamps

theorem lit_advance (l : Level) (n : ℕ) : lit (l.advance n) = lit l := rfl

assert_standard_axioms lit_advance

/-- The segments of the digits 0 to 3 on a seven-segment display, in the order `a` to `g`. -/
def digit : ℕ → List Bool
  | 0 => [true, true, true, true, true, true, false]
  | 1 => [false, true, true, false, false, false, false]
  | 2 => [true, true, false, true, true, false, true]
  | _ => [true, true, true, true, false, false, true]

/-- The segments as functions of the two bits. -/
def segments (b0 b1 : Bool) : List Bool :=
  [b1 || !b0, true, !b1 || b0, b1 || !b0, !b0, !(b1 || b0), b1]

/-- The functions of `segments` are the digits `b0 + 2 b1` of the display. -/
theorem segments_of_digit (b0 b1 : Bool) : segments b0 b1 = digit (b0.toNat + 2 * b1.toNat) := by
  cases b0 <;> cases b1 <;> rfl

assert_standard_axioms segments_of_digit

/-- The levers whose bit is set are used. -/
def inputs (b0 b1 : Bool) : List Input := useLevers [(lever0, b0), (lever1, b1)]

/-- No lever is used; one game tick. -/
def schedule0 : Schedule := .first (inputs false false) 1

/-- The lever `b0` is used before game tick 1; eight game ticks. -/
def schedule1 : Schedule := .first (inputs true false) 8

/-- The lever `b1` is used before game tick 1; eight game ticks. -/
def schedule2 : Schedule := .first (inputs false true) 8

/-- Both levers are used before game tick 1; eight game ticks. -/
def schedule3 : Schedule := .first (inputs true true) 8

checkpoints run0 := schedule0 from circuit
checkpoints run1 := schedule1 from circuit
checkpoints run2 := schedule2 from circuit
checkpoints run3 := schedule3 from circuit

/-- The circuit as built is at rest and shows the digit 0. -/
theorem circuit_quiescent : circuit.Quiescent ∧ lit circuit = some (digit 0) := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- What the truth table says about the bits `b0` and `b1`: from game tick 8 on the lamps show
the digit `b0 + 2 b1`, and the model has reached no bound. -/
def Shows (b0 b1 : Bool) (n : ℕ) : Prop :=
  lit (rules.runSchedule (.first (inputs b0 b1) (8 + n)) circuit) =
      some (digit (b0.toNat + 2 * b1.toNat)) ∧
    (rules.runSchedule (.first (inputs b0 b1) (8 + n)) circuit).overflow = false

theorem shows0 (n : ℕ) : Shows false false n := by
  have h := runSchedule_first_of_quiescent (m := 7 + n) (by decide) run0_run (by circuit_decide)
  unfold Shows
  rw [show 8 + n = 1 + (7 + n) by omega, h, lit_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows0

theorem shows1 (n : ℕ) : Shows true false n := by
  have h := runSchedule_first_of_quiescent (m := n) (by decide) run1_run (by circuit_decide)
  unfold Shows
  rw [h, lit_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows1

theorem shows2 (n : ℕ) : Shows false true n := by
  have h := runSchedule_first_of_quiescent (m := n) (by decide) run2_run (by circuit_decide)
  unfold Shows
  rw [h, lit_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows2

theorem shows3 (n : ℕ) : Shows true true n := by
  have h := runSchedule_first_of_quiescent (m := n) (by decide) run3_run (by circuit_decide)
  unfold Shows
  rw [h, lit_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows3

/-- **The truth table of the display.** Whatever the bits `b0` and `b1`: when the levers of the
bits that are set are used on the circuit at rest, then after eight game ticks, and after any
number of game ticks more, the lit segments are exactly those of the digit `b0 + 2 b1`. -/
theorem shows (b0 b1 : Bool) (n : ℕ) :
    lit (rules.runSchedule (.first (inputs b0 b1) (8 + n)) circuit) =
        some (digit (b0.toNat + 2 * b1.toNat)) ∧
      (rules.runSchedule (.first (inputs b0 b1) (8 + n)) circuit).overflow = false := by
  cases b0 <;> cases b1
  exacts [shows0 n, shows2 n, shows1 n, shows3 n]

assert_standard_axioms shows

/-- **From 0 to 1.** The lever `b0` is used before game tick 1. The segments `a`, `d`, `e` and
`f` are still lit after game tick 5 and dark after game tick 6: their torches go out in game
tick 2, and a lamp goes dark four game ticks after its signal is gone. No segment that stays
lit goes dark in between. -/
theorem one_shows_late :
    lit (rules.runSchedule (schedule1.take 1) circuit) = some (digit 0) ∧
      lit (rules.runSchedule (schedule1.take 2) circuit) = some (digit 0) ∧
      lit (rules.runSchedule (schedule1.take 3) circuit) = some (digit 0) ∧
      lit (rules.runSchedule (schedule1.take 4) circuit) = some (digit 0) ∧
      lit (rules.runSchedule (schedule1.take 5) circuit) = some (digit 0) ∧
      lit (rules.runSchedule (schedule1.take 6) circuit) = some (digit 1) ∧
      (rules.runSchedule (schedule1.take 6) circuit).overflow = false := by
  rw [run1_run_1, run1_run_2, run1_run_3, run1_run_4, run1_run_5, run1_run_6]
  circuit_decide

assert_standard_axioms one_shows_late

end Redstone.Theorems.Arithmetic.SevenSegment
