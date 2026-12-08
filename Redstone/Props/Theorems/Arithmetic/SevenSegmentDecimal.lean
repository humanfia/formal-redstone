import Redstone.Props.Theorems.Arithmetic.Cell
-- Heavy chain:
import Redstone.Props.Theorems.Memory.TorchJKFlipFlop.SetToggle

/-!
# Binary to seven segments for the digits 0 to 9

Four levers spell a number in binary (`b0` is worth 1, `b1` 2, `b2` 4, `b3` 8), and seven lamps
are the segments `a` (top), `b` (upper right), `c` (lower right), `d` (bottom), `e` (lower
left), `f` (upper left) and `g` (middle) of a display. For each of the ten inputs 0 to 9 the
lamps show that digit, as on a calculator. The inputs 10 to 15 are not part of any statement:
the decoder is built with them as "do not care", and the letters A to F are not built (see
"Not proved" below).

## The logic

Write `nᵢ` for "not `bᵢ`". Each segment is an *or* of a few terms, and a lamp is that *or*: it
is lit when any of its neighbours gives it a signal. Every term with two inputs is one
comparator in subtract mode, whose output is its rear input minus its side input, with all
signals 0 or 15, that is "rear and not side":

| term | inputs 0 to 9 where it is on | comparator |
|---|---|---|
| `P1 = n0 n2` | 0, 2, 8 | `n2 - b0` |
| `P3 = n0 n1` | 0, 4, 8 | `n0 - b1` |
| `P4 = b0 b1` | 3, 7 | `b0 - n1` |
| `P8 = b2 n0` | 4, 6 | `b2 - b0` |
| `P2 = b0 b2` | 5, 7 | `b0 - n2` |
| `W = b1 and not P2` | 2, 3, 6 | `b1 - P2` |
| `P9 = b0 n1 b2` | 5 | `b2 - max (b1, n0)`: the two sides of a comparator count together |
| `P7 = b2 n1` | 4, 5 | `b2 - b1` |
| `Z = b3 or P9` | 5, 8, 9 | the lever `b3` and the comparator `P9` power the same block |

and then

  `a = b1 ∨ P1 ∨ Z`, `b = n2 ∨ P3 ∨ P4`, `c = b2 ∨ n1 ∨ b0`, `d = P1 ∨ W ∨ Z`,
  `e = n0 - P7`, `f = P3 ∨ P8 ∨ Z`, `g = W ∨ P8 ∨ Z`.

`segments_of_digit` checks these formulas against the digits.

## The layout

```
y = 0, seen from above (x to the right, z down), the lamps and the terms they share:

z = -1     .  C1 .  .  .  C8 .  .  .              C1, C8, CW, C3: the comparators of the
z =  0     a  K1 d  W  g  K8 f  K3 b       c      blocks K1, K8, W, K3 (pointing into them)
z =  1     .  .  P2 CW .  .  .  C3 P4             P2 points into the side of CW, P4 into b
z =  4                                     e      (e is lit by its own comparator)
       x = 0  1  2  3  4  5  6  7  8  ...  12
```

* The row `a K1 d W g K8 f K3 b`: each stone `K1`, `W`, `K8`, `K3` lights the two lamps beside
  it when the comparator in front of it powers it. Under the lamps `a`, `d`, `g` and `f` runs a
  line of stone and repeaters (`y = -1`), the *Z bus*: the lever `b3` hangs under its first
  stone, and the comparator `P9` feeds it from the west through a repeater.
* The lamp `c` stands between three torches that carry `b2`, `n1` and `b0`; `e` is lit by the
  comparator `n0 - P7`, whose side is the comparator `P7`.
* **The inputs.** Every input a comparator needs (rear or side, through a repeater) and every
  input a lamp takes directly is a redstone torch at `y = 0`, on top of a column of stone and
  torches. The three data levers are on three planes below the circuit: `b0` on `y = -3`, `b1`
  on `y = -5`, `b2` on `y = -7`, each on a stone with a torch on its west side for the inverted
  input. On each plane, lines of repeaters (with a stone where they turn or branch) carry the
  input and its inversion to the foot of every column that needs it; a column from a plane
  inverts its signal once per torch, which decides which of the two lines it stands on. The
  planes keep the lines of the three bits apart, so none crosses another.

The design is this file's own: comparators as "and not" gates, lamps and powered stones as
"or" gates, and the lines on the three planes laid out by a small search for paths of
repeaters, not taken from a published decoder. It has 447 blocks: 238 stone, 126 repeaters,
63 torches, 9 comparators, 7 lamps and the 4 levers. There is no redstone dust.

## What is proved

About the real rules of the model:

* `circuit_quiescent`: the level as built, all levers off, is at rest and shows 0.
* `shows` (in `SevenSegmentDecimal/Table.lean`): **the truth table.** For each input `v` from
  0 to 9, the levers of the bits of `v` are used on the circuit at rest, and from game tick 60
  on, for ever, exactly the segments of the digit `v` are lit, with no overflow. The ten runs
  are in this file (0 and 8) and in `SevenSegmentDecimal/Low.lean` (1 to 4) and
  `SevenSegmentDecimal/High.lean` (5, 6, 7, 9).
* `segments_of_digit`: the formulas above give the ten digits.
* `eight_lights_g`: from 0 to 8 only `g` changes, in game tick 4 (the Z bus). The inputs that go
  through the planes take up to 57 game ticks to settle: a column from the deepest plane is four
  torches high, and the lines on the planes are long.

The level is loaded raw with all levers off, in the state the circuit settles into when its
blocks are placed one by one; the three comparators that are on hold output 15.

Checking this file needs a peak of 4.5 GB (the level of 447 blocks, written out once for the
runs here and in `Low.lean` and `High.lean`), so it is on the heavy chain of
`Redstone/Props/Proof/README.md`. The kernel time of the decoder is small: 22 s here, 48 s for
`Low.lean`, 72 s for `High.lean`.

## Not proved

* **The letters A to F.** With the inputs 10 to 15 as "do not care" the segments need nine terms;
  a hexadecimal display would need about 25 (`b3` is no longer a single "or" term) and another
  set of lines on the planes. Not built.
* **Inputs that change while the decoder is not at rest**, and switching levers off: every run
  starts from the circuit at rest showing 0 and switches levers on.
-/

set_option Elab.async false

namespace Redstone.Theorems.Arithmetic.SevenSegmentDecimal

/-- The lever of `b0`, worth 1, on the plane `y = -3`. -/
def lever0 : Pos := ⟨7, -3, -4⟩

/-- The lever of `b1`, worth 2, on the plane `y = -5`. -/
def lever1 : Pos := ⟨7, -5, 4⟩

/-- The lever of `b2`, worth 4, on the plane `y = -7`. -/
def lever2 : Pos := ⟨7, -7, 6⟩

/-- The lever of `b3`, worth 8, under the first stone of the Z bus. -/
def lever3 : Pos := ⟨0, -2, 0⟩

/-- The lamps of the segments `a`, `b`, `c`, `d`, `e`, `f`, `g`, in this order. -/
def segmentLamps : List Pos :=
  [⟨0, 0, 0⟩, ⟨8, 0, 0⟩, ⟨12, 0, 0⟩, ⟨2, 0, 0⟩, ⟨12, 0, 4⟩, ⟨6, 0, 0⟩, ⟨4, 0, 0⟩]

/-- The stone blocks. -/
def stones : List Pos := [
  ⟨6, -8, -2⟩, ⟨7, -8, -2⟩, ⟨8, -8, -2⟩, ⟨9, -8, -2⟩, ⟨10, -8, -2⟩, ⟨1, -8, -1⟩, ⟨11, -8, -1⟩,
  ⟨-2, -8, 0⟩, ⟨-1, -8, 0⟩, ⟨0, -8, 0⟩, ⟨2, -8, 0⟩, ⟨3, -8, 0⟩, ⟨4, -8, 0⟩, ⟨5, -8, 0⟩,
  ⟨6, -8, 0⟩, ⟨7, -8, 0⟩, ⟨8, -8, 0⟩, ⟨12, -8, 0⟩, ⟨-3, -8, 1⟩, ⟨13, -8, 1⟩, ⟨-3, -8, 2⟩,
  ⟨13, -8, 2⟩, ⟨-2, -8, 3⟩, ⟨-1, -8, 3⟩, ⟨0, -8, 3⟩, ⟨1, -8, 3⟩, ⟨7, -8, 3⟩, ⟨8, -8, 3⟩,
  ⟨9, -8, 3⟩, ⟨11, -8, 3⟩, ⟨12, -8, 3⟩, ⟨2, -8, 4⟩, ⟨6, -8, 4⟩, ⟨2, -8, 5⟩, ⟨6, -8, 5⟩,
  ⟨3, -8, 6⟩, ⟨4, -8, 6⟩, ⟨1, -7, -2⟩, ⟨5, -7, -2⟩, ⟨11, -7, -2⟩, ⟨-3, -7, 0⟩, ⟨1, -7, 0⟩,
  ⟨9, -7, 0⟩, ⟨11, -7, 0⟩, ⟨13, -7, 0⟩, ⟨-3, -7, 3⟩, ⟨2, -7, 3⟩, ⟨6, -7, 3⟩, ⟨10, -7, 3⟩,
  ⟨13, -7, 3⟩, ⟨2, -7, 6⟩, ⟨6, -7, 6⟩, ⟨-1, -6, -4⟩, ⟨0, -6, -4⟩, ⟨1, -6, -4⟩, ⟨2, -6, -4⟩,
  ⟨3, -6, -4⟩, ⟨4, -6, -4⟩, ⟨5, -6, -4⟩, ⟨-2, -6, -3⟩, ⟨6, -6, -3⟩, ⟨6, -6, -2⟩, ⟨6, -6, -1⟩,
  ⟨0, -6, 0⟩, ⟨6, -6, 0⟩, ⟨12, -6, 0⟩, ⟨0, -6, 1⟩, ⟨7, -6, 1⟩, ⟨8, -6, 1⟩, ⟨9, -6, 1⟩,
  ⟨11, -6, 1⟩, ⟨1, -6, 2⟩, ⟨2, -6, 2⟩, ⟨5, -6, 2⟩, ⟨6, -6, 2⟩, ⟨3, -6, 3⟩, ⟨5, -6, 3⟩, ⟨6, -6, 3⟩,
  ⟨4, -6, 4⟩, ⟨5, -6, 5⟩, ⟨5, -6, 6⟩, ⟨11, -6, 6⟩, ⟨6, -6, 7⟩, ⟨7, -6, 7⟩, ⟨8, -6, 7⟩, ⟨9, -6, 7⟩,
  ⟨10, -6, 7⟩, ⟨-2, -5, -4⟩, ⟨6, -5, -4⟩, ⟨-2, -5, -2⟩, ⟨1, -5, -2⟩, ⟨5, -5, -2⟩, ⟨0, -5, -1⟩,
  ⟨12, -5, -1⟩, ⟨-3, -5, 0⟩, ⟨9, -5, 0⟩, ⟨11, -5, 0⟩, ⟨5, -5, 1⟩, ⟨6, -5, 1⟩, ⟨10, -5, 1⟩,
  ⟨12, -5, 1⟩, ⟨0, -5, 2⟩, ⟨3, -5, 2⟩, ⟨2, -5, 3⟩, ⟨10, -5, 3⟩, ⟨3, -5, 4⟩, ⟨6, -5, 4⟩,
  ⟨11, -5, 5⟩, ⟨5, -5, 7⟩, ⟨11, -5, 7⟩, ⟨6, -4, -6⟩, ⟨7, -4, -6⟩, ⟨8, -4, -6⟩, ⟨9, -4, -6⟩,
  ⟨10, -4, -6⟩, ⟨11, -4, -6⟩, ⟨12, -4, -6⟩, ⟨13, -4, -6⟩, ⟨5, -4, -5⟩, ⟨14, -4, -5⟩, ⟨14, -4, -4⟩,
  ⟨6, -4, -3⟩, ⟨12, -4, -3⟩, ⟨14, -4, -3⟩, ⟨6, -4, -2⟩, ⟨11, -4, -2⟩, ⟨13, -4, -2⟩, ⟨14, -4, -2⟩,
  ⟨2, -4, -1⟩, ⟨4, -4, -1⟩, ⟨5, -4, -1⟩, ⟨7, -4, -1⟩, ⟨9, -4, -1⟩, ⟨10, -4, -1⟩, ⟨13, -4, -1⟩,
  ⟨14, -4, -1⟩, ⟨1, -4, 0⟩, ⟨8, -4, 0⟩, ⟨14, -4, 0⟩, ⟨8, -4, 1⟩, ⟨14, -4, 1⟩, ⟨1, -4, 2⟩,
  ⟨10, -4, 2⟩, ⟨11, -4, 2⟩, ⟨13, -4, 2⟩, ⟨-2, -4, 3⟩, ⟨1, -4, 3⟩, ⟨7, -4, 3⟩, ⟨9, -4, 3⟩,
  ⟨-1, -4, 4⟩, ⟨0, -4, 4⟩, ⟨8, -4, 4⟩, ⟨5, -3, -6⟩, ⟨14, -3, -6⟩, ⟨6, -3, -4⟩, ⟨11, -3, -3⟩,
  ⟨13, -3, -3⟩, ⟨-2, -3, -2⟩, ⟨1, -3, -2⟩, ⟨5, -3, -2⟩, ⟨0, -3, -1⟩, ⟨1, -3, -1⟩, ⟨3, -3, -1⟩,
  ⟨6, -3, -1⟩, ⟨8, -3, -1⟩, ⟨11, -3, -1⟩, ⟨12, -3, -1⟩, ⟨-3, -3, 0⟩, ⟨9, -3, 0⟩, ⟨11, -3, 0⟩,
  ⟨13, -3, 0⟩, ⟨1, -3, 1⟩, ⟨5, -3, 1⟩, ⟨10, -3, 1⟩, ⟨-2, -3, 2⟩, ⟨3, -3, 2⟩, ⟨7, -3, 2⟩,
  ⟨8, -3, 2⟩, ⟨9, -3, 2⟩, ⟨12, -3, 2⟩, ⟨14, -3, 2⟩, ⟨2, -3, 3⟩, ⟨10, -3, 3⟩, ⟨-2, -3, 4⟩,
  ⟨1, -3, 4⟩, ⟨7, -3, 4⟩, ⟨9, -3, 4⟩, ⟨11, -3, 5⟩, ⟨-2, -2, -1⟩, ⟨-2, -2, 0⟩, ⟨-1, -2, 0⟩,
  ⟨1, -2, 0⟩, ⟨3, -2, 0⟩, ⟨5, -2, 0⟩, ⟨-2, -2, 1⟩, ⟨-2, -1, -2⟩, ⟨1, -1, -2⟩, ⟨5, -1, -2⟩,
  ⟨0, -1, -1⟩, ⟨1, -1, -1⟩, ⟨2, -1, -1⟩, ⟨3, -1, -1⟩, ⟨4, -1, -1⟩, ⟨5, -1, -1⟩, ⟨12, -1, -1⟩,
  ⟨-3, -1, 0⟩, ⟨0, -1, 0⟩, ⟨2, -1, 0⟩, ⟨4, -1, 0⟩, ⟨6, -1, 0⟩, ⟨9, -1, 0⟩, ⟨11, -1, 0⟩,
  ⟨13, -1, 0⟩, ⟨1, -1, 1⟩, ⟨2, -1, 1⟩, ⟨3, -1, 1⟩, ⟨5, -1, 1⟩, ⟨6, -1, 1⟩, ⟨7, -1, 1⟩, ⟨8, -1, 1⟩,
  ⟨9, -1, 1⟩, ⟨10, -1, 1⟩, ⟨-2, -1, 2⟩, ⟨2, -1, 2⟩, ⟨3, -1, 2⟩, ⟨7, -1, 2⟩, ⟨8, -1, 2⟩,
  ⟨12, -1, 2⟩, ⟨2, -1, 3⟩, ⟨10, -1, 3⟩, ⟨11, -1, 3⟩, ⟨12, -1, 3⟩, ⟨11, -1, 4⟩, ⟨11, -1, 5⟩,
  ⟨1, 0, 0⟩, ⟨3, 0, 0⟩, ⟨5, 0, 0⟩, ⟨7, 0, 0⟩]

/-- Every other block, as the circuit settles with all levers off. -/
def parts : List (Pos × Block) := [
  (⟨6, -7, -2⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨7, -7, -2⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨8, -7, -2⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨9, -7, -2⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨10, -7, -2⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨1, -7, -1⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨11, -7, -1⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨-2, -7, 0⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨-1, -7, 0⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨0, -7, 0⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨2, -7, 0⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨3, -7, 0⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨4, -7, 0⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨5, -7, 0⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨6, -7, 0⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨7, -7, 0⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨8, -7, 0⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨12, -7, 0⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨-3, -7, 1⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨13, -7, 1⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨-3, -7, 2⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨13, -7, 2⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨-2, -7, 3⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨-1, -7, 3⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨0, -7, 3⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨1, -7, 3⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨7, -7, 3⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨8, -7, 3⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨9, -7, 3⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨11, -7, 3⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨12, -7, 3⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨2, -7, 4⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨6, -7, 4⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨2, -7, 5⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨6, -7, 5⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨3, -7, 6⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨4, -7, 6⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨5, -7, 6⟩, blk% "minecraft:redstone_wall_torch[facing=west,lit=true]"),
  (⟨7, -7, 6⟩, blk% "minecraft:lever[face=wall,facing=east,powered=false]"),
  (⟨1, -6, -2⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨5, -6, -2⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨-3, -6, 0⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨9, -6, 0⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨11, -6, 0⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨2, -6, 3⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨10, -6, 3⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨-1, -5, -4⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨0, -5, -4⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨1, -5, -4⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨2, -5, -4⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨3, -5, -4⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨4, -5, -4⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨5, -5, -4⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨-2, -5, -3⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨6, -5, -3⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨6, -5, -2⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨6, -5, -1⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨0, -5, 0⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨6, -5, 0⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨12, -5, 0⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨0, -5, 1⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨7, -5, 1⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨8, -5, 1⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨9, -5, 1⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨11, -5, 1⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨1, -5, 2⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨2, -5, 2⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨5, -5, 2⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨6, -5, 2⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨3, -5, 3⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨5, -5, 3⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨6, -5, 3⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨4, -5, 4⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨5, -5, 4⟩, blk% "minecraft:redstone_wall_torch[facing=west,lit=true]"),
  (⟨7, -5, 4⟩, blk% "minecraft:lever[face=wall,facing=east,powered=false]"),
  (⟨5, -5, 5⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=true]"),
  (⟨5, -5, 6⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=true]"),
  (⟨11, -5, 6⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨6, -5, 7⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨7, -5, 7⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨8, -5, 7⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨9, -5, 7⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨10, -5, 7⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨-2, -4, -2⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨1, -4, -2⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨5, -4, -2⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨0, -4, -1⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨12, -4, -1⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨-3, -4, 0⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨9, -4, 0⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨11, -4, 0⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨5, -4, 1⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨10, -4, 1⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨3, -4, 2⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨2, -4, 3⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨10, -4, 3⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨11, -4, 5⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨6, -3, -6⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨7, -3, -6⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨8, -3, -6⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨9, -3, -6⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨10, -3, -6⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨11, -3, -6⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨12, -3, -6⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨13, -3, -6⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
  (⟨5, -3, -5⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨14, -3, -5⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=true]"),
  (⟨5, -3, -4⟩, blk% "minecraft:redstone_wall_torch[facing=west,lit=true]"),
  (⟨7, -3, -4⟩, blk% "minecraft:lever[face=wall,facing=east,powered=false]"),
  (⟨14, -3, -4⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=true]"),
  (⟨6, -3, -3⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨12, -3, -3⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨14, -3, -3⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=true]"),
  (⟨6, -3, -2⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨11, -3, -2⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨13, -3, -2⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨14, -3, -2⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=true]"),
  (⟨2, -3, -1⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨4, -3, -1⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨5, -3, -1⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨7, -3, -1⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨9, -3, -1⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨10, -3, -1⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨13, -3, -1⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨14, -3, -1⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=true]"),
  (⟨1, -3, 0⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨8, -3, 0⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨14, -3, 0⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=true]"),
  (⟨8, -3, 1⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨14, -3, 1⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=true]"),
  (⟨1, -3, 2⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨10, -3, 2⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨11, -3, 2⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨13, -3, 2⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨-2, -3, 3⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨1, -3, 3⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨7, -3, 3⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨9, -3, 3⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=true]"),
  (⟨-1, -3, 4⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨0, -3, 4⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨8, -3, 4⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨-2, -2, -2⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨1, -2, -2⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨5, -2, -2⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨0, -2, -1⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨3, -2, -1⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨12, -2, -1⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨-3, -2, 0⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨0, -2, 0⟩, blk% "minecraft:lever[face=ceiling,facing=north,powered=false]"),
  (⟨9, -2, 0⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨11, -2, 0⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨13, -2, 0⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨1, -2, 1⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨5, -2, 1⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨10, -2, 1⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨-2, -2, 2⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨3, -2, 2⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨7, -2, 2⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨8, -2, 2⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨12, -2, 2⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨2, -2, 3⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨10, -2, 3⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨11, -2, 5⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨-2, -1, -1⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨-2, -1, 0⟩, blk% "minecraft:comparator[facing=west,mode=subtract,powered=false]"),
  (⟨-1, -1, 0⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨1, -1, 0⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨3, -1, 0⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨5, -1, 0⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨-2, -1, 1⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨1, 0, -2⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨5, 0, -2⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨0, 0, -1⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨1, 0, -1⟩, blk% "minecraft:comparator[facing=north,mode=subtract,powered=true]"),
  (⟨2, 0, -1⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨3, 0, -1⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨4, 0, -1⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨5, 0, -1⟩, blk% "minecraft:comparator[facing=north,mode=subtract,powered=false]"),
  (⟨12, 0, -1⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨0, 0, 0⟩, blk% "minecraft:redstone_lamp[lit=true]"),
  (⟨2, 0, 0⟩, blk% "minecraft:redstone_lamp[lit=true]"),
  (⟨4, 0, 0⟩, blk% "minecraft:redstone_lamp[lit=false]"),
  (⟨6, 0, 0⟩, blk% "minecraft:redstone_lamp[lit=true]"),
  (⟨8, 0, 0⟩, blk% "minecraft:redstone_lamp[lit=true]"),
  (⟨9, 0, 0⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨11, 0, 0⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨12, 0, 0⟩, blk% "minecraft:redstone_lamp[lit=true]"),
  (⟨13, 0, 0⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨1, 0, 1⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨2, 0, 1⟩, blk% "minecraft:comparator[facing=west,mode=subtract,powered=false]"),
  (⟨3, 0, 1⟩, blk% "minecraft:comparator[facing=south,mode=subtract,powered=false]"),
  (⟨5, 0, 1⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨6, 0, 1⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨7, 0, 1⟩, blk% "minecraft:comparator[facing=south,mode=subtract,powered=true]"),
  (⟨8, 0, 1⟩, blk% "minecraft:comparator[facing=south,mode=subtract,powered=false]"),
  (⟨9, 0, 1⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨10, 0, 1⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨2, 0, 2⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨3, 0, 2⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨7, 0, 2⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨8, 0, 2⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨12, 0, 2⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨2, 0, 3⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨10, 0, 3⟩, blk% "minecraft:redstone_torch[lit=false]"),
  (⟨11, 0, 3⟩, blk% "minecraft:comparator[facing=west,mode=subtract,powered=false]"),
  (⟨12, 0, 3⟩, blk% "minecraft:comparator[facing=north,mode=subtract,powered=true]"),
  (⟨11, 0, 4⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨12, 0, 4⟩, blk% "minecraft:redstone_lamp[lit=true]"),
  (⟨11, 0, 5⟩, blk% "minecraft:redstone_torch[lit=false]")]

/-- The comparators that are on in the settled circuit, with their output. -/
def comparatorsOn : List (Pos × BlockEntity) :=
  [(⟨1, 0, -1⟩, .comparator { output := 15 }), (⟨7, 0, 1⟩, .comparator { output := 15 }),
    (⟨12, 0, 3⟩, .comparator { output := 15 })]

/-- The decoder with all levers off: the digit 0. -/
def circuit : Level := .ofCells (stones.map (·, .plain .stone) ++ parts) comparatorsOn

/-- Which of the seven segments are lit, in the order `a` to `g`. -/
def lit (l : Level) : Option (List Bool) := lampStates l segmentLamps

theorem lit_advance (l : Level) (n : ℕ) : lit (l.advance n) = lit l := rfl

assert_standard_axioms lit_advance

/-- The segments of the digits 0 to 9 on a seven-segment display, in the order `a` to `g`. -/
def digit : ℕ → List Bool
  | 0 => [true, true, true, true, true, true, false]
  | 1 => [false, true, true, false, false, false, false]
  | 2 => [true, true, false, true, true, false, true]
  | 3 => [true, true, true, true, false, false, true]
  | 4 => [false, true, true, false, false, true, true]
  | 5 => [true, false, true, true, false, true, true]
  | 6 => [true, false, true, true, true, true, true]
  | 7 => [true, true, true, false, false, false, false]
  | 8 => [true, true, true, true, true, true, true]
  | _ => [true, true, true, true, false, true, true]

/-- The segments as the circuit computes them from the four bits (the formulas of the module
docstring). -/
def segments (b0 b1 b2 b3 : Bool) : List Bool :=
  let p1 := !b0 && !b2
  let p3 := !b0 && !b1
  let p4 := b0 && b1
  let p8 := b2 && !b0
  let p2 := b0 && b2
  let w := b1 && !p2
  let p9 := b2 && !(b1 || !b0)
  let p7 := b2 && !b1
  let z := b3 || p9
  [b1 || p1 || z, !b2 || p3 || p4, b2 || !b1 || b0, p1 || w || z, !b0 && !p7, p3 || p8 || z,
    w || p8 || z]

/-- The bits of a number below 16, `b0` first. -/
def bits (v : ℕ) : Bool × Bool × Bool × Bool :=
  (v % 2 == 1, v / 2 % 2 == 1, v / 4 % 2 == 1, v / 8 % 2 == 1)

/-- The formulas give the digits 0 to 9. -/
theorem segments_of_digit (v : Fin 10) :
    segments (bits v).1 (bits v).2.1 (bits v).2.2.1 (bits v).2.2.2 = digit v := by
  fin_cases v <;> rfl

assert_standard_axioms segments_of_digit

/-- The levers whose bit is set in `v` are used. -/
def inputs (v : ℕ) : List Input :=
  useLevers [(lever0, (bits v).1), (lever1, (bits v).2.1), (lever2, (bits v).2.2.1),
    (lever3, (bits v).2.2.2)]

/-- The levers of `v` are used before game tick 1; `k` game ticks. -/
def schedule (v k : ℕ) : Schedule := .first (inputs v) k

/-- The circuit as built is at rest and shows the digit 0. -/
theorem circuit_quiescent : circuit.Quiescent ∧ lit circuit = some (digit 0) := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- What the truth table says about the input `v`: from game tick 60 on the lamps show the
digit `v`, and the model has reached no bound. -/
def Shows (v n : ℕ) : Prop :=
  lit (rules.runSchedule (schedule v (60 + n)) circuit) = some (digit v) ∧
    (rules.runSchedule (schedule v (60 + n)) circuit).overflow = false

/-- No lever is used; one game tick. -/
def schedule0 : Schedule := schedule 0 1

/-- The lever `b3` is used before game tick 1; eight game ticks. -/
def schedule8 : Schedule := schedule 8 8

checkpoints run0 := schedule0 from circuit
checkpoints run8 := schedule8 from circuit

theorem shows0 (n : ℕ) : Shows 0 n := by
  have h0 : rules.runSchedule (Schedule.first (inputs 0) 1) circuit = run0_1 := run0_run
  have h := runSchedule_first_of_quiescent (m := 59 + n) (by decide) h0 (by circuit_decide)
  unfold Shows schedule
  rw [show 60 + n = 1 + (59 + n) by omega]
  rw [h, lit_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows0

theorem shows8 (n : ℕ) : Shows 8 n := by
  have h0 : rules.runSchedule (Schedule.first (inputs 8) 8) circuit = run8_8 := run8_run
  have h := runSchedule_first_of_quiescent (m := 52 + n) (by decide) h0 (by circuit_decide)
  unfold Shows schedule
  rw [show 60 + n = 8 + (52 + n) by omega]
  rw [h, lit_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms shows8

/-- **From 0 to 8.** Only the segment `g` changes: the lever `b3` powers the first stone of the
Z bus, and two repeaters carry it to the stone under `g`, which lights in game tick 4. -/
theorem eight_lights_g :
    lit (rules.runSchedule (schedule8.take 3) circuit) = some (digit 0) ∧
      lit (rules.runSchedule (schedule8.take 4) circuit) = some (digit 8) ∧
      (rules.runSchedule (schedule8.take 4) circuit).overflow = false := by
  rw [run8_run_3, run8_run_4]
  circuit_decide

assert_standard_axioms eight_lights_g

end Redstone.Theorems.Arithmetic.SevenSegmentDecimal
