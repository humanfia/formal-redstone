import RedstoneProps.FourBitAdderAdds

/-!
# The 4-bit adder at rest, written down from its input

`settled a b c` is the level the 4-bit ripple-carry adder of
`formal/RedstoneProps/RedstoneProps/FourBitAdderAdds.lean` is in when it has come to rest with the
levers of the numbers `a` and `b` and of the carry in `c` on: the *canonical level* of the input. It
is not obtained by running anything. Every block is written down as a function of the input,
following the logic of the circuit (`formal/RedstoneProps/RedstoneProps/HalfAdderAdds/Cell.lean`
explains the torch cell and the full adder, and names the blocks):

* `cellAt` is the torch cell `cell` with its two inputs `a` and `b`: the torches are the NOR
  gates of the table in `Cell.lean`, a piece of dust between two torches has power 15 when one
  of them is lit, and the line of dust that takes the inputs to the block `N` has 15 next to a
  lever or on the block a repeater powers, and one less for every step away from there.
* `adderBitAt` is the full adder `adderBit` with its bits `a`, `b` and the carry `c` into it:
  two cells, the repeaters between them, the sum lamp, and the line of carry dust, which has
  15 next to the lit torch `c` of the first cell (both bits on) or of the second (one bit and
  the carry in on; the two are never lit together) and one less for every step.
* `settledCells` is four of them, the carry into each bit being the carry out of the one
  before, computed as in the addition of numbers (`carryOut`).

With all inputs off these are `cell`, `adderBit` and `FourBitAdder.circuit` block for block.

Nothing is assumed about this definition.
`formal/RedstoneProps/RedstoneProps/FourBitAdderAddsAllInputs/Table.lean` proves that the adder
started with all levers off comes to rest in a level with exactly these blocks, for each of the 512
inputs, and `Flips.lean` that each of the 512 levels is at rest and that one lever used on it leads
to the canonical level of the new input.

Left out: nothing of the rules. The definition says what the blocks are, not the game time or
the memory of torch switches (`Level.recentTorchToggles`): `Level.ofCells` gives the level a
raw load has, at game time zero.
-/

namespace Redstone.Exhaustive.FourBitAdder

open Redstone.Theorems.Arithmetic

/-- A repeater of the adder (`repeaterEast`, `repeaterWest`), switched on or off. -/
def repeaterSet (b : Block) (on : Bool) : Block :=
  match b with
  | .repeater s => .repeater { s with powered := on }
  | b => b

/-- The power of dust: 15 when `on`, else 0. -/
def full (on : Bool) : Fin 16 := if on then 15 else 0

/-- The torch cell `cell o mirror leverA leverB` at rest with its input blocks `A` and `B`
powered (`a`, `b`) or not. -/
def cellAt (o : Pos) (mirror leverA leverB : Bool) (a b : Bool) : List (Pos × Block) :=
  let put (u v w : ℤ) (blk : Block) : Pos × Block := (Pos.rel o mirror u v w, blk)
  let n := !(a || b)
  let d : Fin 16 := if (leverA && a) || (leverB && b) then 15 else if a || b then 14 else 0
  let tip (x : Bool) : Fin 16 := if x then 15 else if a || b then d - 1 else 0
  [ put 0 2 0 stone, put 2 2 0 stone, put 0 2 (-1) (torch !a), put 2 2 (-1) (torch !b),
    put 1 1 1 stone, put 1 2 1 (dustEW d), put 1 1 0 (torch n),
    put 0 0 0 stone, put 2 0 0 stone, put 0 1 0 (dustEW (full (a || n))),
    put 2 1 0 (dustEW (full (b || n))),
    put 0 0 (-1) (torch (!a && b)), put 2 0 (-1) (torch (a && !b)),
    put 1 0 (-1) (dustEW (full (a != b))),
    put 1 2 (-1) (dustEW (full !(a && b))), put 1 1 (-1) stone, put 1 1 (-2) (torch (a && b)) ] ++
  (if leverA then [put 0 2 1 (lever a)] else [put 0 1 1 stone, put 0 2 1 (dustEW (tip a))]) ++
  (if leverB then [put 2 2 1 (lever b)] else [put 2 1 1 stone, put 2 2 1 (dustEW (tip b))])

/-- Dust with the connections of `blk` and the power `p`. -/
def dustSet (blk : Block) (p : Fin 16) : Block :=
  match blk with
  | .redstoneWire s => .redstoneWire { s with power := p }
  | blk => blk

/-- The full adder `adderBit o mirror first last` at rest with the bits `a` and `b` and the
carry `c` into it. `s` is the exclusive or of the bits, which the repeater takes to the second
cell; `g` (both bits) and `t` (one bit and the carry) are the two torches that light the line
of carry dust. -/
def adderBitAt (o : Pos) (mirror first last : Bool) (a b c : Bool) : List (Pos × Block) :=
  let put (u v w : ℤ) (blk : Block) : Pos × Block := (Pos.rel o mirror u v w, blk)
  let s := a != b
  let g := a && b
  let t := s && c
  -- the carry dust number `k`, counted from the torch of the first cell
  let carry (k : ℕ) : Fin 16 :=
    if g then Fin.ofNat 16 (16 - k)
    else if t then Fin.ofNat 16 (if k = 6 then 14 else 10 + k) else 0
  cellAt o mirror true true a b ++ cellAt (Pos.rel o mirror 3 (-3) (-1)) mirror false first s c ++
  [ put 1 (-1) (-1) stone, put 2 (-2) (-1) stone,
    put 2 (-1) (-1) (repeaterSet (if mirror then repeaterWest else repeaterEast) s),
    put 4 (-4) (-2) (lamp (s != c)),
    put 1 0 (-3) stone, put 1 1 (-3) (dustSet (dustIn mirror .side .none .side .none) (carry 1)),
    put 1 (-1) (-4) stone, put 1 0 (-4) (dustSet (dustIn mirror .none .side .up .none) (carry 2)),
    put 2 (-2) (-4) stone,
    put 2 (-1) (-4) (dustSet (dustIn mirror .none .side .none .up) (carry 3)),
    put 3 (-3) (-4) stone,
    put 3 (-2) (-4) (dustSet (dustIn mirror .none .side .none .up) (carry 4)),
    put 4 (-3) (-4) (if last then lamp (g || t) else stone),
    put 4 (-2) (-4)
      (dustSet (dustIn mirror (if last then .none else .side) .none .side .side) (carry 5)) ] ++
  (if first then []
    else [put 6 (-2) (-1) stone,
      put 6 (-1) (-1) (repeaterSet (if mirror then repeaterEast else repeaterWest) c)]) ++
  (if last then []
    else [put 4 (-3) (-5) stone,
      put 4 (-2) (-5) (dustSet (dustIn mirror .none .side .side .none) (carry 6))])

/-- The carry out of a full adder. -/
def carryOut (a b c : Bool) : Bool := (a && b) || ((a != b) && c)

/-- The blocks of the 4-bit adder at rest with the input `(a, b, c)`: the four full adders of
`FourBitAdder.circuit`, each with its bits of `a` and `b` and the carry out of the one before. -/
def settledCells (a b : ℕ) (c : Bool) : List (Pos × Block) :=
  let c1 := carryOut (a.testBit 0) (b.testBit 0) c
  let c2 := carryOut (a.testBit 1) (b.testBit 1) c1
  let c3 := carryOut (a.testBit 2) (b.testBit 2) c2
  adderBitAt ⟨0, 0, 0⟩ false true false (a.testBit 0) (b.testBit 0) c ++
    adderBitAt ⟨11, -1, -4⟩ true false false (a.testBit 1) (b.testBit 1) c1 ++
    adderBitAt ⟨0, -2, -8⟩ false false false (a.testBit 2) (b.testBit 2) c2 ++
    adderBitAt ⟨11, -3, -12⟩ true false true (a.testBit 3) (b.testBit 3) c3

/-- **The canonical level** of the input `(a, b, c)`: the blocks `settledCells a b c`, loaded
raw. -/
def settled (a b : ℕ) (c : Bool) : Level := .ofCells (settledCells a b c)

end Redstone.Exhaustive.FourBitAdder
