import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# Majority gate of three inputs

The output is on exactly when at least two of the three levers are on. The gate computes

  `maj(a, b, c) = (a ∨ b) ∧ (b ∨ c) ∧ (a ∨ c) = NOR(NOR(a, b), NOR(b, c), NOR(a, c))`

with four torches and six pieces of redstone dust, none of which is joined to another.

*Fan-out.* Each lever sits on the side of a stone block, and next to that block lies dust that
is connected to nothing, so it stays a cross and powers the blocks on all four sides of it. The
lever `A` has two such pieces, `B` and `C` one each, placed so that each of the three blocks
`P` is touched by the dust of exactly two levers:

```
y = 0, seen from above, x to the right          y = 1          y = 2          y = 3
z = 0:  A  #  a  P                              .  .  t        .  .  #        .  .  .
z = 1:  .  a  .  b  #  B                        .  .  #        .  Z  d        .  o  .
z = 2:  .  P  c  P                              t  #  t        #  d  #        .  .  .
z = 3:  .  .  #                                 .  .  .        .  .  .        .  .  .
z = 4:  .  .  C                                 x = 0 … 2      x = 0 … 2      x = 0 … 2
    x = -1 … 4

A, B, C: levers on the side of a stone block    a, b, c: the dust of that lever (on stone)
P: stone, powered by the dust of two levers     t: torch on top of a block `P`
#: stone    d: dust    Z: stone    o: the output torch, on top of `Z`
```

*The three NOR gates.* The block `P` at `(2, 0, 0)` is powered while `A` or `B` is on, the one
at `(0, 0, 2)` while `A` or `C` is on, the one at `(2, 0, 2)` while `B` or `C` is on; the torch
on top of each is lit while its block is not powered.

*The last NOR gate.* A torch powers the block above it. Next to those three blocks, on the
stone blocks that cover the dust `b` and `c`, lie two pieces of dust; each touches two of the
three blocks and the block `Z` between them, and neither is connected to anything, so each
powers `Z` while one of its two torches is lit. The output torch on `Z` is lit while none of the
three torches is.

The layout is this file's own: no layout from a public collection was used. The stone blocks
above `b` and `c` are needed twice: they carry the upper dust, and they keep the lower dust from
joining it.

What is proved, about the real rules of the model:

* `circuit_quiescent`: the level as built, with all levers off, is at rest.
* `truth_table`: for every one of the eight combinations of the inputs there is a level at rest
  (`settled`) with the levers in that state, from which the output torch is lit exactly when at
  least two levers are on, for ever, with the model within its bounds. The levels are those of
  one round in which one lever at a time is switched, six game ticks apart:
  000, 100, 110, 010, 011, 111, 101, 001, 000.
* `trace`: whether the output torch is lit after each of the 48 game ticks of that round. A
  change of the output shows four game ticks after the lever (two torches in a row), counting
  the game tick in which the lever is used as the first; the output never changes and changes
  back.
* `back_to_start`: after the round the blocks are those the circuit was built with.

The round makes eight of the 24 switches of one lever; the other sixteen are in
`Majority3Others.lean`. Not proved: switches of several levers in one game tick.

The level is loaded raw with all levers off; its blocks, with the shape and the power of every
dust and the state of every torch, are those the model settles in when the circuit is built
block by block.
-/

set_option Elab.async false

namespace Redstone.Theorems.Logic.Majority3

open Redstone.Theorems.Pulse

/-- The first input: the lever on the west side of its block. -/
def leverA : Pos := ⟨-1, 0, 0⟩

/-- The second input: the lever on the east side of its block. -/
def leverB : Pos := ⟨4, 0, 1⟩

/-- The third input: the lever on the south side of its block. -/
def leverC : Pos := ⟨1, 0, 4⟩

/-- The output: the torch on top of the block `Z`. -/
def out : Pos := ⟨1, 3, 1⟩

/-- The lever at `leverA`, on or off. -/
def leverAState (on : Bool) : Block := .lever ⟨.wall, .west, on⟩

/-- The lever at `leverB`, on or off. -/
def leverBState (on : Bool) : Block := .lever ⟨.wall, .east, on⟩

/-- The lever at `leverC`, on or off. -/
def leverCState (on : Bool) : Block := .lever ⟨.wall, .south, on⟩

/-- The output torch, lit or not. -/
def outState (lit : Bool) : Block := .redstoneTorch ⟨lit⟩

/-- The gate with all levers off: the three torches of the first stage are lit, the two upper
pieces of dust have power 15, and the output torch is out. -/
def circuit : Level :=
  .ofCells [
    (⟨1, -1, 0⟩, .plain .stone),
    (⟨0, -1, 1⟩, .plain .stone),
    (⟨2, -1, 1⟩, .plain .stone),
    (⟨1, -1, 2⟩, .plain .stone),
    (⟨-1, 0, 0⟩, blk% "minecraft:lever[face=wall,facing=west,powered=false]"),
    (⟨0, 0, 0⟩, .plain .stone),
    (⟨1, 0, 0⟩, blk% "minecraft:redstone_wire[east=side,north=side,power=0,south=side,west=side]"),
    (⟨2, 0, 0⟩, .plain .stone),
    (⟨0, 0, 1⟩, blk% "minecraft:redstone_wire[east=side,north=side,power=0,south=side,west=side]"),
    (⟨2, 0, 1⟩, blk% "minecraft:redstone_wire[east=side,north=side,power=0,south=side,west=side]"),
    (⟨3, 0, 1⟩, .plain .stone),
    (⟨4, 0, 1⟩, blk% "minecraft:lever[face=wall,facing=east,powered=false]"),
    (⟨0, 0, 2⟩, .plain .stone),
    (⟨1, 0, 2⟩, blk% "minecraft:redstone_wire[east=side,north=side,power=0,south=side,west=side]"),
    (⟨2, 0, 2⟩, .plain .stone),
    (⟨1, 0, 3⟩, .plain .stone),
    (⟨1, 0, 4⟩, blk% "minecraft:lever[face=wall,facing=south,powered=false]"),
    (⟨2, 1, 0⟩, blk% "minecraft:redstone_torch[lit=true]"),
    (⟨2, 1, 1⟩, .plain .stone),
    (⟨0, 1, 2⟩, blk% "minecraft:redstone_torch[lit=true]"),
    (⟨1, 1, 2⟩, .plain .stone),
    (⟨2, 1, 2⟩, blk% "minecraft:redstone_torch[lit=true]"),
    (⟨2, 2, 0⟩, .plain .stone),
    (⟨1, 2, 1⟩, .plain .stone),
    (⟨2, 2, 1⟩, blk% "minecraft:redstone_wire[east=side,north=side,power=15,south=side,west=side]"),
    (⟨0, 2, 2⟩, .plain .stone),
    (⟨1, 2, 2⟩, blk% "minecraft:redstone_wire[east=side,north=side,power=15,south=side,west=side]"),
    (⟨2, 2, 2⟩, .plain .stone),
    (⟨1, 3, 1⟩, blk% "minecraft:redstone_torch[lit=false]")]

/-- The output: the block at `out`, which is the output torch, lit or not. -/
def output (l : Level) : Block := l.blockAt out

/-- Is the output torch lit? -/
def lit (l : Level) : Option Bool := torchLit l out

/-- At least two of three. -/
def majority (a b c : Bool) : Bool := (a && b) || (b && c) || (a && c)

/-- The state of the output torch for the inputs `a`, `b` and `c`. -/
def expected (a b c : Bool) : Block := outState (majority a b c)

/-- The states of the levers, in the order A, B, C. -/
def inputs (l : Level) : List Block := l.blocksAt [leverA, leverB, leverC]

/-- One lever at a time, six game ticks apart: the inputs go from 000 through 100, 110, 010,
011, 111, 101 and 001 back to 000. -/
def schedule : Schedule :=
  .first [.use leverA .up] 6 ++ Schedule.first [.use leverB .up] 6 ++
    Schedule.first [.use leverA .up] 6 ++ Schedule.first [.use leverC .up] 6 ++
    Schedule.first [.use leverA .up] 6 ++ Schedule.first [.use leverB .up] 6 ++
    Schedule.first [.use leverA .up] 6 ++ Schedule.first [.use leverC .up] 6

checkpoints state := schedule from circuit

/-- The circuit as built, with all levers off, is at rest. -/
theorem circuit_quiescent : circuit.Quiescent := by circuit_decide

assert_standard_axioms circuit_quiescent

/-- The level at rest for each combination of the inputs: the level as built when all levers are
off, and otherwise the level the round reaches for that combination. -/
def settled : Bool → Bool → Bool → Level
  | false, false, false => circuit
  | true, false, false => rules.runSchedule (schedule.take 6) circuit
  | true, true, false => rules.runSchedule (schedule.take 12) circuit
  | false, true, false => rules.runSchedule (schedule.take 18) circuit
  | false, true, true => rules.runSchedule (schedule.take 24) circuit
  | true, true, true => rules.runSchedule (schedule.take 30) circuit
  | true, false, true => rules.runSchedule (schedule.take 36) circuit
  | false, false, true => rules.runSchedule (schedule.take 42) circuit

/-- **All levers off.** The levers are in this state, and from then on the output is
`expected false false false` for ever. -/
theorem row_000 (n : ℕ) :
    inputs circuit = [leverAState false, leverBState false, leverCState false] ∧
      output (rules.steps n circuit) = expected false false false ∧
      (rules.steps n circuit).overflow = false := by
  rw [rules.steps_of_quiescent circuit_quiescent]
  simp only [output, Level.blockAt_advance, inputs, Level.overflow_advance]
  circuit_decide

assert_standard_axioms row_000

/-- **A on, B off, C off.** The levers are in this state, and from then on the output is
`expected true false false` for ever. -/
theorem row_100 (n : ℕ) :
    inputs (rules.runSchedule (schedule.take 6) circuit) =
        [leverAState true, leverBState false, leverCState false] ∧
      output (rules.steps n (rules.runSchedule (schedule.take 6) circuit)) =
        expected true false false ∧
      (rules.steps n (rules.runSchedule (schedule.take 6) circuit)).overflow = false := by
  rw [state_run_6, rules.steps_of_quiescent (by circuit_decide)]
  simp only [output, Level.blockAt_advance, inputs, Level.overflow_advance]
  circuit_decide

assert_standard_axioms row_100

/-- **A on, B on, C off.** The levers are in this state, and from then on the output is
`expected true true false` for ever. -/
theorem row_110 (n : ℕ) :
    inputs (rules.runSchedule (schedule.take 12) circuit) =
        [leverAState true, leverBState true, leverCState false] ∧
      output (rules.steps n (rules.runSchedule (schedule.take 12) circuit)) =
        expected true true false ∧
      (rules.steps n (rules.runSchedule (schedule.take 12) circuit)).overflow = false := by
  rw [state_run_12, rules.steps_of_quiescent (by circuit_decide)]
  simp only [output, Level.blockAt_advance, inputs, Level.overflow_advance]
  circuit_decide

assert_standard_axioms row_110

/-- **A off, B on, C off.** The levers are in this state, and from then on the output is
`expected false true false` for ever. -/
theorem row_010 (n : ℕ) :
    inputs (rules.runSchedule (schedule.take 18) circuit) =
        [leverAState false, leverBState true, leverCState false] ∧
      output (rules.steps n (rules.runSchedule (schedule.take 18) circuit)) =
        expected false true false ∧
      (rules.steps n (rules.runSchedule (schedule.take 18) circuit)).overflow = false := by
  rw [state_run_18, rules.steps_of_quiescent (by circuit_decide)]
  simp only [output, Level.blockAt_advance, inputs, Level.overflow_advance]
  circuit_decide

assert_standard_axioms row_010

/-- **A off, B on, C on.** The levers are in this state, and from then on the output is
`expected false true true` for ever. -/
theorem row_011 (n : ℕ) :
    inputs (rules.runSchedule (schedule.take 24) circuit) =
        [leverAState false, leverBState true, leverCState true] ∧
      output (rules.steps n (rules.runSchedule (schedule.take 24) circuit)) =
        expected false true true ∧
      (rules.steps n (rules.runSchedule (schedule.take 24) circuit)).overflow = false := by
  rw [state_run_24, rules.steps_of_quiescent (by circuit_decide)]
  simp only [output, Level.blockAt_advance, inputs, Level.overflow_advance]
  circuit_decide

assert_standard_axioms row_011

/-- **A on, B on, C on.** The levers are in this state, and from then on the output is
`expected true true true` for ever. -/
theorem row_111 (n : ℕ) :
    inputs (rules.runSchedule (schedule.take 30) circuit) =
        [leverAState true, leverBState true, leverCState true] ∧
      output (rules.steps n (rules.runSchedule (schedule.take 30) circuit)) =
        expected true true true ∧
      (rules.steps n (rules.runSchedule (schedule.take 30) circuit)).overflow = false := by
  rw [state_run_30, rules.steps_of_quiescent (by circuit_decide)]
  simp only [output, Level.blockAt_advance, inputs, Level.overflow_advance]
  circuit_decide

assert_standard_axioms row_111

/-- **A on, B off, C on.** The levers are in this state, and from then on the output is
`expected true false true` for ever. -/
theorem row_101 (n : ℕ) :
    inputs (rules.runSchedule (schedule.take 36) circuit) =
        [leverAState true, leverBState false, leverCState true] ∧
      output (rules.steps n (rules.runSchedule (schedule.take 36) circuit)) =
        expected true false true ∧
      (rules.steps n (rules.runSchedule (schedule.take 36) circuit)).overflow = false := by
  rw [state_run_36, rules.steps_of_quiescent (by circuit_decide)]
  simp only [output, Level.blockAt_advance, inputs, Level.overflow_advance]
  circuit_decide

assert_standard_axioms row_101

/-- **A off, B off, C on.** The levers are in this state, and from then on the output is
`expected false false true` for ever. -/
theorem row_001 (n : ℕ) :
    inputs (rules.runSchedule (schedule.take 42) circuit) =
        [leverAState false, leverBState false, leverCState true] ∧
      output (rules.steps n (rules.runSchedule (schedule.take 42) circuit)) =
        expected false false true ∧
      (rules.steps n (rules.runSchedule (schedule.take 42) circuit)).overflow = false := by
  rw [state_run_42, rules.steps_of_quiescent (by circuit_decide)]
  simp only [output, Level.blockAt_advance, inputs, Level.overflow_advance]
  circuit_decide

assert_standard_axioms row_001

/-- **The truth table.** For every combination of the inputs, the level at rest for it has the
levers in that state, and however long it is left alone the output torch is lit exactly when at
least two of the levers are on, and the model stays within its bounds. -/
theorem truth_table (a b c : Bool) (n : ℕ) :
    inputs (settled a b c) = [leverAState a, leverBState b, leverCState c] ∧
      output (rules.steps n (settled a b c)) = expected a b c ∧
      (rules.steps n (settled a b c)).overflow = false := by
  cases a <;> cases b <;> cases c <;> simp only [settled]
  exacts [row_000 n, row_001 n, row_010 n, row_011 n, row_100 n, row_101 n, row_110 n, row_111 n]

assert_standard_axioms truth_table

/-- **The round, game tick by game tick.** Whether the output torch is lit after each of the 48
game ticks of the round. The levers are used before the game ticks 1, 7, 13, 19, 25, 31, 37 and
43. The output changes four times, after the game ticks 10, 16, 22 and 40: each time in the
fourth game tick of a step that changes the majority (to 110, 010, 011 and 001). -/
theorem trace :
    after lit schedule circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
      20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42,
      43, 44, 45, 46, 47, 48] =
        List.replicate 9 (some false) ++ List.replicate 6 (some true) ++
          List.replicate 6 (some false) ++ List.replicate 18 (some true) ++
          List.replicate 9 (some false) ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 48
  rw [state_run]
  circuit_decide

assert_standard_axioms trace

/-- **Back to the start.** After the whole round the blocks are those the circuit was built with
and the level is at rest. -/
theorem back_to_start :
    (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [state_run]
  circuit_decide

assert_standard_axioms back_to_start

end Redstone.Theorems.Logic.Majority3
