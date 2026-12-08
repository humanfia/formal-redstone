import RedstoneProps.RepeaterLatchFollowsAndHolds.Observe

/-!
# A RAM of two words of two bits

Four repeater latches hold two words of two bits. A write-enable lever `WE`, one address lever
`A`, two data levers `D0` and `D1`, and two lamps that show the word the address selects:

* **Store.** Each bit is a repeater latch (`RepeaterLatch.lean`) whose input is the data lever of
  its bit. A repeater is locked when a powered repeater points into either of its sides, so
  each latch has two lock repeaters: one carries `not WE`, the other carries "the address is
  not this word" (`A` for word 0, `not A` for word 1). A latch is open only while `WE` is on
  and `A` selects its word; then it copies its data lever, and when either lock comes back it
  holds.
* **Read.** Each bit has a 2-to-1 multiplexer of two subtracting comparators: the one behind
  the latch of word 0 subtracts `A`, the one behind the latch of word 1 subtracts `not A`. Both
  feed the lamp of the bit through a repeater each, so the lamp shows the bit of the word that
  `A` selects.

There is no redstone dust in the circuit. The signals travel on lines of repeaters: `A` and
`not A` run along the two long sides, `not WE` along a line under the middle, and the data
levers sit between the two latches of their bit, which read them through a repeater each.

```
y = 1, seen from above, x to the right (y = 0 under it holds the write-enable line)

z = -2  .  B  <  A0 <  <  <  B  <  A1 <  B  .
z = -1  .  v  .  v  .  .  .  v  .  v  .  ^  .
z =  0  B  C  <  M  B  .  B  C  <  M  B  ^  .
z =  1  v  .  .  ^  ^  .  v  .  .  ^  ^  ^  .
z =  2  L  .  .  T  D0 .  L  .  .  T  D1 E  a
z =  3  ^  .  .  v  v  .  ^  .  .  v  v  v  .
z =  4  B  C  <  M  B  .  B  C  <  M  B  v  .
z =  5  .  ^  .  ^  .  .  .  ^  .  ^  .  B  .
z =  6  .  B  <  N0 <  <  <  B  <  N1 <  t  .
x =     -3 -2 -1 0  1  2  3  4  5  6  7  8  9
```

`M`: the four latches (pointing west); `C`: subtracting comparators (pointing west); `<`, `v`,
`^`: repeaters pointing west, south, north; `L`: the two lamps (bit 0 left, bit 1 right); `T`:
torches on the write-enable stones (`not WE`); `D0`, `D1`: stone with the data levers on top;
`E`: stone with the address lever `a` on its east side; `t`: a torch on the south side of the
stone north of it (`not A`); `A0`, `A1`: stone powered by `A`; `N0`, `N1`: stone powered by
`not A`; `B`: stone.

Word 0 is the row `z = 0`, word 1 the row `z = 4`; bit 0 is the column `x = 0`, bit 1 the
column `x = 6`. The lock repeaters at `z = 1` and `z = 3` read the torches `T` (`not WE`); the
ones at `z = -1` and `z = 5` read `A0, A1` (`A`) and `N0, N1` (`not A`). The write-enable lever
is on the west side of the stone `(0, 0, 2)` under the left torch `T`; five repeaters at
`y = 0` carry it to the stone `(6, 0, 2)` under the right one. The layout is this file's own:
the repeater-latch memory cell is a common community idea, the arrangement of the cells, the
locks and the lines is not taken from a published design.

What is proved, about the real rules of the model:

* `circuit_quiescent`: the level as built, with all levers off and both words 0, is at rest.
* **The write and read table** (`write_one` to `write_eight`, and `table`): eight writes, each
  word written with each of the four values, alternating between the words (word 0 gets 1, 3,
  2, 0 and word 1 gets 2, 1, 3, 0). Before each write the address and data levers are set and
  the circuit comes to rest: the lamps then show what the selected word holds, which for every
  write but the first is the word the write before did *not* touch, so that word is read back
  unchanged. Then `WE` is switched on for 20 game ticks and off again: at rest after it, the
  lamps show the value just written, and the four latches hold exactly the two words.
* **Changing the data or the address with `WE` off writes nothing**: every one of the levels at
  rest before a write has the words of the write before.
* `back_to_start`: after the eight writes and a last use of the address lever, the blocks are
  those the circuit started with, and it is at rest; `stays` says so for ever.

* **Timing** (`write_timing`): when `WE` is used before game tick `k`, the bit-0 latch of the
  selected word switches in game tick `k + 5` and the bit-1 latch in game tick `k + 15`, ten
  game ticks later (the five repeaters of the write-enable line).

The lamps follow a change of the address within 30 game ticks in the runs above (the line of
`not A` to bit 0 is the longest); the 40 game ticks before each write allow for it, and it is
not stated as a theorem of its own.

The level is loaded raw, with all levers off; it is the state the circuit settles into when
its blocks are placed one by one.
-/

set_option Elab.async false

namespace Redstone.Theorems.Memory.Ram2x2

/-- The write-enable lever, on the west side of the stone under the left torch. -/
def leverWE : Pos := ⟨-1, 0, 2⟩

/-- The address lever, on the east side of the stone `E`. -/
def leverA : Pos := ⟨9, 1, 2⟩

/-- The data lever of bit 0, on top of `D0`. -/
def leverD0 : Pos := ⟨1, 2, 2⟩

/-- The data lever of bit 1, on top of `D1`. -/
def leverD1 : Pos := ⟨7, 2, 2⟩

/-- The latch of bit 0 of word 0. -/
def latch00 : Pos := ⟨0, 1, 0⟩

/-- The latch of bit 1 of word 0. -/
def latch01 : Pos := ⟨6, 1, 0⟩

/-- The latch of bit 0 of word 1. -/
def latch10 : Pos := ⟨0, 1, 4⟩

/-- The latch of bit 1 of word 1. -/
def latch11 : Pos := ⟨6, 1, 4⟩

/-- The lamp of bit 0. -/
def lamp0 : Pos := ⟨-3, 1, 2⟩

/-- The lamp of bit 1. -/
def lamp1 : Pos := ⟨3, 1, 2⟩

/-- The stone blocks: the two write-enable blocks, the blocks of the signal lines, and the
blocks that repeaters, comparators and torches stand on. -/
def stones : List Pos := [
  ⟨0, 0, 2⟩, ⟨6, 0, 2⟩, ⟨1, -1, 2⟩, ⟨2, -1, 2⟩, ⟨3, -1, 2⟩, ⟨4, -1, 2⟩, ⟨5, -1, 2⟩, ⟨0, 0, 0⟩,
  ⟨0, 0, 4⟩, ⟨6, 0, 0⟩, ⟨6, 0, 4⟩, ⟨0, 0, 1⟩, ⟨0, 0, 3⟩, ⟨6, 0, 1⟩, ⟨6, 0, 3⟩, ⟨0, 0, -1⟩,
  ⟨6, 0, -1⟩, ⟨0, 0, 5⟩, ⟨6, 0, 5⟩, ⟨1, 0, 1⟩, ⟨1, 0, 3⟩, ⟨7, 0, 1⟩, ⟨7, 0, 3⟩, ⟨8, 0, 1⟩,
  ⟨8, 0, 0⟩, ⟨8, 0, -1⟩, ⟨7, 0, -2⟩, ⟨5, 0, -2⟩, ⟨4, 0, -1⟩, ⟨3, 0, -2⟩, ⟨2, 0, -2⟩, ⟨1, 0, -2⟩,
  ⟨-1, 0, -2⟩, ⟨-2, 0, -1⟩, ⟨8, 0, 3⟩, ⟨8, 0, 4⟩, ⟨7, 0, 6⟩, ⟨5, 0, 6⟩, ⟨4, 0, 5⟩, ⟨3, 0, 6⟩,
  ⟨2, 0, 6⟩, ⟨1, 0, 6⟩, ⟨-1, 0, 6⟩, ⟨-2, 0, 5⟩, ⟨5, 0, 0⟩, ⟨4, 0, 0⟩, ⟨3, 0, 1⟩, ⟨5, 0, 4⟩,
  ⟨4, 0, 4⟩, ⟨3, 0, 3⟩, ⟨-1, 0, 0⟩, ⟨-2, 0, 0⟩, ⟨-3, 0, 1⟩, ⟨-1, 0, 4⟩, ⟨-2, 0, 4⟩, ⟨-3, 0, 3⟩,
  ⟨1, 1, 2⟩, ⟨1, 1, 0⟩, ⟨1, 1, 4⟩, ⟨7, 1, 2⟩, ⟨7, 1, 0⟩, ⟨7, 1, 4⟩, ⟨8, 1, 2⟩, ⟨8, 1, -2⟩,
  ⟨6, 1, -2⟩, ⟨4, 1, -2⟩, ⟨0, 1, -2⟩, ⟨-2, 1, -2⟩, ⟨8, 1, 5⟩, ⟨6, 1, 6⟩, ⟨4, 1, 6⟩, ⟨0, 1, 6⟩,
  ⟨-2, 1, 6⟩, ⟨3, 1, 0⟩, ⟨3, 1, 4⟩, ⟨-3, 1, 0⟩, ⟨-3, 1, 4⟩]

/-- Everything that is not stone, as the circuit settles with all levers off. -/
def parts : List (Pos × Block) := [
  (⟨1, 0, 2⟩,
    blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨2, 0, 2⟩,
    blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨3, 0, 2⟩,
    blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨4, 0, 2⟩,
    blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨5, 0, 2⟩,
    blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"),
  (⟨0, 1, 2⟩,
    blk% "minecraft:redstone_torch[lit=true]"),
  (⟨6, 1, 2⟩,
    blk% "minecraft:redstone_torch[lit=true]"),
  (⟨0, 1, 0⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=true,powered=false]"),
  (⟨0, 1, 4⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=true,powered=false]"),
  (⟨6, 1, 0⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=true,powered=false]"),
  (⟨6, 1, 4⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=true,powered=false]"),
  (⟨0, 1, 1⟩,
    blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨0, 1, 3⟩,
    blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=true]"),
  (⟨6, 1, 1⟩,
    blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨6, 1, 3⟩,
    blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=true]"),
  (⟨0, 1, -1⟩,
    blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨6, 1, -1⟩,
    blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨0, 1, 5⟩,
    blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨6, 1, 5⟩,
    blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨1, 1, 1⟩,
    blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨1, 1, 3⟩,
    blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨7, 1, 1⟩,
    blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨7, 1, 3⟩,
    blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨8, 1, 1⟩,
    blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨8, 1, 0⟩,
    blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨8, 1, -1⟩,
    blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨7, 1, -2⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨5, 1, -2⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨4, 1, -1⟩,
    blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨3, 1, -2⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨2, 1, -2⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨1, 1, -2⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨-1, 1, -2⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨-2, 1, -1⟩,
    blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨8, 1, 3⟩,
    blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨8, 1, 4⟩,
    blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨8, 1, 6⟩,
    blk% "minecraft:redstone_wall_torch[facing=south,lit=true]"),
  (⟨7, 1, 6⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨5, 1, 6⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨4, 1, 5⟩,
    blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨3, 1, 6⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨2, 1, 6⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨1, 1, 6⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨-1, 1, 6⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=true]"),
  (⟨-2, 1, 5⟩,
    blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
  (⟨5, 1, 0⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨4, 1, 0⟩,
    blk% "minecraft:comparator[facing=east,mode=subtract,powered=false]"),
  (⟨3, 1, 1⟩,
    blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨5, 1, 4⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨4, 1, 4⟩,
    blk% "minecraft:comparator[facing=east,mode=subtract,powered=false]"),
  (⟨3, 1, 3⟩,
    blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨3, 1, 2⟩,
    blk% "minecraft:redstone_lamp[lit=false]"),
  (⟨-1, 1, 0⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨-2, 1, 0⟩,
    blk% "minecraft:comparator[facing=east,mode=subtract,powered=false]"),
  (⟨-3, 1, 1⟩,
    blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
  (⟨-1, 1, 4⟩,
    blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
  (⟨-2, 1, 4⟩,
    blk% "minecraft:comparator[facing=east,mode=subtract,powered=false]"),
  (⟨-3, 1, 3⟩,
    blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]"),
  (⟨-3, 1, 2⟩,
    blk% "minecraft:redstone_lamp[lit=false]"),
  (⟨-1, 0, 2⟩,
    blk% "minecraft:lever[face=wall,facing=west,powered=false]"),
  (⟨9, 1, 2⟩,
    blk% "minecraft:lever[face=wall,facing=east,powered=false]"),
  (⟨1, 2, 2⟩,
    blk% "minecraft:lever[face=floor,facing=north,powered=false]"),
  (⟨7, 2, 2⟩,
    blk% "minecraft:lever[face=floor,facing=north,powered=false]")]

/-- The RAM with all levers off and both words 0. -/
def circuit : Level := .ofCells (stones.map (·, .plain .stone) ++ parts)

/-- The levers in `ps` are used. -/
def useAll (ps : List Pos) : List Input := ps.map fun p => .use p .up

/-- One write, 90 game ticks: the levers `ps` (address and data) are used and 40 game ticks
pass; `WE` is switched on for 20 game ticks and off for 30. -/
def write (ps : List Pos) : Schedule :=
  .first (useAll ps) 40 ++ .first [.use leverWE .up] 20 ++ .first [.use leverWE .up] 30

/-- Eight writes, 720 game ticks, and the address lever back off, 40 more. The writes are
word 0 := 1, word 1 := 2, word 0 := 3, word 1 := 1, word 0 := 2, word 1 := 3, word 0 := 0,
word 1 := 0; `WE` is switched on before game ticks 41, 131, 221, ..., 671. -/
def schedule : Schedule :=
  write [leverD0] ++ write [leverA, leverD0, leverD1] ++ write [leverA, leverD0] ++
    write [leverA, leverD1] ++ write [leverA, leverD0, leverD1] ++ write [leverA, leverD0] ++
    write [leverA, leverD0, leverD1] ++ write [leverA] ++ .first [.use leverA .up] 40

checkpoints state := schedule from circuit

/-- A latch holds 1 when it is powered. -/
def latchBit (l : Level) (p : Pos) : Option ℕ := (repeaterAt? l p).map fun s => s.1.toNat

/-- What the RAM shows and holds: the number on the two lamps (bit 0 plus twice bit 1), and the
numbers held by word 0 and by word 1. `none` when one of these blocks is missing. -/
def view (l : Level) : Option (ℕ × ℕ × ℕ) := do
  let o0 ← lampAt? l lamp0
  let o1 ← lampAt? l lamp1
  let w00 ← latchBit l latch00
  let w01 ← latchBit l latch01
  let w10 ← latchBit l latch10
  let w11 ← latchBit l latch11
  pure (o0.toNat + 2 * o1.toNat, w00 + 2 * w01, w10 + 2 * w11)

/-- The levers `WE`, `A`, `D0`, `D1`. -/
def levers (l : Level) : Option Bool × Option Bool × Option Bool × Option Bool :=
  (leverAt? l leverWE, leverAt? l leverA, leverAt? l leverD0, leverAt? l leverD1)

/-- The circuit as built is at rest: the levers are off, both words hold 0, the lamps are
dark. -/
theorem circuit_quiescent :
    circuit.Quiescent ∧ view circuit = some (0, 0, 0) ∧
      levers circuit = (some false, some false, some false, some false) := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **One write.** Before game tick `t₁` the address and data levers have been set and the level
is at rest, the lamps and the words as in `before`; `WE` is used before game tick `t₁ + 1` and
again before `t₁ + 21`; after game tick `t₂ = t₁ + 50` the level is at rest again, the lamps and
the words as in `after`. Each triple is (lamps, word 0, word 1). -/
def Writes (t₁ t₂ : ℕ) (before after : ℕ × ℕ × ℕ) : Prop :=
  view (rules.runSchedule (schedule.take t₁) circuit) = some before ∧
    (rules.runSchedule (schedule.take t₁) circuit).Quiescent ∧
    view (rules.runSchedule (schedule.take t₂) circuit) = some after ∧
    (rules.runSchedule (schedule.take t₂) circuit).Quiescent ∧
    (rules.runSchedule (schedule.take t₂) circuit).overflow = false

/-- **Word 0 := 1.** `A = 0`, `D = 1`: the lamps show word 0, which holds 0; after the write it
holds 1, and word 1 still 0. -/
theorem write_one : Writes 40 90 (0, 0, 0) (1, 1, 0) := by
  unfold Writes
  rw [state_run_40, state_run_90]
  circuit_decide

assert_standard_axioms write_one

/-- **Word 1 := 2.** The address is switched to word 1, which is read back: 0. -/
theorem write_two : Writes 130 180 (0, 1, 0) (2, 1, 2) := by
  unfold Writes
  rw [state_run_130, state_run_180]
  circuit_decide

assert_standard_axioms write_two

/-- **Word 0 := 3.** Word 0 is read back: still 1. -/
theorem write_three : Writes 220 270 (1, 1, 2) (3, 3, 2) := by
  unfold Writes
  rw [state_run_220, state_run_270]
  circuit_decide

assert_standard_axioms write_three

/-- **Word 1 := 1.** Word 1 is read back: still 2. -/
theorem write_four : Writes 310 360 (2, 3, 2) (1, 3, 1) := by
  unfold Writes
  rw [state_run_310, state_run_360]
  circuit_decide

assert_standard_axioms write_four

/-- **Word 0 := 2.** Word 0 is read back: still 3. -/
theorem write_five : Writes 400 450 (3, 3, 1) (2, 2, 1) := by
  unfold Writes
  rw [state_run_400, state_run_450]
  circuit_decide

assert_standard_axioms write_five

/-- **Word 1 := 3.** Word 1 is read back: still 1. -/
theorem write_six : Writes 490 540 (1, 2, 1) (3, 2, 3) := by
  unfold Writes
  rw [state_run_490, state_run_540]
  circuit_decide

assert_standard_axioms write_six

/-- **Word 0 := 0.** Word 0 is read back: still 2. -/
theorem write_seven : Writes 580 630 (2, 2, 3) (0, 0, 3) := by
  unfold Writes
  rw [state_run_580, state_run_630]
  circuit_decide

assert_standard_axioms write_seven

/-- **Word 1 := 0.** Word 1 is read back: still 3. -/
theorem write_eight : Writes 670 720 (3, 0, 3) (0, 0, 0) := by
  unfold Writes
  rw [state_run_670, state_run_720]
  circuit_decide

assert_standard_axioms write_eight

/-- **The two bits are written ten game ticks apart.** In the fourth write (word 1 from 2 to 1,
`WE` used before game tick 311) the latch of bit 0 switches in game tick 316 and the latch of
bit 1 in game tick 326: in between, word 1 holds 3. -/
theorem write_timing :
    view (rules.runSchedule (schedule.take 315) circuit) = some (2, 3, 2) ∧
      view (rules.runSchedule (schedule.take 316) circuit) = some (2, 3, 3) ∧
      view (rules.runSchedule (schedule.take 325) circuit) = some (3, 3, 3) ∧
      view (rules.runSchedule (schedule.take 326) circuit) = some (3, 3, 1) ∧
      (rules.runSchedule (schedule.take 326) circuit).overflow = false := by
  rw [state_run_315, state_run_316, state_run_325, state_run_326]
  circuit_decide

assert_standard_axioms write_timing

/-- **The table in one statement.** The words after each of the eight writes, and the value on
the lamps before and after each: every word takes each of the values 0 to 3, and each word is
read back after the other one has been written. -/
theorem table :
    ([40, 90, 130, 180, 220, 270, 310, 360, 400, 450, 490, 540, 580, 630, 670, 720].map
        fun k => view (rules.runSchedule (schedule.take k) circuit)) =
      [some (0, 0, 0), some (1, 1, 0), some (0, 1, 0), some (2, 1, 2), some (1, 1, 2),
        some (3, 3, 2), some (2, 3, 2), some (1, 3, 1), some (3, 3, 1), some (2, 2, 1),
        some (1, 2, 1), some (3, 2, 3), some (2, 2, 3), some (0, 0, 3), some (3, 0, 3),
        some (0, 0, 0)] := by
  simp only [List.map_cons, List.map_nil]
  rw [state_run_40, state_run_90, state_run_130, state_run_180, state_run_220, state_run_270,
    state_run_310, state_run_360, state_run_400, state_run_450, state_run_490, state_run_540,
    state_run_580, state_run_630, state_run_670, state_run_720]
  circuit_decide

assert_standard_axioms table

/-- After the whole schedule the blocks and the block entities are those the circuit started
with, and the level is at rest. -/
theorem back_to_start :
    (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).blockEntities = circuit.blockEntities ∧
      (rules.runSchedule schedule circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [state_run]
  circuit_decide

assert_standard_axioms back_to_start

/-- After the schedule, the RAM holds 0 in both words and shows 0, for ever. -/
theorem stays (n : ℕ) :
    view (rules.steps n (rules.runSchedule schedule circuit)) = some (0, 0, 0) ∧
      (rules.steps n (rules.runSchedule schedule circuit)).overflow = false := by
  rw [state_run, rules.steps_of_quiescent (l := state_760) (by circuit_decide)]
  simp only [view, latchBit, lampAt?, repeaterAt?, Level.blockAt_advance,
    Level.overflow_advance]
  circuit_decide

assert_standard_axioms stays

end Redstone.Theorems.Memory.Ram2x2
