import RedstoneProps.ComparatorDelayIsTwoTicks.Common
import RedstoneProps.RepeaterLatchFollowsAndHolds.Observe

/-!
# Signal strength to four binary bits

A dropper holds items; a comparator reads how full it is, a strength `s` from 0 to 15, and
the circuit writes `s` in binary: the comparators `W8`, `W4`, `W2` are on for the bits worth 8,
4 and 2, and a lamp is lit for the bit worth 1. It is the conversion that the
signal-strength ladder of `Ladder.lean` and `Thermometer.lean` leaves out.

The circuit takes the bits off from the top, by subtraction. Each stage gets a remainder `r`
in a piece of dust `Q`, finds its bit, and passes `r` less the value of the bit on to the
next stage. Every number below is a strength, every comparator reads the block behind it, and
"side" is what points at its side.

* **Stage 8** (`r = s`, from 0 to 15). `B8` reads `s` in compare mode with 8 at its side: it
  emits `s` when `s ≥ 8` and nothing otherwise. `V8` subtracts that from a composter's 8, and
  `W8` subtracts `V8` from another composter's 8: `W8 = 8` exactly when `s ≥ 8` (**bit 3**),
  else 0. `F8` emits `s - W8` into the next stage, through a piece of dust that also brings
  `W8` to the side of `F8`.
* **Stage 4** (`r` from 0 to 7) and **stage 2** (`r` from 0 to 3), with `c` = 4 and 2. `t`
  reads a composter of level `2c` with the dust `Q` at its side: `2c - r`. `W` reads a
  composter of level `c` in compare mode with `t` at its side, so it emits `c` exactly when
  `2c - r ≤ c`, that is when `r ≥ c` (**the bit**). `F` reads `Q` with `W` at its side and
  emits `r - c·bit` into the next piece of dust.
* What is left, 0 or 1, is **bit 0**; the last piece of dust shows it on a lamp.

The input: the dropper is read by a comparator `G` in subtract mode with a block of redstone at
its side, so `G` is off whatever the dropper holds. Removing that block (`.set gate .AIR`) lets
`s` through. The constants are composters of levels 8, 4 and 2 (and one comparator that
reads a composter of level 8, `K8`, for the side of `B8`).

```
y = 1, seen from above, x to the right (z = -3 at the top):

        x = -2  -1   0   1   2   3   4   5   6   7
z = -3:                  c8
z = -2:         c8   V8  W8              c2
z = -1:     c8  K8   B8  d       c4  t2  W2
z =  0:     P   G    Q0  F8  Q1  F4  Q2  F2  Q3  L
z =  1:         R        c8  t4  W4
z =  2:                          c4
```

`P`: the dropper. `R`: the block of redstone that closes the gate. `Q0`..`Q3` and `d`: redstone
dust. `cK`: a composter of level `K`.
`L`: the lamp of bit 0. `G`, `F8`, `F4`, `F2`, `t4`, `t2`, `V8`, `K8` read west; `B8` reads
south; `W8`, `W2` read north; `W4` reads south. The layout is this file's own.

What is proved, about the real rules of the model:

* For every strength `s` from 0 to 15 there is a level `circuit s`, the same circuit with a
  dropper that holds `count s` pieces of cobblestone, as many as the comparator needs to read
  `s`. Each is at rest as built, all bits off (`all_rest`).
* `encodes`: **for all sixteen strengths**, thirty game ticks after the gate is opened `G` emits
  `s`, the three comparators and the lamp show the four bits of `s`, every comparator is in
  its place, the level is at rest, and the model has reached no bound; and so for ever.

The arithmetic of each stage is the formula of the comparator (`Comparator.output`,
`formal/RedstoneProps/RedstoneProps/ComparatorOutputIsClosedForm.lean`); here it is checked, on the
level, for every input the circuit can get.

Checked on its own, the file takes 128 s of processor time,
107 s of it in the kernel (sixteen runs of thirty game ticks, each starting from a level of its
own), and 1.8 GB.

## Not proved here

* A strength that changes while the circuit holds another: every run starts from the closed
  gate. A falling strength goes through the same stages, but is not followed here.
* What the bits show while the stages settle (they can pass through other values: the run
  is read when it is at rest; the slowest strength, 10, takes 27 game ticks).
* Strengths given in another way than by a container (for example, a line of dust): the
  first stage reads the comparator `G`, whatever it reads.
-/

set_option Elab.async false

namespace Redstone.Theorems.Analog.Encoder

open Redstone.Theorems.Memory (comparatorAt? lampAt?)

/-- A comparator. -/
def cmp (f : HorizontalDirection) (m : ComparatorMode) (on : Bool := false) : Block :=
  .comparator ⟨f, m, on⟩

/-- A composter of level `k`. -/
def composter (k : Fin 9) : Block := .composter ⟨k⟩

/-- The dropper that holds the input. -/
def dropper : Pos := ⟨-2, 1, 0⟩

/-- The comparator that reads the dropper. -/
def g : Pos := ⟨-1, 1, 0⟩

/-- The block of redstone that keeps `g` off until it is removed. -/
def gate : Pos := ⟨-1, 1, 1⟩

/-- `W8`, on for the bit worth 8. -/
def w8 : Pos := ⟨1, 1, -2⟩

/-- `W4`, on for the bit worth 4. -/
def w4 : Pos := ⟨3, 1, 1⟩

/-- `W2`, on for the bit worth 2. -/
def w2 : Pos := ⟨5, 1, -1⟩

/-- The lamp of the bit worth 1. -/
def lamp1 : Pos := ⟨7, 1, 0⟩

/-- The comparators of the circuit. -/
def comparators : List Pos :=
  [g, ⟨1, 1, 0⟩, ⟨0, 1, -1⟩, ⟨-1, 1, -1⟩, ⟨0, 1, -2⟩, w8, ⟨3, 1, 0⟩, w4, ⟨2, 1, 1⟩,
    ⟨5, 1, 0⟩, w2, ⟨4, 1, -1⟩]

/-- The blocks of the circuit, the dropper empty, the gate closed. -/
def cells : List (Pos × Block) :=
  floor [-2, -1, 0, 1, 2, 3, 4, 5, 6, 7] [-3, -2, -1, 0, 1, 2] ++ [
    (dropper, .dropper ⟨.up, false⟩), (g, cmp .west .subtract),
    (gate, .plain .redstone_block),
    -- stage 8
    (⟨0, 1, 0⟩,
      blk% "minecraft:redstone_wire[east=side,north=side,power=0,south=none,west=side]"),
    (⟨1, 1, 0⟩, cmp .west .subtract), (⟨0, 1, -1⟩, cmp .south .compare),
    (⟨-1, 1, -1⟩, cmp .west .compare true), (⟨-2, 1, -1⟩, composter 8),
    (⟨0, 1, -2⟩, cmp .west .subtract true), (⟨-1, 1, -2⟩, composter 8),
    (w8, cmp .north .subtract), (⟨1, 1, -3⟩, composter 8),
    (⟨1, 1, -1⟩,
      blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=side,west=side]"),
    -- stage 4
    (⟨2, 1, 0⟩,
      blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=side,west=side]"),
    (⟨3, 1, 0⟩, cmp .west .subtract), (w4, cmp .south .compare), (⟨3, 1, 2⟩, composter 4),
    (⟨2, 1, 1⟩, cmp .west .subtract true), (⟨1, 1, 1⟩, composter 8)] ++ [
    -- stage 2
    (⟨4, 1, 0⟩,
      blk% "minecraft:redstone_wire[east=side,north=side,power=0,south=none,west=side]"),
    (⟨5, 1, 0⟩, cmp .west .subtract), (w2, cmp .north .compare), (⟨5, 1, -2⟩, composter 2),
    (⟨4, 1, -1⟩, cmp .west .subtract true), (⟨3, 1, -1⟩, composter 4),
    -- bit 0
    (⟨6, 1, 0⟩,
      blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
    (lamp1, .redstoneLamp ⟨false⟩)]

/-- The slots of a dropper with `n` pieces of cobblestone, in full stacks from the first slot. -/
def items (n : ℕ) : Inventory :=
  (List.range 9).map fun i =>
    if 64 * (i + 1) ≤ n then .of "minecraft:cobblestone" 64
    else if 64 * i < n then .of "minecraft:cobblestone" (n - 64 * i) else ItemStack.empty

/-- How many pieces of cobblestone make a dropper read `s`: the fewest that do. -/
def count : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 42 | 3 => 83 | 4 => 124 | 5 => 165 | 6 => 206 | 7 => 247 | 8 => 288
  | 9 => 330 | 10 => 371 | 11 => 412 | 12 => 453 | 13 => 494 | 14 => 535 | _ => 576

/-- The circuit with `count s` pieces of cobblestone in the dropper, at rest with the gate
closed: the constant comparators emit 8 (`K8`, `V8`), 8 (`t4`) and 4 (`t2`). -/
def circuit (s : ℕ) : Level :=
  .ofCells cells
    [(dropper, .dropper { items := items (count s) }), (⟨-1, 1, -1⟩, .comparator { output := 8 }),
      (⟨0, 1, -2⟩, .comparator { output := 8 }), (⟨2, 1, 1⟩, .comparator { output := 8 }),
      (⟨4, 1, -1⟩, .comparator { output := 4 })]

/-- The gate is opened; thirty game ticks. -/
def schedule : Schedule := .first [.set gate .AIR] 30

/-- What is read off a level: the strength `G` emits, then the bits worth 8, 4, 2 (whether
`W8`, `W4`, `W2` are on) and 1 (whether the lamp is lit). -/
def reading (l : Level) : Option ℕ × Option Bool × Option Bool × Option Bool × Option Bool :=
  (emitted l g, comparatorAt? l w8, comparatorAt? l w4, comparatorAt? l w2, lampAt? l lamp1)

/-- Moving the clock on does not change the reading. -/
theorem reading_advance (l : Level) (n : ℕ) : reading (l.advance n) = reading l := by
  simp only [reading, comparatorAt?, lampAt?, Level.blockAt_advance, emitted_advance]

assert_standard_axioms reading_advance

/-- The bits of `s` as `reading` shows them. -/
def bits (s : ℕ) : Option ℕ × Option Bool × Option Bool × Option Bool × Option Bool :=
  (some s, some (s / 8 % 2 = 1), some (s / 4 % 2 = 1), some (s / 2 % 2 = 1), some (s % 2 = 1))

/-- All twelve comparators are in their places. -/
def inPlace (l : Level) : Bool := comparators.all fun p => (comparatorAt? l p).isSome

/-- The levels for the sixteen strengths. -/
def circuit0 : Level := circuit 0
def circuit1 : Level := circuit 1
def circuit2 : Level := circuit 2
def circuit3 : Level := circuit 3
def circuit4 : Level := circuit 4
def circuit5 : Level := circuit 5
def circuit6 : Level := circuit 6
def circuit7 : Level := circuit 7
def circuit8 : Level := circuit 8
def circuit9 : Level := circuit 9
def circuit10 : Level := circuit 10
def circuit11 : Level := circuit 11
def circuit12 : Level := circuit 12
def circuit13 : Level := circuit 13
def circuit14 : Level := circuit 14
def circuit15 : Level := circuit 15

checkpoints run0 := schedule from circuit0
checkpoints run1 := schedule from circuit1
checkpoints run2 := schedule from circuit2
checkpoints run3 := schedule from circuit3
checkpoints run4 := schedule from circuit4
checkpoints run5 := schedule from circuit5
checkpoints run6 := schedule from circuit6
checkpoints run7 := schedule from circuit7
checkpoints run8 := schedule from circuit8
checkpoints run9 := schedule from circuit9
checkpoints run10 := schedule from circuit10
checkpoints run11 := schedule from circuit11
checkpoints run12 := schedule from circuit12
checkpoints run13 := schedule from circuit13
checkpoints run14 := schedule from circuit14
checkpoints run15 := schedule from circuit15

/-- What `encodes` says about the strength `s` and the level after the run from `l`: the
reading is the bits of `s`, every comparator is in its place, the level is at rest, and the
model has reached no bound. -/
def Encodes (s : ℕ) (l : Level) : Prop :=
  reading l = bits s ∧ inPlace l = true ∧ l.Quiescent ∧ l.overflow = false

/-- The level of every strength is at rest as built, with all bits off and `G` off. -/
theorem all_rest :
    [circuit0, circuit1, circuit2, circuit3, circuit4, circuit5, circuit6, circuit7, circuit8,
        circuit9, circuit10, circuit11, circuit12, circuit13, circuit14, circuit15].all
      (fun l => decide l.Quiescent && reading l == bits 0 && inPlace l) = true := by
  circuit_decide

assert_standard_axioms all_rest

theorem encodes0 : Encodes 0 (rules.runSchedule schedule circuit0) := by
  rw [run0_run]; unfold Encodes; circuit_decide
theorem encodes1 : Encodes 1 (rules.runSchedule schedule circuit1) := by
  rw [run1_run]; unfold Encodes; circuit_decide
theorem encodes2 : Encodes 2 (rules.runSchedule schedule circuit2) := by
  rw [run2_run]; unfold Encodes; circuit_decide
theorem encodes3 : Encodes 3 (rules.runSchedule schedule circuit3) := by
  rw [run3_run]; unfold Encodes; circuit_decide
theorem encodes4 : Encodes 4 (rules.runSchedule schedule circuit4) := by
  rw [run4_run]; unfold Encodes; circuit_decide
theorem encodes5 : Encodes 5 (rules.runSchedule schedule circuit5) := by
  rw [run5_run]; unfold Encodes; circuit_decide
theorem encodes6 : Encodes 6 (rules.runSchedule schedule circuit6) := by
  rw [run6_run]; unfold Encodes; circuit_decide
theorem encodes7 : Encodes 7 (rules.runSchedule schedule circuit7) := by
  rw [run7_run]; unfold Encodes; circuit_decide
theorem encodes8 : Encodes 8 (rules.runSchedule schedule circuit8) := by
  rw [run8_run]; unfold Encodes; circuit_decide
theorem encodes9 : Encodes 9 (rules.runSchedule schedule circuit9) := by
  rw [run9_run]; unfold Encodes; circuit_decide
theorem encodes10 : Encodes 10 (rules.runSchedule schedule circuit10) := by
  rw [run10_run]; unfold Encodes; circuit_decide
theorem encodes11 : Encodes 11 (rules.runSchedule schedule circuit11) := by
  rw [run11_run]; unfold Encodes; circuit_decide
theorem encodes12 : Encodes 12 (rules.runSchedule schedule circuit12) := by
  rw [run12_run]; unfold Encodes; circuit_decide
theorem encodes13 : Encodes 13 (rules.runSchedule schedule circuit13) := by
  rw [run13_run]; unfold Encodes; circuit_decide
theorem encodes14 : Encodes 14 (rules.runSchedule schedule circuit14) := by
  rw [run14_run]; unfold Encodes; circuit_decide
theorem encodes15 : Encodes 15 (rules.runSchedule schedule circuit15) := by
  rw [run15_run]; unfold Encodes; circuit_decide

/-- **The encoder, for all sixteen strengths.** When the gate of the circuit whose dropper
reads `s` is opened, then after thirty game ticks `G` emits `s`, `W8`, `W4`, `W2` and the lamp show
the four bits of `s`, every comparator is in its place, the level is at rest, and the model
has reached no bound. -/
theorem encodes (s : Fin 16) :
    Encodes s (rules.runSchedule schedule (circuit s)) := by
  fin_cases s
  exacts [encodes0, encodes1, encodes2, encodes3, encodes4, encodes5, encodes6, encodes7,
    encodes8, encodes9, encodes10, encodes11, encodes12, encodes13, encodes14, encodes15]

assert_standard_axioms encodes

/-- **And for ever**: the level the run ends in is at rest, so nothing changes after it. -/
theorem encodes_for_ever (s : Fin 16) (n : ℕ) :
    reading (rules.steps n (rules.runSchedule schedule (circuit s))) = bits s := by
  have h := encodes s
  rw [rules.steps_of_quiescent h.2.2.1, reading_advance]
  exact h.1

assert_standard_axioms encodes_for_ever

end Redstone.Theorems.Analog.Encoder
