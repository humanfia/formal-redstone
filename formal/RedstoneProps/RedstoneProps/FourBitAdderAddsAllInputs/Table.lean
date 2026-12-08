import RedstoneProps.FourBitAdderAddsAllInputs.Row00C0
import RedstoneProps.FourBitAdderAddsAllInputs.Row00C1
import RedstoneProps.FourBitAdderAddsAllInputs.Row01C0
import RedstoneProps.FourBitAdderAddsAllInputs.Row01C1
import RedstoneProps.FourBitAdderAddsAllInputs.Row02C0
import RedstoneProps.FourBitAdderAddsAllInputs.Row02C1
import RedstoneProps.FourBitAdderAddsAllInputs.Row03C0
import RedstoneProps.FourBitAdderAddsAllInputs.Row03C1
import RedstoneProps.FourBitAdderAddsAllInputs.Row04C0
import RedstoneProps.FourBitAdderAddsAllInputs.Row04C1
import RedstoneProps.FourBitAdderAddsAllInputs.Row05C0
import RedstoneProps.FourBitAdderAddsAllInputs.Row05C1
import RedstoneProps.FourBitAdderAddsAllInputs.Row06C0
import RedstoneProps.FourBitAdderAddsAllInputs.Row06C1
import RedstoneProps.FourBitAdderAddsAllInputs.Row07C0
import RedstoneProps.FourBitAdderAddsAllInputs.Row07C1
import RedstoneProps.FourBitAdderAddsAllInputs.Row08C0
import RedstoneProps.FourBitAdderAddsAllInputs.Row08C1
import RedstoneProps.FourBitAdderAddsAllInputs.Row09C0
import RedstoneProps.FourBitAdderAddsAllInputs.Row09C1
import RedstoneProps.FourBitAdderAddsAllInputs.Row10C0
import RedstoneProps.FourBitAdderAddsAllInputs.Row10C1
import RedstoneProps.FourBitAdderAddsAllInputs.Row11C0
import RedstoneProps.FourBitAdderAddsAllInputs.Row11C1
import RedstoneProps.FourBitAdderAddsAllInputs.Row12C0
import RedstoneProps.FourBitAdderAddsAllInputs.Row12C1
import RedstoneProps.FourBitAdderAddsAllInputs.Row13C0
import RedstoneProps.FourBitAdderAddsAllInputs.Row13C1
import RedstoneProps.FourBitAdderAddsAllInputs.Row14C0
import RedstoneProps.FourBitAdderAddsAllInputs.Row14C1
import RedstoneProps.FourBitAdderAddsAllInputs.Row15C0
import RedstoneProps.FourBitAdderAddsAllInputs.Row15C1

/-!
# The truth table of the 4-bit ripple-carry adder: all 512 inputs

The adder is `FourBitAdder.circuit` of `formal/RedstoneProps/RedstoneProps/FourBitAdderAdds.lean`:
four full adders of torches in a row, 227 blocks, nine levers and five lamps; the layout is
described there and in `formal/RedstoneProps/RedstoneProps/HalfAdderAdds/Cell.lean`. The files of
the arithmetic entries of `formal/RedstoneProps` prove ten of its 512 inputs. This file proves all
of them, by exhaustive evaluation: each of the 512 inputs is its own run from the circuit at rest,
followed game tick by game tick until the level is at rest again (`Row00C0.lean` to
`Row15C1.lean`, sixteen runs each, written by the command `adder_row` of `Case.lean`). There
is no shorter way as the proof foundation stands: it has no frame rule
(`formal/RedstoneProps/RedstoneProps/QuiescentLevelStaysForever/Translate.lean`), so a circuit made
of proved parts is evaluated as a whole.

What is proved, about the real rules of the model:

* `adds`: for all `a b : Fin 16` and `c : Bool`, the levers of the bits of `a` and `b` that are
  set, and the lever of the carry in if `c` is set, are used on the circuit at rest. After 31
  game ticks, and after any number of game ticks more, the five lamps show `a + b + c` in
  binary, the level is at rest, and the model has reached no bound.
* `adds_for_ever`: the same, said with `rules.steps`: from the level after 31 game ticks, any
  number of game ticks leave the lamps at `a + b + c`.
* `settles_canonical`: after these 31 game ticks every block of the level is the block of
  `settled a b c` (`Settled.lean`), a level written down from the input alone: each torch,
  repeater, lamp and piece of dust of a full adder is a Boolean function of its two bits and
  the carry into it, and the carry is that of the addition of numbers. So the state the adder
  comes to rest in does not depend on how the signals raced on the way.
* `settled_zero`: the canonical level of `0 + 0` is the circuit as built.
* `adds_of_ten`: `FourBitAdder.Adds a b c n`, the statement of the ten inputs of
  the arithmetic entries of `formal/RedstoneProps`, for every input.

What is **not** proved here:

* Inputs given in any other way than all levers before the same game tick on the circuit at
  rest with all levers off: a lever used while a carry is on its way, or a sequence of inputs.
  `Flips.lean` has the single levers used on canonical levels, as far as it goes; a sequence
  of them does not follow, because the level after a run is the canonical level only in its
  blocks: it remembers when its torches last switched (`Level.recentTorchToggles`, by which a
  torch that switches too often burns out), and the canonical level has no such memory.
* Anything about the level between game tick 1 and game tick 31 beyond what the files of
  the arithmetic entries of `formal/RedstoneProps` say for their inputs. The checkpoints of every
  run are in the row files (`run_a_b_c_k`), and nothing is stated about them.
-/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

open Redstone.Theorems.Arithmetic Redstone.Theorems.Arithmetic.FourBitAdder

/-- The canonical level of the input with all levers off is the circuit as built. -/
theorem settled_zero : settled 0 0 false = circuit :=
  Level.eq_of_beqBlocks (by circuit_decide)

assert_standard_axioms settled_zero

/-- All 512 rows, with natural numbers below 16. -/
theorem sums (a b : ℕ) (ha : a < 16) (hb : b < 16) (c : Bool) (n : ℕ) : Sums a b c n := by
  interval_cases a <;> cases c
  exacts [row_0_0 b hb n, row_0_1 b hb n, row_1_0 b hb n, row_1_1 b hb n, row_2_0 b hb n,
    row_2_1 b hb n, row_3_0 b hb n, row_3_1 b hb n, row_4_0 b hb n, row_4_1 b hb n,
    row_5_0 b hb n, row_5_1 b hb n, row_6_0 b hb n, row_6_1 b hb n, row_7_0 b hb n,
    row_7_1 b hb n, row_8_0 b hb n, row_8_1 b hb n, row_9_0 b hb n, row_9_1 b hb n,
    row_10_0 b hb n, row_10_1 b hb n, row_11_0 b hb n, row_11_1 b hb n, row_12_0 b hb n,
    row_12_1 b hb n, row_13_0 b hb n, row_13_1 b hb n, row_14_0 b hb n, row_14_1 b hb n,
    row_15_0 b hb n, row_15_1 b hb n]

assert_standard_axioms sums

/-- **The 4-bit adder adds, for all 512 inputs.** When the levers of the bits of `a` and `b`
that are set, and the lever of the carry in if `c` is set, are used on the circuit at rest,
then after 31 game ticks, and after any number `n` of game ticks more, the five lamps show the
number `a + b + c` in binary (each lamp is in its place, lit or dark as its bit says), the level
is at rest, and the model has reached no bound. -/
theorem adds (a b : Fin 16) (c : Bool) (n : ℕ) :
    LampsShow (rules.runSchedule (.first (inputs a b c) (31 + n)) circuit) lamps
        (a + b + c.toNat) ∧
      (rules.runSchedule (.first (inputs a b c) (31 + n)) circuit).Quiescent ∧
      (rules.runSchedule (.first (inputs a b c) (31 + n)) circuit).overflow = false :=
  have h := sums a b a.isLt b.isLt c n
  ⟨h.shows, h.quiescent, h.overflow⟩

assert_standard_axioms adds

/-- **The sum stays for ever**, said with game ticks: `m` game ticks after the 31 of the run,
whatever `m`, the lamps show `a + b + c` and the model has reached no bound. -/
theorem adds_for_ever (a b : Fin 16) (c : Bool) (m : ℕ) :
    LampsShow (rules.steps m (rules.runSchedule (.first (inputs a b c) 31) circuit)) lamps
        (a + b + c.toNat) ∧
      (rules.steps m (rules.runSchedule (.first (inputs a b c) 31) circuit)).overflow =
        false := by
  have h : Rests (rules.runSchedule (.first (inputs a b c) 31) circuit) a b c
      (a + b + c.toNat) := sums a b a.isLt b.isLt c 0
  rw [Rules.steps_of_quiescent rules h.quiescent, lampsShow_advance, Level.overflow_advance]
  exact ⟨h.shows, h.overflow⟩

assert_standard_axioms adds_for_ever

/-- **The adder comes to rest in the canonical level of its input.** After the 31 game ticks,
and after any number of game ticks more, every block of the level is the block of
`settled a b c`, the level written down from the input alone. -/
theorem settles_canonical (a b : Fin 16) (c : Bool) (n : ℕ) :
    (rules.runSchedule (.first (inputs a b c) (31 + n)) circuit).world =
      (settled a b c).world :=
  (sums a b a.isLt b.isLt c n).world

assert_standard_axioms settles_canonical

/-- The statement of the ten inputs of the arithmetic entries of `formal/RedstoneProps`, for every
input. -/ theorem adds_of_ten (a b : Fin 16) (c : Bool) (n : ℕ) : Adds a b c n :=
  have h := sums a b a.isLt b.isLt c n
  ⟨h.shows, h.overflow⟩

assert_standard_axioms adds_of_ten

end Redstone.Exhaustive.FourBitAdder
