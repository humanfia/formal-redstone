import Redstone.Props.Theorems.Arithmetic.FourBitAdderMore
-- Not a dependency: this file needs 3.3 GB and the ladder 3.6 GB, and this import keeps the two
-- from being checked at the same time.
import Redstone.Props.Theorems.Analog.Ladder

/-!
# The 4-bit ripple-carry adder: every full adder sees every input

`Redstone/Props/Theorems/Arithmetic/FourBitAdder.lean` has the adder (four full adders of torches in
a row, 227 blocks; the layout is explained there), and with `FourBitAdderMore.lean` six of its
512 inputs are proved. This file proves four more, on the same level and with the same
statement (`FourBitAdder.Adds`), chosen so that the ten inputs together give **each of the four
full adders each of its eight inputs**:

| `a + b + c` | sum | what the bits 0, 1, 2, 3 see, as `(a, b, carry in)` |
|---|---|---|
| `9 + 5 + 0` | 14 | `110`, `001`, `010`, `100` |
| `6 + 5 + 0` | 11 | `010`, `100`, `110`, `001` |
| `2 + 2 + 0` | 4 | `000`, `110`, `001`, `000` |
| `0 + 15 + 1` | 16 | `011`, `011`, `011`, `011`: the carry in goes through all four bits |

The six inputs of the other two files give every bit `000`, `101` and `111`, the bits 0 and 2
`100`, the bits 1 and 3 `010`, bit 3 `110` and bit 0 `001`. `covers_every_cell` says that the
ten inputs leave none of the 32 pairs of a bit and a local input out.

**This is not the truth table, and it does not follow from this file.** Ten of the 512 inputs
are proved, each by an evaluation of the whole level. That every full adder was seen to answer
each of its eight inputs correctly, *inside the adder and in the company of some settled
states of the other three*, would give all 512 rows if a full adder's answer were known to
depend on nothing but its three inputs. That is a frame rule, which the proof foundation does
not have (`Redstone/Props/Proof/README.md`, "What is not here"): nothing proved here excludes that a
cell answers differently when its neighbours are in a state that these ten runs do not reach.
Compiled code says that the other 502 inputs are right too, which proves nothing. A covering
set that would be exhaustive under a weaker assumption (every pattern of generate, propagate
and kill over the four bits, 162 runs) costs about two hours of kernel time and was not run.

What is proved, about the real rules of the model:

* `adds`: for each of the four inputs of `proved`, the levers of the bits that are set are
  used on the circuit at rest, and from game tick 31 on, for ever, the five lamps show
  `a + b + c`.
* `ten_inputs`: the same for the ten inputs of the three files together.
* `covers_every_cell`: for every bit `i` from 0 to 3 and every `(x, y, z)`, one of the ten
  inputs has `x` and `y` as the bits `i` of `a` and `b` and `z` as the carry into the bit `i`,
  where the carry is that of the addition of numbers.
-/

set_option Elab.async false

namespace Redstone.Theorems.Arithmetic.FourBitAdderCells

open FourBitAdder (circuit inputs Adds lamps)

/-- `9 + 5` with carry in `0`, which is 14. The levers are used before game tick 1; 11 game
ticks, after which the circuit is at rest. -/
def schedule_9_5_0 : Schedule := .first (inputs 9 5 false) 11

checkpoints run_9_5_0 := schedule_9_5_0 from circuit

theorem case_9_5_0 (n : ℕ) : Adds 9 5 false n := by
  have h := runSchedule_first_of_quiescent (m := 20 + n) (by decide) run_9_5_0_run
    (by circuit_decide)
  unfold Adds
  rw [show 31 + n = 11 + (20 + n) by omega, h, lampsShow_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms case_9_5_0

/-- `6 + 5` with carry in `0`, which is 11. The levers are used before game tick 1; 11 game
ticks, after which the circuit is at rest. -/
def schedule_6_5_0 : Schedule := .first (inputs 6 5 false) 11

checkpoints run_6_5_0 := schedule_6_5_0 from circuit

theorem case_6_5_0 (n : ℕ) : Adds 6 5 false n := by
  have h := runSchedule_first_of_quiescent (m := 20 + n) (by decide) run_6_5_0_run
    (by circuit_decide)
  unfold Adds
  rw [show 31 + n = 11 + (20 + n) by omega, h, lampsShow_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms case_6_5_0

/-- `2 + 2` with carry in `0`, which is 4. The levers are used before game tick 1; 11 game
ticks, after which the circuit is at rest. -/
def schedule_2_2_0 : Schedule := .first (inputs 2 2 false) 11

checkpoints run_2_2_0 := schedule_2_2_0 from circuit

theorem case_2_2_0 (n : ℕ) : Adds 2 2 false n := by
  have h := runSchedule_first_of_quiescent (m := 20 + n) (by decide) run_2_2_0_run
    (by circuit_decide)
  unfold Adds
  rw [show 31 + n = 11 + (20 + n) by omega, h, lampsShow_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms case_2_2_0

/-- `0 + 15` with carry in `1`, which is 16: the carry in goes through all four bits, each of
which has its `b` on. The levers are used before game tick 1; 31 game ticks, after which the
circuit is at rest. -/
def schedule_0_15_1 : Schedule := .first (inputs 0 15 true) 31

checkpoints run_0_15_1 := schedule_0_15_1 from circuit

theorem case_0_15_1 (n : ℕ) : Adds 0 15 true n := by
  have h := runSchedule_first_of_quiescent (m := n) (by decide) run_0_15_1_run
    (by circuit_decide)
  unfold Adds
  rw [h, lampsShow_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms case_0_15_1

/-- The inputs `(a, b, c)` for which the adder is proved in this file. -/
def proved : List (ℕ × ℕ × Bool) :=
  [(9, 5, false), (6, 5, false), (2, 2, false), (0, 15, true)]

/-- **The 4-bit adder adds, for the four inputs of `proved`.** When the levers of the bits of
`a` and `b` that are set, and the lever of the carry in if `c` is set, are used on the circuit
at rest, then after 31 game ticks, and after any number of game ticks more, the five lamps
show the number `a + b + c` in binary. -/
theorem adds (a b : ℕ) (c : Bool) (h : (a, b, c) ∈ proved) (n : ℕ) : Adds a b c n := by
  simp only [proved, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  exacts [case_9_5_0 n, case_6_5_0 n, case_2_2_0 n, case_0_15_1 n]

assert_standard_axioms adds

/-- The ten inputs for which the adder is proved: those of `FourBitAdder.lean`, of
`FourBitAdderMore.lean` and of this file. -/
def allProved : List (ℕ × ℕ × Bool) :=
  FourBitAdder.proved ++ FourBitAdderMore.proved ++ proved

/-- **Ten of the 512 inputs.** -/
theorem ten_inputs (a b : ℕ) (c : Bool) (h : (a, b, c) ∈ allProved) (n : ℕ) :
    Adds a b c n := by
  rcases List.mem_append.1 h with h | h
  · exact FourBitAdderMore.six_inputs a b c h n
  · exact adds a b c h n

assert_standard_axioms ten_inputs

/-- The carry into the bit `i` when `a`, `b` and the carry in `c` are added: whether the bits
below `i` and the carry in add up to `2 ^ i` or more. -/
def carryInto (a b : ℕ) (c : Bool) (i : ℕ) : Bool :=
  decide (2 ^ i ≤ a % 2 ^ i + b % 2 ^ i + c.toNat)

/-- What the four full adders see for the input `(a, b, c)`: for each bit `i`, the bits `i` of
`a` and `b` and the carry into the bit `i`. -/
def cellInputs (t : ℕ × ℕ × Bool) : List (ℕ × Bool × Bool × Bool) :=
  [0, 1, 2, 3].map fun i => (i, t.1.testBit i, t.2.1.testBit i, carryInto t.1 t.2.1 t.2.2 i)

/-- The 32 pairs of a bit and an input of a full adder. -/
def allCellInputs : List (ℕ × Bool × Bool × Bool) :=
  [0, 1, 2, 3].flatMap fun i =>
    [false, true].flatMap fun x => [false, true].flatMap fun y => [false, true].map fun z =>
      (i, x, y, z)

/-- **Every full adder sees every input.** Each of the 32 pairs of a bit and an input
`(a, b, carry in)` of its full adder occurs in one of the ten proved inputs. This is a
statement about the ten numbers, not about the circuit: what it does and does not give is said
at the top of this file. -/
theorem covers_every_cell :
    (allCellInputs.all fun t => (allProved.flatMap cellInputs).contains t) = true ∧
      allCellInputs.length = 32 ∧ allProved.length = 10 := by
  circuit_decide

assert_standard_axioms covers_every_cell

end Redstone.Theorems.Arithmetic.FourBitAdderCells
