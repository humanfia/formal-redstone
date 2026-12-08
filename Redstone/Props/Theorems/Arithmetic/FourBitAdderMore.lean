import Redstone.Props.Theorems.Arithmetic.FourBitAdder

/-!
# The 4-bit ripple-carry adder: three more inputs

`Redstone/Props/Theorems/Arithmetic/FourBitAdder.lean` has the adder (four full adders of torches in
a row, 227 blocks; the layout is explained there) and proves three of its 512 inputs. This file
proves three more, on the same level and with the same statement (`FourBitAdder.Adds`): the
levers of the bits that are set are used on the circuit at rest, and from game tick 31 on, for
ever, the five lamps show `a + b + c`.

| `a + b + c` | sum | why this input |
|---|---|---|
| `15 + 15 + 1` | 31 | every bit makes a carry and takes one: all five lamps |
| `8 + 8 + 0` | 16 | only the top bit makes a carry: the carry lamp alone |
| `0 + 0 + 1` | 1 | the carry in alone |

**This is still not the truth table.** With the three inputs of `FourBitAdder.lean` six of
the 512 inputs are proved. Each of them is an evaluation of the whole level, game tick by game
tick; the three inputs of this file, 21 game ticks in all, take about 100 seconds. The 512
inputs would take hours, and
a proof by composition of proved full adders needs a frame rule, which the proof foundation
does not have (`Redstone/Props/Proof/README.md`, "What is not here"). Compiled code says that the
other 506 inputs are right too, which proves nothing.

What is proved, about the real rules of the model:

* `adds`: for each of the three inputs of `proved`, the statement above.
* `six_inputs`: the same for the six inputs of the two files together.
-/

set_option Elab.async false

namespace Redstone.Theorems.Arithmetic.FourBitAdderMore

open FourBitAdder (circuit inputs Adds lamps)

/-- `15 + 15` with carry in `1`,
  which is 31: every bit makes a carry and takes one: the largest sum. The levers are used before
game tick 1; 11 game ticks, after which the circuit is at rest. -/
def schedule_15_15_1 : Schedule := .first (inputs 15 15 true) 11

checkpoints run_15_15_1 := schedule_15_15_1 from circuit

theorem case_15_15_1 (n : ℕ) : Adds 15 15 true n := by
  have h := runSchedule_first_of_quiescent (m := 20 + n) (by decide) run_15_15_1_run
    (by circuit_decide)
  unfold Adds
  rw [show 31 + n = 11 + (20 + n) by omega, h, lampsShow_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms case_15_15_1

/-- `8 + 8` with carry in `0`,
  which is 16: only the top bit makes a carry: the carry lamp alone. The levers are used before
game tick 1; 5 game ticks, after which the circuit is at rest. -/
def schedule_8_8_0 : Schedule := .first (inputs 8 8 false) 5

checkpoints run_8_8_0 := schedule_8_8_0 from circuit

theorem case_8_8_0 (n : ℕ) : Adds 8 8 false n := by
  have h := runSchedule_first_of_quiescent (m := 26 + n) (by decide) run_8_8_0_run
    (by circuit_decide)
  unfold Adds
  rw [show 31 + n = 5 + (26 + n) by omega, h, lampsShow_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms case_8_8_0

/-- `0 + 0` with carry in `1`,
  which is 1: the carry in alone: sum lamp 0. The levers are used before
game tick 1; 5 game ticks, after which the circuit is at rest. -/
def schedule_0_0_1 : Schedule := .first (inputs 0 0 true) 5

checkpoints run_0_0_1 := schedule_0_0_1 from circuit

theorem case_0_0_1 (n : ℕ) : Adds 0 0 true n := by
  have h := runSchedule_first_of_quiescent (m := 26 + n) (by decide) run_0_0_1_run
    (by circuit_decide)
  unfold Adds
  rw [show 31 + n = 5 + (26 + n) by omega, h, lampsShow_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms case_0_0_1

/-- The inputs `(a, b, c)` for which the adder is proved in this file. -/
def proved : List (ℕ × ℕ × Bool) :=
  [(15, 15, true), (8, 8, false), (0, 0, true)]

/-- **The 4-bit adder adds, for the three inputs of `proved`.** When the levers of the bits of
`a` and `b` that are set, and the lever of the carry in if `c` is set, are used on the circuit
at rest, then after 31 game ticks, and after any number of game ticks more, the five lamps
show the number `a + b + c` in binary. -/
theorem adds (a b : ℕ) (c : Bool) (h : (a, b, c) ∈ proved) (n : ℕ) : Adds a b c n := by
  simp only [proved, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  exacts [case_15_15_1 n, case_8_8_0 n, case_0_0_1 n]

assert_standard_axioms adds

/-- **Six of the 512 inputs**: the three of `FourBitAdder.lean` and the three of this file. -/
theorem six_inputs (a b : ℕ) (c : Bool) (h : (a, b, c) ∈ FourBitAdder.proved ++ proved)
    (n : ℕ) : Adds a b c n := by
  rcases List.mem_append.1 h with h | h
  · exact FourBitAdder.adds a b c h n
  · exact adds a b c h n

assert_standard_axioms six_inputs

end Redstone.Theorems.Arithmetic.FourBitAdderMore
