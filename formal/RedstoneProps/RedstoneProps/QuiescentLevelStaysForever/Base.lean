module

public import Mathlib.Tactic
public import Redstone.Basic.Direction
public import Redstone.Basic.Iterate

/-!
# What the propositions add to the model

The model (`formal/Redstone`) depends on Lean alone. The propositions and
their proofs use Mathlib, and every file of them imports this one, directly or through another
file. It adds to the model what Mathlib knows about its types:

* `Direction` and `Axis` are finite types (`Fintype`), so that `fin_cases` and `decide` go
  through every direction.
* The model's `iterate` is Mathlib's `Nat.iterate` (`f^[n]`), so that the lemmas of Mathlib
  about iterates apply to it (`iterate_eq_nat_iterate`).
-/

@[expose] public section

namespace Redstone

instance : Fintype Axis where
  elems := {.x, .y, .z}
  complete a := by cases a <;> simp

instance : Fintype Direction where
  elems := {.west, .east, .down, .up, .north, .south}
  complete d := by cases d <;> simp

/-- The model's `iterate` is `Nat.iterate` of Mathlib. -/
theorem iterate_eq_nat_iterate {α : Sort*} : @iterate α = @Nat.iterate α := by
  funext f n a
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih (f a)

end Redstone
