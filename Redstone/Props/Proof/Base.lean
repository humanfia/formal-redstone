module

public import Mathlib.Tactic
public import Redstone.Defs.Basic.Direction
public import Redstone.Defs.Basic.Iterate

/-!
# What the propositions add to the model

The model (`Redstone.lean` and what it imports) depends on Lean alone. The propositions and
their proofs use Mathlib, and every file of them imports this one, directly or through another
file. It adds to the model what Mathlib knows about its types:

* `Direction` and `Axis` are finite types (`Fintype`), so that `fin_cases` and `decide` go
  through every direction.
* The model's `iterate` is Mathlib's `Nat.iterate` (`f^[n]`), so that the lemmas of Mathlib
  about iterates apply to it (`iterate_eq_nat_iterate`).
-/

@[expose] public section

namespace Redstone

deriving instance Fintype for Axis
deriving instance Fintype for Direction

/-- The model's `iterate` is `Nat.iterate` of Mathlib. -/
theorem iterate_eq_nat_iterate {α : Sort*} : @iterate α = @Nat.iterate α := by
  funext f n a
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih (f a)

end Redstone
