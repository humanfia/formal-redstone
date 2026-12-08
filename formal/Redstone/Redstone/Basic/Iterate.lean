module

/-!
# Iterating a function

`iterate f n` applies `f` `n` times. It is defined as `Nat.iterate` of Mathlib (`f^[n]`), which
the model does not import: the two functions are equal (`iterate_eq_nat_iterate`, in
`formal/RedstoneProps/RedstoneProps/QuiescentLevelStaysForever/Base.lean`), and the kernel evaluates
them in the same steps.
-/

@[expose] public section

namespace Redstone

universe u

/-- `f` applied `n` times to `a`: `f (f (… (f a)))`. The first application is innermost. -/
def iterate {α : Sort u} (f : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => iterate f n (f a)

variable {α : Sort u} (f : α → α)

@[simp] theorem iterate_zero_apply (a : α) : iterate f 0 a = a := rfl

theorem iterate_succ_apply (n : Nat) (a : α) : iterate f (n + 1) a = iterate f n (f a) := rfl

theorem iterate_succ_apply' (n : Nat) (a : α) : iterate f (n + 1) a = f (iterate f n a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, ih, iterate_succ_apply]

theorem iterate_one_apply (a : α) : iterate f 1 a = f a := rfl

theorem iterate_add_apply (m n : Nat) (a : α) :
    iterate f (m + n) a = iterate f m (iterate f n a) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih => rw [Nat.add_right_comm, iterate_succ_apply', ih, iterate_succ_apply']

end Redstone
