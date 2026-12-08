module

public import Mathlib.Tactic

/-!
# Mathlib for the specifications

The model depends on Lean alone; the specifications are written with Mathlib (`ℕ`, `ℤ`,
`Relation.ReflTransGen`). Every file of `Redstone/Defs/Spec` imports Mathlib through this one,
which is a module, so that the files of the specifications, which are not, import Mathlib
without a warning of Lake.
-/
