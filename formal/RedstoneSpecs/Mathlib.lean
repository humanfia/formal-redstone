module

public import Mathlib.Tactic

/-!
# Mathlib for the specifications

The model depends on Lean alone; the specifications are written with Mathlib (`ℕ`, `ℤ`, `ℚ`,
`IsLeast`, `Relation.ReflTransGen`). Every file of `RedstoneSpecs` and `RedstoneTheorems` that
needs Mathlib imports it through this one, which is a module, so that the files that are not
modules import Mathlib without a warning of Lake.
-/
