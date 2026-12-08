module

public import Mathlib.Tactic

/-!
# Mathlib for the specifications

The model depends on Lean alone; the specifications are written with Mathlib (`ℕ`, `ℤ`,
`Relation.ReflTransGen`). Every specification (`Simple2x2DoorIsPistonDoor/PistonDoor.lean`,
`SemiSeamless3x3MinimumCriterion/SemiSeamless3x3.lean`,
`FastestSemiSeamless3x3DoorExists/SemiSeamless3x3Speed.lean`) imports Mathlib through this one,
which is a module, so that the files of the specifications, which are not, import Mathlib
without a warning of Lake.
-/
