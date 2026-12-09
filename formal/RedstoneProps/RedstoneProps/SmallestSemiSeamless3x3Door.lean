import RedstoneProps.Spec.Vanilla

/-!
# Open problem: the smallest regular semi-seamless 3×3 piston door without entities

The volume record (§4.2, "SMALLEST") of the community rules for the doors of
`Spec/SemiSeamless3x3.lean`, stated about the real game (`Spec/Vanilla.lean`), for the record
input standard and without entities. The proof is missing.

**The record.** The smallest such door known is SacredRedstone's 3×3 door of 56 blocks, without
entities; it held the size record among all 3×3 doors from 2017 to 2025, when a door of 55
blocks that uses entities beat it (Minecraft Wiki, "Tutorial:Piston door"). The statement is
that a door without entities beats it: one in a smaller box.
-/

namespace Redstone.Problems.SemiSeamless3x3

open Redstone.Spec.SemiSeamless3x3

/-- The contained volume of the smallest regular semi-seamless 3×3 piston door without entities
known today: 56 blocks. -/
def recordVolume : ℕ := 56

/-- **In the real game a regular semi-seamless 3×3 piston door without entities fits in a box
smaller than the record**, for the record input standard. Stated, not proved. -/
theorem smallest_noEntities : ∃ n < recordVolume, Achievable vanilla .record .noEntities n :=
  sorry

end Redstone.Problems.SemiSeamless3x3
