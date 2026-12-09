import RedstoneProps.Spec.Core

/-!
# Open problem: the smallest regular semi-seamless 3×3 piston door without entities

The volume record (§4.2, "SMALLEST") of the community rules for the doors of
`Spec/SemiSeamless3x3.lean`, for the record input standard and without entities, stated about
`core` (`Spec/Core.lean`): the sound but incomplete subset of Java Edition 26.3 that the model of
`formal/Redstone` covers. The proof is missing.

**The record.** The smallest such door known is SacredRedstone's 3×3 door of 56 blocks, without
entities; it held the size record among all 3×3 doors from 2017 to 2025, when a door of 55
blocks that uses entities beat it (Minecraft Wiki, "Tutorial:Piston door"). The statement is
that a door without entities beats it: one in a smaller box.

**What a proof would show about the real game.** The statement is about the subset `core`. It
says that a door exists, and its witness is a door built and run inside the subset; under the
trust assumption of the subset (`formal/Redstone/TRUST.md`; `formal/Redstone/DESIGN.md`, §1)
every such run is a run of the real game, so the witness is a door of the real game that beats
the record. A lower bound proved in `core` (`ExactMinimum core`) would not carry over: it is
about the doors of the subset only.
-/

namespace Redstone.Problems.SemiSeamless3x3

open Redstone.Spec.SemiSeamless3x3

/-- The contained volume of the smallest regular semi-seamless 3×3 piston door without entities
known today: 56 blocks. -/
def recordVolume : ℕ := 56

/-- **In the subset `core` of the game a regular semi-seamless 3×3 piston door without entities
fits in a box smaller than the record**, for the record input standard; by the trust assumption
of the subset, so it does in the real game. Stated, not proved. -/
theorem smallest_noEntities : ∃ n < recordVolume, Achievable core .record .noEntities n :=
  sorry

end Redstone.Problems.SemiSeamless3x3
