import Redstone.Props.Lemmas.Spec.SemiSeamless3x3

/-!
# Open problems: the smallest regular semi-seamless 3×3 piston doors

The two volume records of the community rules for the doors of
`Redstone/Defs/Spec/SemiSeamless3x3.lean`, stated about the real game. What the words mean
(`Java26_3`, `Admissible`, `ExactMinimum`, ...) is defined there; this file only states what is
to be proved. See `docs/semi-seamless-3x3.md` for the interpretation.

* `vanilla`: the interpretation of the real game. Its definition is missing.
* `allowed55`: with entities allowed, the least contained volume is 55 blocks.
* `noEntities56`: without entities, the least contained volume is 56 blocks.

**None of the three is done**: the definition and the two proofs are missing, and Lean puts
`sorryAx` in their place. Files under `Redstone/Props/Problems` are the only place where a missing
proof is allowed (`tools/check_words.py`). When a statement here is proved, it moves to
`Redstone/Props/Theorems`.
-/

namespace Redstone.Problems.SemiSeamless3x3

open Redstone.Spec.SemiSeamless3x3

/-- The interpretation of unmodified Java Edition 26.3 that the record statements are about:
the states, legal choices, survival steps, enclosure, projection and game tick of the real game,
as the docstring of `Java26_3` describes them. **Not constructed yet.** It is a placeholder
that stands on `sorryAx`: Lean knows nothing about it, so before it is defined only what holds
in every interpretation can be proved about it, and every declaration that mentions it depends
on `sorryAx`. The executable model of this repository covers a part of the game only
(`docs/semi-seamless-3x3.md`, "Proof boundary"). -/
noncomputable def vanilla : Java26_3 := sorry

/-- **With entities allowed, the least contained volume of a regular semi-seamless 3×3 piston
door in the real game is 55 blocks**, for the record input standard. Stated, not proved: a
proof needs `vanilla`, a 55-block door with its survival construction, and the exclusion of
every smaller box (`minimum_iff`). -/
theorem allowed55 : ExactMinimum vanilla .record .allowed 55 := sorry

/-- **Without entities, the least contained volume of a regular semi-seamless 3×3 piston door
in the real game is 56 blocks**, for the record input standard: the smallest no-entity door.
Stated, not proved: a proof needs `vanilla`, a 56-block door with its survival construction,
and the exclusion of every smaller box (`minimum_iff`). -/
theorem noEntities56 : ExactMinimum vanilla .record .noEntities 56 := sorry

end Redstone.Problems.SemiSeamless3x3
