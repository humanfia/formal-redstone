import RedstoneProps.FastestSemiSeamless3x3DoorExists.SemiSeamless3x3SpeedLemmas
import RedstoneProps.SmallestSemiSeamless3x3DoorVolumes

/-!
# Open problem: the fastest regular semi-seamless 3×3 piston door

The speed record of the community rules (§4.3, "FASTEST") for the doors of
`formal/RedstoneProps/RedstoneProps/SemiSeamless3x3MinimumCriterion/SemiSeamless3x3.lean`, stated
about the real game (`vanilla`, from
`formal/RedstoneProps/RedstoneProps/SmallestSemiSeamless3x3DoorVolumes.lean`). The ranks, `Times`,
`Attains` and `ExactFastest` are defined in
`formal/RedstoneProps/RedstoneProps/FastestSemiSeamless3x3DoorExists/SemiSeamless3x3Speed.lean`,
which also says what the statement leaves out.

* `fastest_noEntities`: without entities, a fastest tuple of deadlines exists. Its proof is
  missing. No record value is named, so it is an existence statement, and a weak one: by
  `exists_exactFastest_iff` it says exactly that some no-entity door is admissible with the
  record standard, which follows from `noEntities56`.
-/

namespace Redstone.Problems.SemiSeamless3x3

open Redstone.Spec.SemiSeamless3x3

/-- **In the real game there is a fastest regular semi-seamless 3×3 piston door without
entities**, for the record input standard: a tuple of six deadlines that a door attains and
that no door beats, rank by rank. Stated, not proved, and no record value is named: see "What
is not" in
`formal/RedstoneProps/RedstoneProps/FastestSemiSeamless3x3DoorExists/SemiSeamless3x3Speed.lean`. -/
theorem fastest_noEntities : ∃ t : Times, ExactFastest vanilla .record .noEntities t := sorry

end Redstone.Problems.SemiSeamless3x3
