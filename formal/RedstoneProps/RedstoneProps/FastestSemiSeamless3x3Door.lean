import RedstoneProps.Spec.SemiSeamless3x3Speed
import RedstoneProps.Spec.Vanilla

/-!
# Open problem: the fastest regular semi-seamless 3×3 piston door without entities

The speed record (§4.3, "FASTEST") of the community rules for the doors of
`Spec/SemiSeamless3x3.lean`, timed as `Spec/SemiSeamless3x3Speed.lean` says, stated about the
real game (`Spec/Vanilla.lean`), for the record input standard and without entities. The proof
is missing.

**The record.** The fastest door known closes in 0 game ticks and opens in 3 redstone ticks, that
is 6 game ticks. Its other four ranks are not known here. Doors are compared rank by rank and the
opening time is rank 1, so a door that opens sooner is faster whatever its other ranks are, and
a closing time of 0 cannot be beaten. The statement is therefore that some door attains
deadlines whose opening time is below the record's. It is sufficient for beating the record, not
necessary: a door that ties on rank 1 and wins on a later rank is not covered.

**The unit.** A deadline `n` is the game tick of the activation and `n` more game ticks
(`Spec/SemiSeamless3x3Speed.lean`, "The timing convention"). Whether that `n` is the time of the
rule or differs from it by a constant depends on where `vanilla.tick` puts the activation in its
tick; the record is written here as 6 in that unit.
-/

namespace Redstone.Problems.SemiSeamless3x3

open Redstone.Spec.SemiSeamless3x3

/-- The opening time of the fastest regular semi-seamless 3×3 piston door known today, in game
ticks: 3 redstone ticks. -/
def recordOpening : ℕ := 6

/-- **In the real game a regular semi-seamless 3×3 piston door without entities opens sooner than
the record**, for the record input standard, and so beats it on rank 1. Stated, not proved. -/
theorem fastest_noEntities :
    ∃ t : Times, Attains vanilla .record .noEntities t ∧ t.opening < recordOpening := sorry

end Redstone.Problems.SemiSeamless3x3
