import RedstoneProps.Spec.SemiSeamless3x3Speed
import RedstoneProps.Spec.Core

/-!
# Open problem: the fastest regular semi-seamless 3×3 piston door without entities

The speed record (§4.3, "FASTEST") of the community rules for the doors of
`Spec/SemiSeamless3x3.lean`, timed as `Spec/SemiSeamless3x3Speed.lean` says, without entities,
stated about `core` (`Spec/Core.lean`): the sound but
incomplete subset of Java Edition 26.3 that the model of `formal/Redstone` covers. The proof is
missing.

**The record.** The fastest door known opens in 9 game ticks and closes in 2 game ticks. Its
other four ranks are not known here. Doors are compared rank by rank and the opening time is
rank 1, so a door that opens sooner is faster whatever its other ranks are. The statement is
therefore that some door attains deadlines whose opening time is below the record's. It is
sufficient for beating the record, not necessary: a door that ties on rank 1 and wins on a later
rank (for instance one that also opens in 9 game ticks, is not slower to look open, and closes
in fewer than 2) is not covered, since the record's rank 2 is not known here.

**What a proof would show about the real game.** The statement is about the subset `core`. It
says that a door exists, and its witness is a door built and timed inside the subset; under the
trust assumption of the subset (`formal/Redstone/TRUST.md`; `formal/Redstone/DESIGN.md`, §1)
every such run is a run of the real game, so the witness is a door of the real game that opens
within the deadline. A lower bound proved in `core` (`ExactFastest core`) would not carry over:
it is about the doors of the subset only.

**The unit.** A deadline `n` is the game tick of the activation and `n` more game ticks
(`Spec/SemiSeamless3x3Speed.lean`, "The timing convention"). In `core` the activation (the use of the
device that feeds the repeater input; speed is measured with repeater input) comes before the
game tick in which it is counted
(`Core.tick`); whether that `n` is the time of the rule or differs from it by
a constant is a question about the rule's stopwatch. The record is written here as 9 and 2 in
that unit.
-/

namespace Redstone.Problems.SemiSeamless3x3

open Redstone.Spec.SemiSeamless3x3

/-- The opening time of the fastest regular semi-seamless 3×3 piston door known today, in game
ticks. -/
def recordOpening : ℕ := 9

/-- The closing time of the same door, in game ticks (rank 3). The statement does not use it:
rank 1 decides first. -/
def recordClosing : ℕ := 2

/-- **In the subset `core` of the game a regular semi-seamless 3×3 piston door without entities
opens sooner than the record** (`core` has no entities), and so beats it on rank 1; by the
trust assumption of the subset, so it does in the real game. Stated, not proved. -/
theorem fastest_noEntities :
    ∃ t : Times, Attains core t ∧ t.opening < recordOpening := sorry

end Redstone.Problems.SemiSeamless3x3
