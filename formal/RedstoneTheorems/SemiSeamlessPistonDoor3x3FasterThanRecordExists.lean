import RedstoneCore.Game.Core
import RedstoneSpecs.PistonDoor.SemiSeamless3x3.Speed
import RedstoneTheorems.SemiSeamlessPistonDoor3x3FasterThanRecordExists.Record

/-!
# Open problem: the fastest regular semi-seamless 3×3 piston door without entities

The speed record (§4.3, "FASTEST") of the community rules for the doors of
`RedstoneSpecs/PistonDoor/SemiSeamless3x3/Basic.lean`, timed as
`RedstoneSpecs/PistonDoor/SemiSeamless3x3/Speed.lean` says, without entities,
stated about `core` (`RedstoneCore/Game/Core.lean`): the sound but
incomplete subset of Java Edition 26.3 that the model of `RedstoneCore` covers. The proof is
missing.

**The record.** The fastest door known (3762 blocks) is written by the community as opening in
"3gt + 6gt" and closing in "0gt + 2gt": the first number is the time of the rule's rank 1
(opening) or rank 3 (closing), the sum is the seamless time, rank 2 or rank 4. So its first four
ranks are 3, 9, 0 and 2 game ticks (`recordTimes`, `Record.lean`). Its reset times (ranks 5 and 6) are not known
here. Doors are compared rank by rank, and the first rank on which they differ decides, so a
door whose first four ranks are lexicographically smaller is faster whatever its reset times are.
The statement is that some door attains such deadlines. It is sufficient for beating the record,
not necessary: a door that ties on ranks 1 to 4 and wins on a reset time is not covered.

**Deadlines suffice.** `Attains` gives upper bounds on the times of a door, not the times. If
the deadlines `t` are lexicographically below the record, so are the times `r ≤ t` of the door
(rank by rank): at the first rank where `r` differs from the record it is smaller, since every
rank of `r` before it is at most that of `t`.

**What a proof would show about the real game.** The statement is about the subset `core`. It
says that a door exists, and its witness is a door built and timed inside the subset; under the
trust assumption of the subset (`formal/TRUST.md`; `formal/DESIGN.md`, §1)
every such run is a run of the real game, so the witness is a door of the real game that is
faster than the record. A lower bound proved in `core` (`ExactFastest core`) would not carry over:
it is about the doors of the subset only.

**The unit.** A deadline `n` counts from the game tick in which the input block is powered: the
delay of the repeater input is not counted, as the community rules say (`InputDevice.lag`,
`RedstoneSpecs/PistonDoor/SemiSeamless3x3/Speed.lean`, "The timing convention"). A door whose blocks are in place at the end of that game
tick has the time 0. The record is written here in that unit.
-/

namespace Redstone.Problems.SemiSeamless3x3

open Redstone.Spec Redstone.Spec.SemiSeamless3x3

/-- **In the subset `core` of the game a regular semi-seamless 3×3 piston door without entities
is faster than the record on ranks 1 to 4** (`core` has no entities), and so beats it; by the
trust assumption of the subset, so it does in the real game. Stated, not proved. -/
theorem fastest_noEntities :
    ∃ t : Times, Attains core t ∧ t.rank4 < recordTimes.rank4 := sorry

end Redstone.Problems.SemiSeamless3x3
