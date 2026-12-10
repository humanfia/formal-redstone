import RedstoneSpecs.PistonDoor.SemiSeamless3x3.Basic

/-!
# The fastest regular semi-seamless 3×3 piston door

The speed category of the community rules (§4.3, "FASTEST") for the doors of
`Basic.lean`: the same hallway, the same interpretation of the game
(`Game`) and the same doors (`Admissible`).

The rule counts time in game ticks from the input, and times with repeater input; the delay
of the repeater itself is not counted. Here the input is the use of the device that feeds the
repeater input (`Game.tick` with `.repeater` and `true`), and the delay is taken off
(`InputDevice.lag`). Two doors are compared rank by rank, and the
first rank on which they differ decides:

1. *opening time*: from the input to the end of the last block movement that leaves the hallway
   in its opened pattern: every door block is out of the hallway, and has arrived;
2. *opening visible time*: from the input to the last block movement that can be seen from
   inside the hallway;
3. *closing time*: from the input to the last movement of a door block (a piston head that is
   still moving does not count);
4. *closing visible time*;
5. *opening reset time*: from the end of the opening visible time to the earliest time from
   which the door can properly be closed again, negative if that is earlier;
6. *closing reset time*.

## What is stated

* **`ExactFastest g t`: the six deadlines `t` are attained by a door of the category,
  and no door of the category attains a tuple that is smaller in the lexicographic order**
  (`Times.rank`, rank 1 most significant). This is the statement for an arbitrary
  interpretation `g`, as `ExactMinimum` is for the volume.
* **`fastest_noEntities`: in `core`, the subset of the real game that the model of
  `RedstoneCore` covers (which has no entities), some door attains deadlines that are
  lexicographically below the record's on ranks 1 to 4** (`Times.rank4`), and so beats the record. It is an open
  statement, with its proof missing, and lives in
  `RedstoneTheorems/SemiSeamlessPistonDoor3x3FasterThanRecordExists.lean`.

`Times` is six numbers of game ticks. `Timed` says that they are deadlines of one door, from
every state of its invariant `ready` (the door at rest, after every history of uses that
`Works` describes) and for every list of legal environment choices:

* rank 1, `opening`: from a closed door, `SettledBy` for `Clear`. Every cell of the passage is
  air, and no block that left it is still moving, from then on;
* rank 2, `openingVisible`: from a closed door, `SettledBy` for `Appears d b .opened`. The four
  quartz strips of the walls are in place as well;
* rank 3, `closing`: from an open door, `SettledBy` for `Shut`. The nine cells of the panel hold
  their door block. Nothing else is tested, so a piston head that still moves does not count;
* rank 4, `closingVisible`: from an open door, `SettledBy` for `Appears d b .closed`. The panel
  is in place, and the approach in front of it is clear and lined with quartz;
* rank 5, `openingRearm`: from a closed door, `RearmedBy`. A second input in any later game
  tick closes the door again;
* rank 6, `closingRearm`: from an open door, `RearmedBy`. A second input in any later game
  tick opens the door again.

**Properly.** The rule asks that the door can properly be closed again, and explains that the
build has to remain functional. `RearmedBy` reads this as: the operation that the second input
starts ends in the invariant `ready` of the working door, within the deadline `bound` of the
door itself. From there the door works as before.

`Attains g t` says that a door is `Admissible g`, and that one of the builds which make it
admissible (`Built`) is `Timed` by `t` as built. The doors compared here are therefore doors that
the volume statements count.

**The timing convention** is that of `Works.toggle`, shifted by the delay of the repeater
input: a deadline `n` of ranks 1 to 4 stands for the game tick in which the input block is
powered and `n` more game ticks, a run of `d.input.lag m + n + 1` ticks from the activation
(`InputDevice.lag`: one game tick more with a repeater on a side, none with dust on top). A
pattern that is settled by `n` holds at the end of that run. So a door whose blocks are all in
place at the end of the game tick in which the input block is powered has the time 0, the
"0gt" of the community. Ranks 5 and 6 count from one activation to the next, and the delay of
the second input is the same as that of the first, so they are not shifted. A door that is rearmed by `n` takes its next input in any
game tick after that run. All six times are measured on the build as it stands (`Installation.ordinary`, not the enclosed one), and each is the worst case over the
states of `ready` and over the environment.

**Ranks 5 and 6** are kept as the game tick after which the door can be operated again, counted
from the input like the other four. The reset time of the rule is the difference to the visible
time, `Times.openingReset` and `Times.closingReset`: an integer, negative when the door can be
operated again before its last visible movement. The order is the same as that of
`Times.ruleRank`, the six ranks as the rule lists them: rank 5 is consulted only when ranks 1 to
4 agree, and then the two opening visible times are equal; likewise for rank 6.

**Deadlines.** All six numbers are upper bounds on the times of the door, not the times
themselves. What makes them exact is minimality: the lexicographically least attained tuple is
the record value.

## What is not

* **The whole record tuple.** Only ranks 1 to 4 of the record are known, so
  `fastest_noEntities` compares those four: a door that ties on them and wins on a reset time
  is not covered. The record itself is
  `ExactFastest g t` in an interpretation `g` of the whole game, for the
  tuple `t` of the fastest door; this file does not name that tuple.
* **A lower bound in the real game.** The interpretation the open problem is about is `core`,
  a sound but incomplete subset of the game (`RedstoneCore/Game/Core.lean`). A door that `core`
  times is a door of the real game with those times, under the trust assumption of the subset
  (`formal/TRUST.md`). `ExactFastest core` is not the record of the real game: its
  lower bound ranges over the doors of the subset only.
* **The head of a retracting piston in rank 1.** A piston head in the passage disappears at once
  when its piston retracts; the base moves, not the head. `Clear` counts the head as gone from
  the game tick in which the piston starts to retract. Blocks are followed to the end of their
  movement (`Departed`): the cell that a block moves into holds a moving block until it arrives,
  and its block entity says where the block came from.
* **The rule for a door whose timing varies.** The rule takes, rank by rank, the slowest time
  among the runs that have the times already chosen for the earlier ranks. Here every rank is
  the slowest time over all runs from rest, which is never smaller, and is the same for a door
  whose times do not vary.
* **The speed after an early input.** Ranks 1 to 4 are measured from rest, that is from the
  states of `ready`. The operation that an early input starts has to end in `ready` within
  `bound`, and is not timed. `bound` is the deadline that the door gives itself; it is not
  ranked, and `ready` need only hold states in which the last input is at least `bound` game
  ticks old. So a door that is slower for a while after each use keeps its times from rest
  together with a short reset time. The stricter reading, in which every input that the door
  takes is timed and the reset time runs until the door is as fast as from rest, is not what
  is stated.
* **The category during an early input.** `Works` tests the box (`Fits`), the transport of the
  panel and the enclosed installation on operations that start at rest. The operation that an
  early input starts ends in `ready`, as built. Nothing else is asked of it.
* **Ties.** The rule gives the title to the door that was completed first. `ExactFastest` is
  about the tuple: several doors may attain it, and no date is expressed.
* **Ranks 4 and 6 in the words of the rule.** The rule names them without defining them. They
  are read as the mirror images of ranks 2 and 5.
* **Visibility other than `Appears`.** "Visible from inside the hallway" is read as a change in
  what `Appears` tests: the passage and the four wall strips within the measured depth, and
  for the closed door the front only. A movement behind the walls that shows through them (the
  rule counts z-fighting) is not seen by a `View`.
* **The unit against a stopwatch.** The deadline `n` is counted from the game tick in which the
  input block is powered (`InputDevice.lag`), which is the reading of "the delay of the repeater
  itself is not counted". This has not been compared with a stopwatch on a door whose times the
  community has published.

This file has the definitions only.
-/

namespace Redstone.Spec.SemiSeamless3x3

/-- No block that is moving in the view came from a passage cell within the measured depth:
every door block that left the hallway has arrived (`PistonMovingBlockEntity`, decoded by
`decodeMove`). The own head or base of a piston is not a door block. -/
def Departed (d : Layout) (b : Box) (v : View) : Prop :=
  ∀ p load m, v.moving p = some load → decodeMove p load = some m →
    ¬ (d.inDepth b m.src ∧ d.passage m.src)

/-- The opened pattern of the hallway: every passage cell within the measured depth is air, and
every block that left it has ended its movement (`Departed`). The walls are not tested
(`Appears` tests them, rank 2). -/
def Clear (d : Layout) (b : Box) (v : View) : Prop :=
  (∀ p, d.inDepth b p → d.passage p → v.blockAt p = .AIR) ∧ Departed d b v

/-- Every cell of the panel holds its door block. -/
def Shut (d : Layout) (v : View) : Prop := ∀ p, d.panel p → v.blockAt p = quartz

/-- `n` game ticks after the tick of the activation, `P` holds, and it holds at every later
observation for as long as no input follows, whatever the environment does. -/
def SettledBy (g : Game) (d : Layout) (m : InputMode) (P : View → Prop) (l : g.State)
    (n : ℕ) : Prop :=
  ∀ cs : List g.Choice, cs.length = n + 1 →
    let r := operate g d.input m l true cs
    P (g.view r.last) ∧
      ∀ rest : List g.Choice, ∀ v ∈ (operate g d.input m r.last false rest).seen, P v

/-- After the tick of the activation and `n` more game ticks, a second activation in any later
game tick brings the door back to `ready back` within `bound back`. Returning to the invariant
is what "properly" asks for: the door remains functional. -/
def RearmedBy (g : Game) (d : Layout) (m : InputMode) (ready : Phase → g.State → Prop)
    (bound : Phase → ℕ) (back : Phase) (l : g.State) (n : ℕ) : Prop :=
  ∀ cs : List g.Choice, n + 1 ≤ cs.length →
    ∀ cs' : List g.Choice, cs'.length = bound back + 1 →
      ready back (operate g d.input m (operate g d.input m l true cs).last true cs').last

/-- Six deadlines in game ticks, each counted from the tick of the activation. -/
structure Times where
  /-- Rank 1: the passage is clear. -/
  opening : ℕ
  /-- Rank 2: the hallway appears opened. -/
  openingVisible : ℕ
  /-- Rank 3: the panel is in place. -/
  closing : ℕ
  /-- Rank 4: the hallway appears closed. -/
  closingVisible : ℕ
  /-- Rank 5: after an opening input, the door can be closed again. -/
  openingRearm : ℕ
  /-- Rank 6: after a closing input, the door can be opened again. -/
  closingRearm : ℕ

/-- The opening reset time of the rule: from the end of the opening visible time to the tick
from which the door can be closed again. Negative when that is earlier. -/
def Times.openingReset (t : Times) : ℤ := (t.openingRearm : ℤ) - t.openingVisible

/-- The closing reset time of the rule. Negative when the door can be opened again before
the end of the closing visible time. -/
def Times.closingReset (t : Times) : ℤ := (t.closingRearm : ℤ) - t.closingVisible

/-- The six ranks in the lexicographic order, rank 1 most significant. -/
def Times.rank (t : Times) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (t.opening, toLex (t.openingVisible, toLex (t.closing, toLex (t.closingVisible,
    toLex (t.openingRearm, t.closingRearm)))))

/-- Ranks 1 to 4, the times from the input, in the lexicographic order. -/
def Times.rank4 (t : Times) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (t.opening, toLex (t.openingVisible, toLex (t.closing, t.closingVisible)))

/-- The six ranks as the rule lists them: ranks 5 and 6 are the two reset times. -/
def Times.ruleRank (t : Times) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℤ ×ₗ ℤ :=
  toLex (t.opening, toLex (t.openingVisible, toLex (t.closing, toLex (t.closingVisible,
    toLex (t.openingReset, t.closingReset)))))

/-- The six deadlines of `t` hold for the door with input mode `m`, from every state of its
invariant `ready`: the three of the opening from a closed door, the three of the closing from an
open door. -/
structure Timed (g : Game) (d : Layout) (m : InputMode) (b : Box)
    (ready : Phase → g.State → Prop) (bound : Phase → ℕ) (t : Times) : Prop where
  opening : ∀ l, ready .closed l → SettledBy g d m (Clear d b) l (d.input.lag m + t.opening)
  openingVisible : ∀ l, ready .closed l →
    SettledBy g d m (Appears d b .opened) l (d.input.lag m + t.openingVisible)
  closing : ∀ l, ready .opened l → SettledBy g d m (Shut d) l (d.input.lag m + t.closing)
  closingVisible : ∀ l, ready .opened l →
    SettledBy g d m (Appears d b .closed) l (d.input.lag m + t.closingVisible)
  openingRearm : ∀ l, ready .closed l → RearmedBy g d m ready bound .closed l t.openingRearm
  closingRearm : ∀ l, ready .opened l → RearmedBy g d m ready bound .opened l t.closingRearm

/-- Some door of the category has the deadlines `t`. The door is `Admissible`, `w` and `bound`
are one of the builds that make it so (`Built`), and the times are those of this build as it
stands, with repeater input: "Use repeater input when timing" (rules, §4.3). -/
def Attains (g : Game) (t : Times) : Prop :=
  ∃ (d : Layout) (b : Box) (w : g.State) (bound : Phase → ℕ),
    Admissible g d b ∧ Built g d b w bound ∧
    ∃ ready, Works g d .repeater b .ordinary bound .opened (installed g d b w .repeater .ordinary)
      ready ∧ Timed g d .repeater b ready bound t

/-- Attainment and a universal lower bound in the same fixed game and record category: no door
attains a tuple that is lexicographically smaller. -/
def ExactFastest (g : Game) (t : Times) : Prop :=
  Attains g t ∧ ∀ u, Attains g u → t.rank ≤ u.rank

end Redstone.Spec.SemiSeamless3x3
