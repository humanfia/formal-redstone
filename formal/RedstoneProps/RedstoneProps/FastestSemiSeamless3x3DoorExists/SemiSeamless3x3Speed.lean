import RedstoneProps.SemiSeamless3x3MinimumCriterion.SemiSeamless3x3

/-!
# The fastest regular semi-seamless 3×3 piston door

The speed category of the community rules (§4.3, "FASTEST") for the doors of
`Spec/SemiSeamless3x3.lean`: the same hallway, the same interpretation of the game
(`Java26_3`), the same input standards and entity policies, and the same doors (`Admissible`).

The rule counts time in game ticks from the input, which is given by a repeater (a record door
has to work with the input of a player as well). Two doors are compared rank by rank, and the
first rank on which they differ decides:

1. *opening time*: from the input to the end of the last block movement that leaves the hallway
   in its opened pattern;
2. *opening visible time*: from the input to the last block movement that can be seen from
   inside the hallway;
3. *closing time*: from the input to the last movement of a door block (a piston head that is
   still moving does not count);
4. *closing visible time*;
5. *opening reset time*: from the end of the opening visible time to the earliest time from
   which the door can properly be closed again, negative if that is earlier;
6. *closing reset time*.

## What is stated

* **`ExactFastest g std pol t`: the six deadlines `t` are attained by a door of the category,
  and no door of the category attains a tuple that is smaller in the lexicographic order**
  (`Times.rank`, rank 1 most significant). This is the statement for an arbitrary
  interpretation `g`, as `ExactMinimum` is for the volume.
* **`fastest_noEntities`: in the real game (`vanilla`), with the record input standard and
  without entities, such a tuple exists.** It is an open statement, with its proof missing, and
  lives in `formal/RedstoneProps/RedstoneProps/FastestSemiSeamless3x3DoorExists.lean`; every proof
  in this file is complete.

`Times` is six numbers of game ticks. `Timed` says that they are deadlines of one door, from
every state of its invariant `ready` (the door at rest, after every history of uses that
`Works` describes) and for every list of legal environment choices:

* rank 1, `opening`: from a closed door, `SettledBy` for `Clear`. Every cell of the passage is
  air and no entity shows or stands in it, from then on;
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

`Attains g std pol t` says that a door is `Admissible g std pol`, that one of the builds which
make it admissible (`Built`) also works with a repeater as built, and that this build is `Timed`
by `t`. The doors compared here are therefore doors that the volume statements count
(`Attains.achievable`). For the record standard the repeater is asked for by `Admissible`
already. For the benchmark standard it is an extra condition, since the rule times with it.

**The timing convention** is that of `Works.toggle`: a deadline `n` stands for the game tick of
the activation and `n` more game ticks, a run of `n + 1` ticks. A pattern that is settled by
`n` holds at the end of that run. A door that is rearmed by `n` takes its next input in any
game tick after that run. All six times are measured with `Harness.repeater` on the build as
it stands (`Installation.ordinary`, not the enclosed one), and each is the worst case over the
states of `ready` and over the environment.

**Ranks 5 and 6** are kept as the game tick after which the door can be operated again, counted
from the input like the other four. The reset time of the rule is the difference to the visible
time, `Times.openingReset` and `Times.closingReset`: an integer, negative when the door can be
operated again before its last visible movement. The order is the same. Rank 5 is consulted
only when ranks 1 to 4 agree, and then the two opening visible times are equal; likewise for
rank 6. `Times.rank_le_iff` proves it against `Times.ruleRank`, the six ranks as the rule lists
them.

**Deadlines.** All six numbers are upper bounds on the times of the door, not the times
themselves. What makes them exact is minimality: the lexicographically least attained tuple is
the record value.

## What is proved

* `Appears.clear`, `Appears.shut`: the opened appearance implies `Clear`, the closed one `Shut`.
* `Works.timed`: a working door has all six deadlines, bounded by its own `bound`. So `Timed` is
  not an empty condition, and with the record standard every admissible door attains a tuple
  (`Admissible.attains`).
* `ExactFastest.unique`: there is at most one fastest tuple.
* `exists_exactFastest`, `exists_exactFastest_iff`: a fastest tuple exists as soon as one tuple
  is attained, and with the record standard exactly when some door is admissible.

## What is not

* **A record value.** No tuple is written into `fastest_noEntities`, so it is an existence
  statement, and a weak one. The lexicographic order on six natural numbers is a well-order, so
  by `exists_exactFastest_iff` it says exactly that some no-entity door is admissible with the
  record standard. It follows from `noEntities56`. The record itself is
  `ExactFastest vanilla .record .noEntities t` for the tuple `t` of the fastest door, and this
  file does not name that tuple.
* **Anything about the real game.** `vanilla` is a placeholder without a definition. Before it
  is defined, only what holds in every interpretation can be proved about it.
* **The end of the last movement in rank 1.** `Clear` reads block states. A block that a piston
  starts to move, or the head of a piston that starts to retract, leaves air in its cell at
  once and travels for up to two more game ticks. So what leaves the passage sideways stops
  counting in the game tick in which it starts, and the rule counts to the end of the movement.
  The difference is at most two game ticks and is not the same for every door, because a
  movement can be cut short. Ranks 2 to 4 wait for the end: the cell that a block moves into
  holds a moving block until it arrives. To close this gap a `View` would have to show where
  the blocks in motion are.
* **Entities in rank 1.** The rule speaks of the blocks in the hallway. `Clear` also asks that
  no entity shows or stands in the passage, so an entity that leaves late delays rank 1 here.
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
* **The category during an early input.** `Works` tests the box and the entity policy (`Fits`),
  the transport of the panel, the enclosed installation and the direct input on operations
  that start at rest. The operation that an early input starts ends in `ready`, as built and
  with a repeater. Nothing else is asked of it.
* **Ties.** The rule gives the title to the door that was completed first. `ExactFastest` is
  about the tuple: several doors may attain it, and no date is expressed.
* **Ranks 4 and 6 in the words of the rule.** The rule names them without defining them. They
  are read as the mirror images of ranks 2 and 5.
* **Visibility other than `Appears`.** "Visible from inside the hallway" is read as a change in
  what `Appears` tests: the passage and the four wall strips within the measured depth, and
  for the closed door the front only. A movement behind the walls that shows through them (the
  rule counts z-fighting) is not seen by a `View`.
* **The unit against a stopwatch.** Whether the deadline `n` is `n` game ticks of the rule or
  differs from it by a constant depends on where `vanilla.tick` puts the activation in its
  tick. The constant is the same for every door, and cancels in the two reset times.

This file has the definitions only. What is proved about them (the lemmas named below) is in
`SemiSeamless3x3SpeedLemmas.lean`, next to this file.
-/

namespace Redstone.Spec.SemiSeamless3x3

/-- The opened pattern of the hallway: no visible or impeding entity in the passage, and
every passage cell within the measured depth is air. The walls are not tested (`Appears`
tests them). A cell is air as soon as its block starts to move away. -/
def Clear (d : Layout) (b : Box) (v : View) : Prop :=
  (∀ p, d.passage p → ¬ v.visibleOrImpedingEntity p) ∧
  ∀ p, d.inDepth b p → d.passage p → v.blockAt p = .AIR

/-- Every cell of the panel holds its door block. -/
def Shut (d : Layout) (v : View) : Prop := ∀ p, d.panel p → v.blockAt p = quartz

/-- `n` game ticks after the tick of the activation, `P` holds, and it holds at every later
observation for as long as no input follows, whatever the environment does. -/
def SettledBy (g : Java26_3) (d : Layout) (h : Harness) (P : View → Prop) (l : g.State)
    (n : ℕ) : Prop :=
  ∀ cs : List g.Choice, cs.length = n + 1 →
    let r := operate g d h l true cs
    P (g.view r.last) ∧
      ∀ rest : List g.Choice, ∀ v ∈ (operate g d h r.last false rest).seen, P v

/-- After the tick of the activation and `n` more game ticks, a second activation in any later
game tick brings the door back to `ready back` within `bound back`. Returning to the invariant
is what "properly" asks for: the door remains functional. -/
def RearmedBy (g : Java26_3) (d : Layout) (h : Harness) (ready : Phase → g.State → Prop)
    (bound : Phase → ℕ) (back : Phase) (l : g.State) (n : ℕ) : Prop :=
  ∀ cs : List g.Choice, n + 1 ≤ cs.length →
    ∀ cs' : List g.Choice, cs'.length = bound back + 1 →
      ready back (operate g d h (operate g d h l true cs).last true cs').last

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

/-- The six ranks as the rule lists them: ranks 5 and 6 are the two reset times. -/
def Times.ruleRank (t : Times) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℤ ×ₗ ℤ :=
  toLex (t.opening, toLex (t.openingVisible, toLex (t.closing, toLex (t.closingVisible,
    toLex (t.openingReset, t.closingReset)))))

/-- The six deadlines of `t` hold for the door, from every state of its invariant `ready`:
the three of the opening from a closed door, the three of the closing from an open door. -/
structure Timed (g : Java26_3) (d : Layout) (b : Box) (h : Harness)
    (ready : Phase → g.State → Prop) (bound : Phase → ℕ) (t : Times) : Prop where
  opening : ∀ l, ready .closed l → SettledBy g d h (Clear d b) l t.opening
  openingVisible : ∀ l, ready .closed l →
    SettledBy g d h (Appears d b .opened) l t.openingVisible
  closing : ∀ l, ready .opened l → SettledBy g d h (Shut d) l t.closing
  closingVisible : ∀ l, ready .opened l →
    SettledBy g d h (Appears d b .closed) l t.closingVisible
  openingRearm : ∀ l, ready .closed l → RearmedBy g d h ready bound .closed l t.openingRearm
  closingRearm : ∀ l, ready .opened l → RearmedBy g d h ready bound .opened l t.closingRearm

/-- Some door of the category has the deadlines `t`. The door is `Admissible`, `w` and `bound`
are one of the builds that make it so (`Built`), and the times are those of this build as it
stands, driven by a repeater. -/
def Attains (g : Java26_3) (std : InputStandard) (pol : EntityPolicy) (t : Times) : Prop :=
  ∃ (d : Layout) (b : Box) (w : g.State) (bound : Phase → ℕ),
    Admissible g std pol d b ∧ Built g std pol d b w bound ∧
    ∃ ready, Works g d b pol .repeater .ordinary bound .opened w ready ∧
      Timed g d b .repeater ready bound t

/-- Attainment and a universal lower bound in the same fixed game and record category: no door
attains a tuple that is lexicographically smaller. -/
def ExactFastest (g : Java26_3) (std : InputStandard) (pol : EntityPolicy) (t : Times) : Prop :=
  Attains g std pol t ∧ ∀ u, Attains g std pol u → t.rank ≤ u.rank

end Redstone.Spec.SemiSeamless3x3
