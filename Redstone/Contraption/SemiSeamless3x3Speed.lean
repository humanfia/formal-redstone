import Redstone.Contraption.SemiSeamless3x3

/-!
# The fastest regular semi-seamless 3×3 piston door

The speed category of the community rules (§4.3, "FASTEST") for the doors of
`Contraption/SemiSeamless3x3.lean`: the same hallway, the same interpretation of the game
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
  without entities, such a tuple exists.** Its proof is missing.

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
-/

namespace Redstone.Contraption.SemiSeamless3x3

/-- The opened pattern of the hallway: no visible or impeding entity in the passage, and
every passage cell within the measured depth is air. The walls are not tested (`Appears`
tests them). A cell is air as soon as its block starts to move away. -/
def Clear (d : Layout) (b : Box) (v : View) : Prop :=
  (∀ p, d.passage p → ¬ v.visibleOrImpedingEntity p) ∧
  ∀ p, d.inDepth b p → d.passage p → v.blockAt p = .AIR

/-- Every cell of the panel holds its door block. -/
def Shut (d : Layout) (v : View) : Prop := ∀ p, d.panel p → v.blockAt p = quartz

theorem Appears.clear {d : Layout} {b : Box} {v : View} (h : Appears d b .opened v) :
    Clear d b v :=
  ⟨fun p pass => h.2.1 p pass (Or.inl rfl),
    fun p dep pass => (h.2.2 p dep (Or.inl rfl)).1 pass⟩

assert_standard_axioms Appears.clear

theorem Appears.shut {d : Layout} {b : Box} {v : View} (h : Appears d b .closed v) :
    Shut d v :=
  fun p hp => h.1 p hp rfl

assert_standard_axioms Appears.shut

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

/-- Comparing by the tick from which the door can be operated again is comparing by the reset
times of the rule. -/
theorem Times.rank_le_iff (t u : Times) : t.rank ≤ u.rank ↔ t.ruleRank ≤ u.ruleRank := by
  simp only [Times.rank, Times.ruleRank, Times.openingReset, Times.closingReset,
    Prod.Lex.toLex_le_toLex']
  omega

assert_standard_axioms Times.rank_le_iff

theorem Times.rank_injective : Function.Injective Times.rank := by
  rintro ⟨a, b, c, d, e, f⟩ ⟨a', b', c', d', e', f'⟩ h
  simp only [Times.rank, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

assert_standard_axioms Times.rank_injective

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

/-- **In the real game there is a fastest regular semi-seamless 3×3 piston door without
entities**, for the record input standard: a tuple of six deadlines that a door attains and
that no door beats, rank by rank. Stated, not proved, and no record value is named: see "What
is not" at the head of this file. -/
theorem fastest_noEntities : ∃ t : Times, ExactFastest vanilla .record .noEntities t := sorry

/-- Every door that is timed here is counted by the volume statements. -/
theorem Attains.achievable {g : Java26_3} {std : InputStandard} {pol : EntityPolicy}
    {t : Times} (h : Attains g std pol t) : ∃ n, Achievable g std pol n := by
  obtain ⟨d, b, _, _, adm, _⟩ := h
  exact ⟨b.volume, d, b, adm, rfl⟩

assert_standard_axioms Attains.achievable

theorem ExactFastest.rank_eq {g : Java26_3} {std : InputStandard} {pol : EntityPolicy}
    {t u : Times} (ht : ExactFastest g std pol t) (hu : ExactFastest g std pol u) :
    t.rank = u.rank :=
  le_antisymm (ht.2 u hu.1) (hu.2 t ht.1)

/-- There is at most one fastest tuple. -/
theorem ExactFastest.unique {g : Java26_3} {std : InputStandard} {pol : EntityPolicy}
    {t u : Times} (ht : ExactFastest g std pol t) (hu : ExactFastest g std pol u) : t = u :=
  Times.rank_injective (ht.rank_eq hu)

assert_standard_axioms ExactFastest.rank_eq
assert_standard_axioms ExactFastest.unique

/-- The lexicographic order on six natural numbers is a well-order: as soon as one tuple is
attained, a least one is. -/
theorem exists_exactFastest {g : Java26_3} {std : InputStandard} {pol : EntityPolicy}
    (h : ∃ t, Attains g std pol t) : ∃ t, ExactFastest g std pol t := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨r, ⟨u, hu, rfl⟩, least⟩ :=
    (wellFounded_lt (α := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ)).has_min
      {r | ∃ u, Attains g std pol u ∧ u.rank = r} ⟨t.rank, t, ht, rfl⟩
  exact ⟨u, hu, fun v hv => not_lt.1 (least v.rank ⟨v, hv, rfl⟩)⟩

assert_standard_axioms exists_exactFastest

/-- A run of idle ticks can be cut in two. -/
theorem operate_idle_append (g : Java26_3) (d : Layout) (h : Harness) (s : g.State)
    (xs ys : List g.Choice) :
    (operate g d h s false (xs ++ ys)).last =
      (operate g d h (operate g d h s false xs).last false ys).last := by
  induction xs generalizing s with
  | nil => rfl
  | cons c xs ih =>
    simp only [List.cons_append, operate]
    exact ih _

/-- An operation can be cut after any of its ticks: what follows is idle. -/
theorem operate_append (g : Java26_3) (d : Layout) (h : Harness) (s : g.State) (first : Bool)
    {xs : List g.Choice} (hx : xs ≠ []) (ys : List g.Choice) :
    (operate g d h s first (xs ++ ys)).last =
      (operate g d h (operate g d h s first xs).last false ys).last := by
  cases xs with
  | nil => exact absurd rfl hx
  | cons c xs =>
    simp only [List.cons_append, operate]
    exact operate_idle_append ..

assert_standard_axioms operate_idle_append
assert_standard_axioms operate_append

/-- Idle ticks keep a working door in its phase, and it appears so at every observation. -/
theorem Works.idle {g : Java26_3} {d : Layout} {b : Box} {pol : EntityPolicy} {h : Harness}
    {mode : Installation} {bound : Phase → ℕ} {start : Phase} {w : g.State}
    {ready : Phase → g.State → Prop} (ok : Works g d b pol h mode bound start w ready)
    {s : Phase} {l : g.State} (hs : ready s l) (cs : List g.Choice) :
    ready s (operate g d h l false cs).last ∧
      ∀ v ∈ (operate g d h l false cs).seen, Appears d b s v := by
  induction cs generalizing l with
  | nil => exact ⟨hs, by simp [operate]⟩
  | cons c cs ih =>
    obtain ⟨next, now⟩ := ok.wait s l c hs
    obtain ⟨rest, later⟩ := ih next
    simp only [operate]
    refine ⟨rest, fun v hv => ?_⟩
    rcases List.mem_append.1 hv with hv | hv
    · exact (now v hv).1
    · exact later v hv

assert_standard_axioms Works.idle

/-- A working door appears in its new phase by its own deadline, and stays so. -/
theorem Works.settledBy {g : Java26_3} {d : Layout} {b : Box} {pol : EntityPolicy}
    {h : Harness} {mode : Installation} {bound : Phase → ℕ} {start : Phase} {w : g.State}
    {ready : Phase → g.State → Prop} (ok : Works g d b pol h mode bound start w ready)
    {s : Phase} {l : g.State} (hs : ready s l) :
    SettledBy g d h (Appears d b s.other) l (bound s.other) := by
  intro cs len
  obtain ⟨next, -, -⟩ := ok.toggle s l cs hs len
  exact ⟨(ok.stable _ _ next).1, fun rest => (ok.idle next rest).2⟩

assert_standard_axioms Works.settledBy

/-- A working door can be operated again once its own deadline has passed. -/
theorem Works.rearmedBy {g : Java26_3} {d : Layout} {b : Box} {pol : EntityPolicy}
    {h : Harness} {mode : Installation} {bound : Phase → ℕ} {start : Phase} {w : g.State}
    {ready : Phase → g.State → Prop} (ok : Works g d b pol h mode bound start w ready)
    {s : Phase} {l : g.State} (hs : ready s l) :
    RearmedBy g d h ready bound s l (bound s.other) := by
  intro cs len cs' len'
  have cut := operate_append g d h l true
    (List.ne_nil_of_length_eq_add_one (List.length_take_of_le len))
    (cs.drop (bound s.other + 1))
  rw [List.take_append_drop] at cut
  rw [cut]
  obtain ⟨next, -, -⟩ := ok.toggle s l _ hs (List.length_take_of_le len)
  have idle := (ok.idle next (cs.drop (bound s.other + 1))).1
  cases s <;> exact (ok.toggle _ _ cs' idle len').1

assert_standard_axioms Works.rearmedBy

theorem SettledBy.imp {g : Java26_3} {d : Layout} {h : Harness} {P Q : View → Prop}
    {l : g.State} {n : ℕ} (hP : SettledBy g d h P l n) (pq : ∀ v, P v → Q v) :
    SettledBy g d h Q l n :=
  fun cs len => ⟨pq _ (hP cs len).1, fun rest v hv => pq v ((hP cs len).2 rest v hv)⟩

assert_standard_axioms SettledBy.imp

/-- A working door has all six deadlines, bounded by its own `bound`: `Timed` is not an empty
condition. The door may be faster than this. -/
theorem Works.timed {g : Java26_3} {d : Layout} {b : Box} {pol : EntityPolicy} {h : Harness}
    {mode : Installation} {bound : Phase → ℕ} {start : Phase} {w : g.State}
    {ready : Phase → g.State → Prop} (ok : Works g d b pol h mode bound start w ready) :
    Timed g d b h ready bound
      ⟨bound .opened, bound .opened, bound .closed, bound .closed, bound .opened,
        bound .closed⟩ where
  opening := fun _ hl => (ok.settledBy hl).imp fun _ => Appears.clear
  openingVisible := fun _ hl => ok.settledBy hl
  closing := fun _ hl => (ok.settledBy hl).imp fun _ => Appears.shut
  closingVisible := fun _ hl => ok.settledBy hl
  openingRearm := fun _ hl => ok.rearmedBy hl
  closingRearm := fun _ hl => ok.rearmedBy hl

assert_standard_axioms Works.timed

/-- With the record standard, every admissible door attains a tuple of deadlines. -/
theorem Admissible.attains {g : Java26_3} {pol : EntityPolicy} {d : Layout} {b : Box}
    (h : Admissible g .record pol d b) : ∃ t, Attains g .record pol t := by
  have adm := h
  obtain ⟨-, -, -, w, bound, built⟩ := h
  obtain ⟨ready, ok⟩ := built.2 .repeater (Or.inl rfl) .ordinary
  exact ⟨_, d, b, w, bound, adm, built, ready, ok, ok.timed⟩

assert_standard_axioms Admissible.attains

/-- With the record standard, a fastest tuple exists exactly when some door is admissible.
An existence statement such as `fastest_noEntities` therefore names no record: the record is
the tuple. -/
theorem exists_exactFastest_iff (g : Java26_3) (pol : EntityPolicy) :
    (∃ t, ExactFastest g .record pol t) ↔ ∃ n, Achievable g .record pol n := by
  constructor
  · rintro ⟨_, ht, -⟩
    exact ht.achievable
  · rintro ⟨_, _, _, adm, -⟩
    exact exists_exactFastest adm.attains

assert_standard_axioms exists_exactFastest_iff

end Redstone.Contraption.SemiSeamless3x3
