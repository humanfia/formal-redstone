import RedstoneProps.FastestSemiSeamless3x3DoorExists.SemiSeamless3x3Speed
import RedstoneProps.SemiSeamless3x3MinimumCriterion.SemiSeamless3x3Lemmas

/-!
# Lemmas about the speed of regular semi-seamless 3×3 piston doors

The lemmas about the definitions of
`formal/RedstoneProps/RedstoneProps/FastestSemiSeamless3x3DoorExists/SemiSeamless3x3Speed.lean`:
what follows from them. The definitions are there; this file states and proves facts about them.
-/

namespace Redstone.Spec.SemiSeamless3x3

theorem Appears.clear {d : Layout} {b : Box} {v : View} (h : Appears d b .opened v) :
    Clear d b v :=
  ⟨fun p pass => h.2.1 p pass (Or.inl rfl),
    fun p dep pass => (h.2.2 p dep (Or.inl rfl)).1 pass⟩

assert_standard_axioms Appears.clear

theorem Appears.shut {d : Layout} {b : Box} {v : View} (h : Appears d b .closed v) :
    Shut d v :=
  fun p hp => h.1 p hp rfl

assert_standard_axioms Appears.shut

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

end Redstone.Spec.SemiSeamless3x3
