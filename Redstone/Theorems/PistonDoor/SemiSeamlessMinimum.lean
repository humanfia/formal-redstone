import Redstone.Contraption.SemiSeamless3x3

/-! # Attainment and lower bounds for the two semi-seamless door categories -/

namespace Redstone.Contraption.SemiSeamless3x3

/-- The concrete direct-input schedule in the existing engine. -/
def directSchedule (d : Layout) (face : Direction) (press : Bool) (n : ℕ) : Schedule :=
  if press then .first [.use d.input face] n else .idle n

/-- Lift a one-tick simulation on the supported fragment to an actual complete direct-input
run of the repository engine. The relation includes the complete Level needed for a following
input; every related step must stay within the engine's execution bounds. -/
theorem direct_run_of_simulation (g : Java26_3) (d : Layout) (face : Direction)
    (related : g.State → Level → Prop)
    (step : ∀ s l, related s l → ∀ press : Bool,
      let next := rules.stepWith (if press then [.use d.input face] else []) l
      next.overflow = false ∧ related (g.tick d .direct press g.ordinaryChoice s).after next)
    (n : ℕ) (s : g.State) (l : Level) (press : Bool) (h : related s l) :
    related (operate g d .direct s press (List.replicate n g.ordinaryChoice)).last
      (rules.runSchedule (directSchedule d face press n) l) := by
  induction n generalizing s l press with
  | zero => cases press <;> exact h
  | succ n ih =>
    have head : directSchedule d face press (n + 1) =
        (if press then [.use d.input face] else []) :: directSchedule d face false n := by
      cases press <;> rfl
    simp only [head, List.replicate_succ, operate, Rules.runSchedule_cons]
    exact ih (g.tick d .direct press g.ordinaryChoice s).after
      (rules.stepWith (if press then [.use d.input face] else []) l) false (step s l h press).2

assert_standard_axioms direct_run_of_simulation

/-- Finite user histories of arbitrary length, with arbitrary waiting time at either endpoint.
The next action always starts in the world left by the previous action. -/
inductive History (g : Java26_3) (d : Layout) (h : Harness) (bound : Phase → ℕ)
    (start : Phase) (initial : g.State) : Phase → g.State → Prop
  | initialWorld : History g d h bound start initial start initial
  | wait {s l} : History g d h bound start initial s l → (c : g.Choice) →
      History g d h bound start initial s (g.tick d h false c l).after
  | toggle {s l} : History g d h bound start initial s l → (cs : List g.Choice) →
      cs.length = bound s.other + 1 →
      History g d h bound start initial s.other (operate g d h l true cs).last

theorem Works.ready_of_history {g d b e h mode bound start w ready}
    (ok : Works g d b e h mode bound start w ready) {s l}
    (past : History g d h bound start w s l) : ready s l := by
  induction past with
  | initialWorld => exact ok.start
  | wait _ c ih => exact (ok.wait _ _ c ih).1
  | toggle _ cs len ih => exact (ok.toggle _ _ cs ih len).1

assert_standard_axioms Works.ready_of_history

/-- One ordinary close/open round without external supplies or idle delay. -/
def roundTrip (g : Java26_3) (d : Layout) (h : Harness) (bound : Phase → ℕ) (l : g.State) :
    g.State :=
  let cs := fun s => List.replicate (bound s + 1) g.ordinaryChoice
  let shut := (operate g d h l true (cs .closed)).last
  (operate g d h shut true (cs .opened)).last

/-- A natural-valued stock cannot strictly decrease on every close/open round of a working
door. Per-container equality after every toggle would exclude legitimate circulating items. -/
theorem Works.some_round_preserves_stock {g d b e h mode bound w ready}
    (ok : Works g d b e h mode bound .opened w ready) (stock : g.State → ℕ) :
    ∃ l, History g d h bound .opened w .opened l ∧ ready .opened l ∧
      stock l ≤ stock (roundTrip g d h bound l) := by
  classical
  let reachable := fun n => ∃ l, History g d h bound .opened w .opened l ∧ stock l = n
  have existsStock : ∃ n, reachable n := ⟨stock w, w, .initialWorld, rfl⟩
  obtain ⟨l, past, hv⟩ := Nat.find_spec existsStock
  have close := past.toggle (List.replicate (bound .closed + 1) g.ordinaryChoice)
    (by simp [Phase.other])
  have again := close.toggle (List.replicate (bound .opened + 1) g.ordinaryChoice)
    (by simp [Phase.other])
  refine ⟨l, past, ok.ready_of_history past, ?_⟩
  rw [hv]
  exact Nat.find_min' existsStock ⟨_, again, rfl⟩

assert_standard_axioms Works.some_round_preserves_stock

/-- The rear can change while closed. The front approach and the panel plane are sufficient
for the same closed appearance, even when the two states differ behind the panel. -/
theorem closed_of_same_front {d : Layout} {b : Box} {v u : View} (h : Appears d b .closed v)
    (blocks : ∀ p, 0 ≤ (d.localPos p).z → u.blockAt p = v.blockAt p)
    (entities : ∀ p, 0 < (d.localPos p).z →
      (u.visibleOrImpedingEntity p ↔ v.visibleOrImpedingEntity p)) :
    Appears d b .closed u := by
  constructor
  · intro p hp _
    rw [blocks p (by rw [hp.2])]
    exact h.1 p hp rfl
  · constructor
    · intro p pass front
      have pos := front.resolve_left (by decide)
      exact fun ent => h.2.1 p pass front ((entities p pos).1 ent)
    · intro p dep front
      have pos := front.resolve_left (by decide)
      rw [blocks p pos.le]
      exact h.2.2 p dep front

assert_standard_axioms closed_of_same_front

/-- The registration emitted by the normal move loop certifies this source, destination
and carried state on both extension and sticky retraction. -/
theorem decode_carried (p : Pos) (f : Direction) (ext : Bool) (block : Block) :
    let dir := if ext then f else f.opposite
    decodeMove (p.step dir) { movedState := block, direction := f, extending := ext } =
      some ⟨p, dir, block⟩ := by
  cases ext <;> simp [decodeMove, BlockEntities.Piston.movementDirection]

assert_standard_axioms decode_carried

theorem minimum_iff (g : Java26_3) (s : InputStandard) (e : EntityPolicy) (n : ℕ) :
    ExactMinimum g s e n ↔ Achievable g s e n ∧ ∀ m < n, ¬ Achievable g s e m := by
  constructor
  · rintro ⟨existsAt, lower⟩
    exact ⟨existsAt, fun _ lt witness => (Nat.not_le_of_lt lt) (lower witness)⟩
  · rintro ⟨existsAt, smaller⟩
    refine ⟨existsAt, ?_⟩
    intro m hm
    by_contra! h
    exact smaller m h hm

assert_standard_axioms minimum_iff

theorem fits_allowed {d b e mode phase v} (h : Fits d b e mode phase v) :
    Fits d b .allowed mode phase v :=
  ⟨h.1, fun _ _ => trivial, h.2.2⟩

theorem Works.allowed {g d b e h mode bound start w ready}
    (work : Works g d b e h mode bound start w ready) :
    Works g d b .allowed h mode bound start w ready where
  start := work.start
  stable := by
    intro s l hs
    obtain ⟨visible, fit, access⟩ := work.stable s l hs
    exact ⟨visible, fits_allowed fit, access⟩
  wait := by
    intro s l c hs
    obtain ⟨next, seen⟩ := work.wait s l c hs
    exact ⟨next, fun v hv => ⟨(seen v hv).1, fits_allowed (seen v hv).2⟩⟩
  toggle := by
    intro s l cs hs hc
    obtain ⟨next, carried, seen⟩ := work.toggle s l cs hs hc
    exact ⟨next, carried, fun v hv => fits_allowed (seen v hv)⟩

theorem achievable_allowed {g s e n} (h : Achievable g s e n) : Achievable g s .allowed n := by
  obtain ⟨d, b, ⟨world, support, adj, w, bound, surv, run⟩, vol⟩ := h
  refine ⟨d, b, ⟨world, support, adj, w, bound, surv, ?_⟩, vol⟩
  intro h hh mode
  obtain ⟨ready, ok⟩ := run h hh mode
  exact ⟨ready, ok.allowed⟩

theorem allowed_le_restricted {g s m n}
    (ha : ExactMinimum g s .allowed m) (hn : ExactMinimum g s .noEntities n) : m ≤ n :=
  ha.2 (achievable_allowed hn.1)

assert_standard_axioms achievable_allowed
assert_standard_axioms allowed_le_restricted

/-- What a proof of the proposed values must establish; testing one door discharges
neither universal exclusion. The record input standard can be selected explicitly. -/
theorem proposed_iff (g : Java26_3) (s : InputStandard) :
    allowed55 g s ∧ noEntities56 g s ↔
      (Achievable g s .allowed 55 ∧ ∀ m < 55, ¬ Achievable g s .allowed m) ∧
      (Achievable g s .noEntities 56 ∧ ∀ m < 56, ¬ Achievable g s .noEntities m) :=
  and_congr (minimum_iff ..) (minimum_iff ..)

assert_standard_axioms proposed_iff

section Examples

private def layout55 : Layout :=
  ⟨⟨-11, -50, 39⟩, .north, ⟨-5, -46, 39⟩, ⟨-6, -46, 39⟩, .stone_button⟩
private def cell55 : Box := ⟨⟨-16, -50, 39⟩, ⟨-6, -46, 39⟩, by decide⟩

/-- The fixed floor belongs to the frame, lies outside the 55-cell cavity, and is filled
with quartz by the enclosure experiment. The floor never contributes a sixth row. -/
theorem floor55 (i : Fin 3) :
    let p : Pos := ⟨-11 + (i : ℤ), -51, 39⟩
    layout55.wall p ∧ ¬cell55.Contains p ∧ Exterior layout55 cell55 p = some quartz ∧
      cell55.volume = 55 := by
  fin_cases i <;> decide

example : (Box.mk ⟨0, 0, 0⟩ ⟨6, 7, 0⟩ (by decide)).volume = 56 := by decide

example : EntityPolicy.noEntities.admits "minecraft:falling_block" ∧
    EntityPolicy.noEntities.admits "minecraft:item" ∧
    ¬ EntityPolicy.noEntities.admits "minecraft:chest_minecart" := by
  simp [EntityPolicy.admits]

/-- A moving sticky block touches an exterior row of thirteen stones. The real resolver
cannot push this row; the same stroke works with one cell of separation. -/
private def againstWall (sticky : Block) (height : ℤ) : Level :=
  .ofCells ((⟨1, 0, 0⟩, sticky) :: (List.range 13).map fun i =>
    (⟨1 + (i : ℤ), height, 0⟩, .plain .stone))

theorem moving_sticky_clearance :
    [.plain .slime_block, .plain .honey_block].all (fun sticky =>
      !(PistonMotion.resolve (againstWall sticky 1) ⟨0,0,0⟩ .east true).1 &&
      (PistonMotion.resolve (againstWall sticky 2) ⟨0,0,0⟩ .east true).1) = true := by
  decide +kernel

assert_standard_axioms moving_sticky_clearance
assert_standard_axioms floor55

end Examples
end Redstone.Contraption.SemiSeamless3x3
