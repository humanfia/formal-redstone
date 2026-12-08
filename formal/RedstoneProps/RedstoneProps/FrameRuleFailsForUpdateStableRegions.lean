import RedstoneProps.FrameRuleFailsAtDistanceTwo

/-!
# A frame-rule counterexample with update-stable starting regions

Ziyang's distance-two example uses a pending lamp tick and a two-delay repeater. The two
initial regions tolerate any single simple neighbour update in isolation. By tick four the union
has scheduled an additional turn-off; at tick eight its lamp and the isolated lamp disagree.
The two matching Java 26.3 recordings are in `conformance/data/scenarios/frame/frame-stable-lamp-*`.
-/

set_option Elab.async false

namespace Redstone.Frame

def tickKeys (l : Level) := l.ticks.map fun t => (t.pos, t.type, t.trigger, t.priority)

/-- The outcome of a single vanilla simple neighbour notification at an arbitrary target. -/
def probe (l : Level) (p : Pos) (source : BlockId) : Level :=
  (rules.run (Level.neighborChanged p source) l).2

def UpdateStable (l : Level) : Prop :=
  l.updateStack = [] ∧ l.updatesAdded = [] ∧ l.updateCount = 0 ∧
  ∀ (p : Pos) (source : BlockId),
    let post := probe l p source
    post.SameBlocks l ∧ tickKeys post = tickKeys l ∧ post.blockEvents = l.blockEvents

/-- Same frame-rule hypotheses and observation as the original, with two additional
preconditions on the initial regions (no condition on stability later in their runs). -/
def StableConjecture (r : ℕ) : Prop :=
  ∀ cA cB sA sB, UpdateStable (.ofCells cA) → UpdateStable (.ofCells cB) →
    FrameAgreement r cA cB sA sB

namespace StableLamp

def lamp : Pos := ⟨3, 1, 0⟩
def leverA : Pos := ⟨4, 1, 0⟩
def leverB : Pos := ⟨0, 1, 0⟩

def a : List (Pos × Block) :=
  [(lamp, .redstoneLamp ⟨true⟩), (⟨4, 0, 0⟩, .plain .stone),
    (leverA, .lever ⟨.floor, .north, true⟩)]

def b : List (Pos × Block) :=
  [(⟨0, 0, 0⟩, .plain .stone), (⟨1, 0, 0⟩, .plain .stone),
    (leverB, .lever ⟨.floor, .north, false⟩), (⟨1, 1, 0⟩, repeaterWest ⟨2, by decide, by decide⟩)]

def sa : Schedule :=
  [[.use leverA .up], [], [], [], [.use leverA .up], [.use leverA .up], [], []]
def sb : Schedule := .first [.use leverB .up] 8
def both : Schedule := sa.merge sb
def unionLevel := Level.ofCells (a ++ b)
def part := Level.ofCells a

checkpoints u := both from unionLevel
checkpoints v := sa from part

theorem eighth_tick :
    (rules.runSchedule both unionLevel).blockAt lamp = .redstoneLamp ⟨false⟩ ∧
    (rules.runSchedule sa part).blockAt lamp = .redstoneLamp ⟨true⟩ ∧
    (rules.runSchedule both unionLevel).overflow = false := by
  rw [u_run, v_run]
  circuit_decide

assert_standard_axioms eighth_tick

theorem second_turn_off :
    tickKeys (rules.runSchedule (both.take 4) unionLevel) = [(lamp, .redstone_lamp, 8, .normal)] ∧
    tickKeys (rules.runSchedule (sa.take 4) part) = [] := by
  circuit_decide

assert_standard_axioms second_turn_off

private def queued (cells : List (Pos × Block)) (p : Pos) (source : BlockId) : Level :=
  { Level.ofCells cells with updateStack := [.simple p source], updateCount := 1 }

/-- An idle updater runs the callback once and restores its bookkeeping when the callback
returns without a side effect. The level seen by the callback contains the active stack entry. -/
private theorem probe_eq_of_idle_callback (cells : List (Pos × Block)) (p : Pos) (src : BlockId)
    (h : ((rules.env maxDepth).block ((Level.ofCells cells).blockAt p)).neighborChanged p src false
      (queued cells p src) = ((), queued cells p src)) :
    probe (Level.ofCells cells) p src = Level.ofCells cells := by
  unfold probe Level.neighborChanged Level.Core.neighborChanged Level.Core.addAndRun Rules.run
  rw [Level.enqueueUpdate_eq]
  let next := ((rules.env maxDepth).block ((Level.ofCells cells).blockAt p)).neighborChanged
    p src false
  change (Level.runUpdatesLoop 6000000 (rules.env maxDepth)
    ((next (queued cells p src)).2.mapUpdater fun _ added count => ([], added, count))).2 = _
  rw [show next (queued cells p src) = _ from h]
  rfl

private theorem stable_from_cells (cells : List (Pos × Block))
    (support : ∀ p ∈ (Level.ofCells cells).occupied, p ∈ cells.map Prod.fst)
    (atCell : ∀ p ∈ cells.map Prod.fst, ∀ src,
      ((rules.env maxDepth).block ((Level.ofCells cells).blockAt p)).neighborChanged p src false
        (queued cells p src) = ((), queued cells p src)) : UpdateStable (.ofCells cells) := by
  refine ⟨rfl, rfl, rfl, fun p src => ?_⟩
  have unchanged : probe (.ofCells cells) p src = .ofCells cells := by
    apply probe_eq_of_idle_callback
    by_cases hp : p ∈ cells.map Prod.fst
    · exact atCell p hp src
    · have air : (Level.ofCells cells).blockAt p = .AIR := by
        by_contra hn
        exact hp (support p (Level.mem_occupied.2 hn))
      rw [air]
      rfl
  simp [unchanged, Level.SameBlocks]

theorem stable_a : UpdateStable (.ofCells a) := by
  apply stable_from_cells
  · circuit_decide
  · intro p hp src
    simp only [a, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rfl

set_option maxRecDepth 32768 in
-- Reduction crosses the generated dispatcher and the repeater's side-input and support queries.
theorem stable_b : UpdateStable (.ofCells b) := by
  apply stable_from_cells
  · circuit_decide
  · intro p hp src
    simp only [b, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rfl'

assert_standard_axioms stable_a
assert_standard_axioms stable_b

/-- Distances 1 and 2 cannot guarantee independent blocks, even for two initially
update-stable regions. This lower bound alone does not establish sufficiency at distance 3. -/
theorem not_stableConjecture (r : ℕ) (hr : r ≤ 1) : ¬ StableConjecture r := by
  intro h
  have sep : (a.all fun x => b.all fun y => decide (r < x.1.chebyshev y.1)) = true := by
    interval_cases r <;> decide
  have eq := (h a b sa sb stable_a stable_b (by decide) sep (by decide) (by decide) rfl
    (by decide) eighth_tick.2.2).1 lamp (by decide)
  change (rules.runSchedule both unionLevel).blockAt lamp =
    (rules.runSchedule sa part).blockAt lamp at eq
  rw [eighth_tick.1, eighth_tick.2.1] at eq
  contradiction

assert_standard_axioms not_stableConjecture

end StableLamp

/-- The earlier dust BUD fails the additional initial-stability test: a single update reveals
the lit state its isolated lamp had missed. -/
theorem closeA_not_updateStable : ¬ UpdateStable (.ofCells closeA) := by
  intro hs
  have h := (hs.2.2.2 closeLamp .redstone_wire).1.blockAt_eq closeLamp
  have lit : (probe (.ofCells closeA) closeLamp .redstone_wire).blockAt closeLamp =
      .redstoneLamp ⟨true⟩ := by circuit_decide
  have dark : (Level.ofCells closeA).blockAt closeLamp = .redstoneLamp ⟨false⟩ := by circuit_decide
  rw [lit, dark] at h
  contradiction

assert_standard_axioms closeA_not_updateStable

end Redstone.Frame
