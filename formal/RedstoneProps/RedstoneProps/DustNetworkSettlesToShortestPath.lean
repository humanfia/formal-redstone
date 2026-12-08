import RedstoneProps.DustPowersOnlyWhereConnected
import RedstoneProps.QuiescentLevelStaysForever.Axioms
import RedstoneProps.QuiescentLevelStaysForever.Base

/-!
# Settled powers on a directed dust network

A wire can read its neighbour or a diagonal wire according to both conductors' actual states.
For any fixed level and signal environment, a network is settled precisely when every wire
carries the greatest source strength less the number of edges travelled (truncated at zero).
A shortest path maximises a given source's contribution. This is a static characterization.
The directed-path argument was supplied by Ziyang.
-/

namespace Redstone.Component.Dust.Network

def Wire (l : Level) (p : Pos) : Prop := ∃ s, l.blockAt p = .redstoneWire s

abbrev stored (l : Level) (p : Pos) : ℕ := wireSignal (l.blockAt p)

/-- The positions that contribute to the actual wire-reach calculation in one direction. -/
def reads (l : Level) (p : Pos) (d : Direction) : List Pos :=
  let n := p.step d
  n :: (if isConductorAt l n (l.blockAt n) && !isConductorAt l (p.step .up) (l.blockAt (p.step .up))
    then [n.step .up] else if !isConductorAt l n (l.blockAt n) then [n.step .down] else [])

def Reaches (l : Level) (q p : Pos) : Prop :=
  ∃ d ∈ Direction.horizontals, q ∈ reads l p d

private theorem reach_le_iff (l : Level) (p : Pos) (d : Direction) (k : ℕ) :
    wireReach l p d ≤ k ↔ ∀ q ∈ reads l p d, stored l q ≤ k := by
  cases n : isConductorAt l (p.step d) (l.blockAt (p.step d)) <;>
    cases u : isConductorAt l (p.step .up) (l.blockAt (p.step .up)) <;>
    simp [wireReach, reads, n, u, Nat.max_le, stored]

private theorem incoming_le_iff (l : Level) (p : Pos) (k : ℕ) :
    incomingWireSignal l p ≤ k ↔ ∀ q, Reaches l q p → stored l q ≤ k + 1 := by
  constructor
  · intro h q ⟨d, hd, hq⟩
    have a := pred_le_incomingWireSignal l p d hd
    exact (reach_le_iff l p d (k + 1)).1 (by omega) q hq
  · intro h
    have a := incomingWireSignal_le l p (k + 1) fun d hd =>
      (reach_le_iff ..).2 fun q hq => h q ⟨d, hd, hq⟩
    omega

private theorem wire_of_pos {l : Level} {p : Pos} (h : 0 < stored l p) : Wire l p := by
  unfold stored wireSignal at h
  split at h
  · exact ⟨_, by assumption⟩
  · omega

inductive Path (l : Level) : Pos → Pos → ℕ → Prop
  | here {p} : Wire l p → Path l p p 0
  | next {a q p k} : Path l a q k → Reaches l q p → Wire l p → Path l a p (k + 1)

private theorem Path.startWire {l : Level} {a p k} (w : Path l a p k) : Wire l a := by
  induction w with
  | here hw => exact hw
  | next _ _ _ ih => exact ih

private theorem Path.endWire {l : Level} {a p k} (w : Path l a p k) : Wire l p := by
  cases w <;> assumption

def Settled (e : Env) (l : Level) : Prop :=
  ∀ p, Wire l p → stored l p = targetStrength e l p

def contributions (e : Env) (l : Level) (p : Pos) : Set ℕ :=
  {v | ∃ a k, Path l a p k ∧ v = blockSignal e l a - k}

private theorem path_bound {e : Env} {l : Level} (h : Settled e l) {a p k}
    (w : Path l a p k) : blockSignal e l a - k ≤ stored l p := by
  induction w with
  | here hw =>
    simp only [Nat.sub_zero]
    rw [h _ hw, targetStrength_eq_max]
    exact Nat.le_max_left ..
  | @next q p k _ hed hw ih =>
    have hi := (incoming_le_iff l p _).1 le_rfl q hed
    have ht := h p hw
    rw [targetStrength_eq_max] at ht
    omega

private theorem attained {e : Env} {l : Level} (h : Settled e l) (p : Pos) (hw : Wire l p) :
    stored l p ∈ contributions e l p := by
  have ht := h p hw
  rw [targetStrength_eq_max] at ht
  by_cases hs : stored l p ≤ blockSignal e l p
  · exact ⟨p, 0, .here hw, by omega⟩
  · have hi : incomingWireSignal l p = stored l p := by omega
    have hex : ∃ q, Reaches l q p ∧ stored l p < stored l q := by
      by_contra! hn
      have hb := (incoming_le_iff l p (stored l p - 1)).2 fun q hq => by
        have := hn q hq
        omega
      omega
    obtain ⟨q, hq, hg⟩ := hex
    have hle := (incoming_le_iff l p _).1 le_rfl q hq
    have hpow : stored l q = stored l p + 1 := by omega
    have h15 := wireSignal_le (l.blockAt q)
    obtain ⟨a, k, w, v⟩ := attained h q (wire_of_pos (by omega))
    exact ⟨a, k + 1, .next w hq hw, by omega⟩
termination_by 15 - stored l p
decreasing_by
  have := wireSignal_le (l.blockAt q)
  change stored l q ≤ 15 at this
  omega

/-- Arbitrary geometry, including cycles, vertical steps, disconnected or empty networks. -/
theorem settled_iff_greatest (e : Env) (l : Level) :
    Settled e l ↔ ∀ p, Wire l p → IsGreatest (contributions e l p) (stored l p) := by
  constructor
  · intro h p hw
    refine ⟨attained h p hw, ?_⟩
    rintro _ ⟨a, k, w, rfl⟩
    exact path_bound h w
  · intro h p hw
    rw [targetStrength_eq_max]
    have hp := h p hw
    apply Nat.le_antisymm
    · obtain ⟨a, k, w, hv⟩ := hp.1
      cases w with
      | here => omega
      | @next q _ k prior edge _ =>
        have hq : Wire l q := by cases prior <;> assumption
        have hb := (h q hq).2 (show blockSignal e l _ - k ∈ contributions e l q from
          ⟨_, k, prior, rfl⟩)
        have hi := (incoming_le_iff l _ _).1 le_rfl q edge
        omega
    · apply max_le
      · exact hp.2 ⟨p, 0, .here hw, by simp⟩
      · apply (incoming_le_iff ..).2
        intro q edge
        by_cases hz : stored l q = 0
        · omega
        obtain ⟨a, k, w, hv⟩ := (h q (wire_of_pos (by omega))).1
        have hb := hp.2 (show blockSignal e l a - (k + 1) ∈ contributions e l p from
          ⟨a, k + 1, .next w edge hw, rfl⟩)
        omega

assert_standard_axioms settled_iff_greatest

/-- A positive settled wire needs a source less than fifteen directed wire steps away.
This bounds the portion of this fixed network needed to explain a positive reading. -/
theorem positive_has_short_source {e : Env} {l : Level} (settled : Settled e l) {p : Pos}
    (positive : 0 < stored l p) :
    ∃ a k, Path l a p k ∧ k < 15 ∧ blockSignal e l a = stored l p + k := by
  obtain ⟨a, k, route, eq⟩ := attained settled p (wire_of_pos positive)
  have bound := blockSignal_le e l a
  exact ⟨a, k, route, by omega, by omega⟩

assert_standard_axioms positive_has_short_source

/-- Shortest directed path length between two reachable wire sites. -/
noncomputable def distance (l : Level) (a p : Pos) (h : ∃ k, Path l a p k) : ℕ :=
  by classical exact Nat.find h

def shortestContributions (e : Env) (l : Level) (p : Pos) : Set ℕ :=
  {v | ∃ (a : Pos) (h : ∃ k, Path l a p k), v = blockSignal e l a - distance l a p h}

private theorem shortest_subset (e : Env) (l : Level) (p : Pos) :
    shortestContributions e l p ⊆ contributions e l p := by
  classical
  rintro _ ⟨a, reach, rfl⟩
  exact ⟨a, _, Nat.find_spec reach, rfl⟩

private theorem shorten {e : Env} {l : Level} {p : Pos} {x : ℕ}
    (hx : x ∈ contributions e l p) : ∃ y ∈ shortestContributions e l p, x ≤ y := by
  classical
  obtain ⟨a, k, path, rfl⟩ := hx
  have reach : ∃ n, Path l a p n := ⟨k, path⟩
  exact ⟨_, ⟨a, reach, rfl⟩, Nat.sub_le_sub_left (Nat.find_min' reach path) _⟩

/-- For each dust position the maximum ranges over precisely its reachable sources, using
shortest directed distance. An isolated wire contributes its own source at distance zero. -/
theorem settled_iff_shortest (e : Env) (l : Level) :
    Settled e l ↔ ∀ p, Wire l p → IsGreatest (shortestContributions e l p) (stored l p) := by
  rw [settled_iff_greatest]
  constructor
  · intro h p hp
    obtain ⟨y, ys, hy⟩ := shorten ((h p hp).1)
    have eq := Nat.le_antisymm hy ((h p hp).2 (shortest_subset e l p ys))
    exact ⟨eq.symm ▸ ys, fun _ hx => (h p hp).2 (shortest_subset e l p hx)⟩
  · intro h p hp
    refine ⟨shortest_subset e l p (h p hp).1, ?_⟩
    intro x hx
    obtain ⟨y, ys, hy⟩ := shorten hx
    exact hy.trans ((h p hp).2 ys)

assert_standard_axioms settled_iff_shortest

/-- Once the source-path contributions are fixed, a second settled power assignment cannot
choose a different value. No independence of a changing source or conductor is assumed. -/
theorem unique_of_same_contributions {e f : Env} {l m : Level} {p : Pos}
    (hl : Settled e l) (hm : Settled f m) (wl : Wire l p) (wm : Wire m p)
    (same : contributions e l p = contributions f m p) : stored l p = stored m p := by
  have a := (settled_iff_greatest e l).1 hl p wl
  have b := (settled_iff_greatest f m).1 hm p wm
  rw [same] at a
  exact a.unique b

assert_standard_axioms unique_of_same_contributions

/-- Directed paths depend only on the wire sites and which sites reach each other. -/
private theorem map_path {l m : Level} (sites : ∀ p, Wire l p → Wire m p)
    (edges : ∀ q p, Wire l q → Wire l p → Reaches l q p → Reaches m q p) {a p k}
    (path : Path l a p k) : Path m a p k := by
  induction path with
  | here hw => exact .here (sites _ hw)
  | next prior edge hw ih =>
    exact .next ih (edges _ _ prior.endWire hw edge) (sites _ hw)

/-- Equal directed topology and muted source readings determine every settled wire power
even in two different levels. -/
theorem unique_of_same_network {e f : Env} {l m : Level}
    (hl : Settled e l) (hm : Settled f m)
    (sites : ∀ p, Wire l p ↔ Wire m p)
    (edges : ∀ q p, Wire l q → Wire l p → (Reaches l q p ↔ Reaches m q p))
    (sources : ∀ p, Wire l p → blockSignal e l p = blockSignal f m p)
    {p : Pos} (hp : Wire l p) : stored l p = stored m p := by
  apply unique_of_same_contributions hl hm hp ((sites _).1 hp)
  ext x
  constructor
  · rintro ⟨a, k, path, hx⟩
    have wa := path.startWire
    exact ⟨a, k, map_path (fun q => (sites q).1)
      (fun q r hq hr => (edges q r hq hr).1) path, (sources a wa) ▸ hx⟩
  · rintro ⟨a, k, path, hx⟩
    have wa := path.startWire
    exact ⟨a, k, map_path (fun q => (sites q).2)
      (fun q r hq hr => (edges q r ((sites q).2 hq) ((sites r).2 hr)).2) path,
      (sources a ((sites _).2 wa)).symm ▸ hx⟩

assert_standard_axioms unique_of_same_network

end Redstone.Component.Dust.Network
