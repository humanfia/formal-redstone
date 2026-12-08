import RedstoneProps.Simple2x2DoorIsPistonDoor.PistonDoor
import RedstoneProps.QuiescentLevelStaysForever.Circuit

/-!
# Lemmas about piston doors

The lemmas about the definitions of
`formal/RedstoneProps/RedstoneProps/Simple2x2DoorIsPistonDoor/PistonDoor.lean`: what follows from
them. The definitions are there; this file states and proves facts about them.
-/

namespace Redstone

namespace Spec

/-- `bounds` gives the least and the greatest. -/
theorem bounds_spec (vs : List ℤ) (lo hi : ℤ) (h : lo ≤ hi) :
    (bounds vs lo hi).1 ≤ lo ∧ hi ≤ (bounds vs lo hi).2 ∧
      (bounds vs lo hi).1 ≤ (bounds vs lo hi).2 ∧
      ∀ v ∈ vs, (bounds vs lo hi).1 ≤ v ∧ v ≤ (bounds vs lo hi).2 := by
  induction vs generalizing lo hi with
  | nil => simp [bounds, h]
  | cons v vs ih =>
    rw [bounds]
    split
    · next hv =>
      obtain ⟨h1, h2, h3, h4⟩ := ih v hi (by omega)
      refine ⟨by omega, h2, h3, fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨h1, by omega⟩
      · exact h4 u hu
    · split
      · next hv hv' =>
        obtain ⟨h1, h2, h3, h4⟩ := ih lo v (by omega)
        refine ⟨h1, by omega, h3, fun u hu => ?_⟩
        rcases List.mem_cons.1 hu with rfl | hu
        · exact ⟨by omega, h2⟩
        · exact h4 u hu
      · next hv hv' =>
        obtain ⟨h1, h2, h3, h4⟩ := ih lo hi h
        refine ⟨h1, h2, h3, fun u hu => ?_⟩
        rcases List.mem_cons.1 hu with rfl | hu
        · exact ⟨by omega, by omega⟩
        · exact h4 u hu

assert_standard_axioms bounds_spec

/-- Any two numbers of a list are less than its span apart. -/
theorem lt_span {vs : List ℤ} {u v : ℤ} (hu : u ∈ vs) (hv : v ∈ vs) : u - v < span vs := by
  cases vs with
  | nil => simp at hu
  | cons w ws =>
    obtain ⟨h1, h2, h3, h4⟩ := bounds_spec ws w w le_rfl
    have key : ∀ x ∈ w :: ws, (bounds ws w w).1 ≤ x ∧ x ≤ (bounds ws w w).2 := fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨h1, h2⟩
      · exact h4 x hx
    have a := key u hu
    have b := key v hv
    simp only [span]
    omega

assert_standard_axioms lt_span

namespace PistonDoor

variable (d : PistonDoor)

theorem length_toggle (n : ℕ) : (d.toggle n).length = n := by
  cases n <;> simp [toggle, Schedule.first, Schedule.idle]

assert_standard_axioms length_toggle

theorem length_cycle : d.cycle.length = d.openTicks + d.closeTicks := by
  simp [cycle, length_toggle]

assert_standard_axioms length_cycle

/-- The opened level is the level after the first `openTicks` game ticks of the cycle. -/
theorem opened_eq : d.opened = rules.runSchedule (d.cycle.take d.openTicks) d.level := by
  rw [cycle, List.take_left' (d.length_toggle _), opened]

assert_standard_axioms opened_eq

/-- The level after opening and closing is the level after the cycle. -/
theorem closedAgain_eq : d.closedAgain = rules.runSchedule d.cycle d.level := by
  rw [cycle, Rules.runSchedule_append, closedAgain, opened]

assert_standard_axioms closedAgain_eq

namespace Works

variable {d}

/-- After closing, the doorway is closed again. -/
theorem closes (h : d.Works) : d.IsClosed d.closedAgain := fun p hp => by
  rw [h.returns.blockAt_eq, h.closed p hp]

assert_standard_axioms closes

/-- **An opened door stays open**: as long as the input is not used, nothing comes into the
way, however many game ticks pass. -/
theorem stays_open (h : d.Works) (n : ℕ) : d.IsOpen (rules.steps n d.opened) := fun p hp => by
  rw [rules.blockAt_steps_of_quiescent h.opened_rest, h.opens p hp]

assert_standard_axioms stays_open

/-- **A closed door stays closed**, before it is first used. -/
theorem stays_closed (h : d.Works) (n : ℕ) : d.IsClosed (rules.steps n d.level) := fun p hp => by
  rw [rules.blockAt_steps_of_quiescent h.rest, h.closed p hp]

assert_standard_axioms stays_closed

/-- A door that has been opened and closed stays closed. -/
theorem stays_closed_again (h : d.Works) (n : ℕ) :
    d.IsClosed (rules.steps n d.closedAgain) := fun p hp => by
  rw [rules.blockAt_steps_of_quiescent h.closed_rest, h.closes p hp]

assert_standard_axioms stays_closed_again

/-- A level in which the doorway of a working door is closed is not one in which it is open. -/
theorem not_isOpen_of_isClosed (h : d.Works) {l : Level} (hc : d.IsClosed l) : ¬ d.IsOpen l := by
  intro ho
  obtain ⟨hx, hy, hz, ht⟩ := h.wellFormed
  have hmem : d.lo ∈ d.doorway := by
    have mem (a b : ℤ) (hab : a ≤ b) : a ∈ fromTo a b := by
      have hpos : 0 < (b - a + 1).toNat := by omega
      unfold fromTo
      exact List.mem_map.2 ⟨(0 : ℕ), List.mem_range.2 hpos, by simp⟩
    exact List.mem_flatMap.2 ⟨_, mem _ _ hx, List.mem_flatMap.2 ⟨_, mem _ _ hy,
      List.mem_map.2 ⟨_, mem _ _ hz, rfl⟩⟩⟩
  have hin : d.inPassage d.lo = true := by simp [inPassage, coord, hx, hy, hz]
  exact h.door_ne_air ((hc _ hmem).symm.trans (ho _ hin))

assert_standard_axioms not_isOpen_of_isClosed

/-- A closed door is not open: the two states of a working door differ. -/
theorem not_isOpen_level (h : d.Works) : ¬ d.IsOpen d.level := h.not_isOpen_of_isClosed h.closed

assert_standard_axioms not_isOpen_level

/-- Opening a working door takes at least one game tick: the input has to be used. -/
theorem openTicks_pos (h : d.Works) : 0 < d.openTicks := by
  rcases Nat.eq_zero_or_pos d.openTicks with h0 | h0
  · have ho := h.opens
    rw [opened, h0] at ho
    exact absurd ho h.not_isOpen_level
  · exact h0

assert_standard_axioms openTicks_pos

/-- Closing a working door takes at least one game tick: the input has to be used again. -/
theorem closeTicks_pos (h : d.Works) : 0 < d.closeTicks := by
  rcases Nat.eq_zero_or_pos d.closeTicks with h0 | h0
  · have hc := h.closes
    rw [closedAgain, h0] at hc
    exact absurd h.opens (h.not_isOpen_of_isClosed hc)
  · exact h0

assert_standard_axioms closeTicks_pos

end Works

/-- The trace is the list `ls`, if `ls` has the level after `k` game ticks at index `k`. -/
theorem trace_eq_of (ls : List Level) (hlen : ls.length = d.cycle.length + 1)
    (h : ∀ k (hk : k < ls.length), rules.runSchedule (d.cycle.take k) d.level = ls[k]) :
    d.trace = ls := by
  refine List.ext_getElem (by simp [trace, hlen]) fun k hk hk' => ?_
  simp [trace, h k hk']

assert_standard_axioms trace_eq_of

end PistonDoor

/-- Every working door bounds the least volume from above. -/
theorem minVolume_le {w h : ℕ} {d : PistonDoor} (hd : d.IsPistonDoor w h) :
    minVolume w h ≤ d.volume :=
  Nat.sInf_le ⟨d, hd, rfl⟩

assert_standard_axioms minVolume_le

end Spec

end Redstone
