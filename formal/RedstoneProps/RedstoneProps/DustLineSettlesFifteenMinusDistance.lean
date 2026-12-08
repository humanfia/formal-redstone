import RedstoneProps.DustPowersOnlyWhereConnected
import RedstoneProps.QuiescentLevelStaysForever.Circuit

/-!
# A straight line of dust, for every length

`formal/RedstoneProps/RedstoneProps/DustPowersOnlyWhereConnected.lean` has what one piece of dust
should have (`targetStrength`, the game's `calculateTargetStrength`): the larger of the signal of
the blocks around it and one less than the strongest dust that reaches it. This file takes the step
to a whole line, by induction over its length: **a straight line of `n` pieces of dust fed with 15
at its first piece is at rest exactly when the `i`-th piece has power `15 - i`**, for every `n`
(`settled_iff`). From the sixteenth piece on the power is 0 (`15 - i` is the truncated difference of
natural numbers), so a line longer than fifteen is covered too.

## The line

`linePos p d i` is the position `i` blocks from `p` in the horizontal direction `d`. The
hypotheses (`Line env l p d n`) are about the level around each piece, one piece at a time, and
nothing else:

* `source`: the first piece receives 15 from a block that is not dust (`blockSignal`): a lever
  beside it, a block of redstone, a lit torch, a powered repeater pointing at it
  (`targetStrength_of_source` is the usual way to show it);
* `quiet`: no other piece receives a signal from a block that is not dust;
* `reach`: no dust reaches a piece from a horizontal direction (`wireReach`: beside it, or one
  level up or down, as the game reads it) with more power than the stronger of the two pieces
  next to it on the line (none after the last piece, none before the first). On a floor of
  stone with air around the line, the only dust that reaches a piece is that of its two
  neighbours on the line.

The power of the pieces is what the blocks say, `wireSignal (l.blockAt (linePos p d i))`;
nothing else is assumed about them. "At rest" is that every piece has the power it should have
(`power = targetStrength`); `Dust.neighborChanged_of_settled` says that such a piece does
nothing when it receives a neighbour update.

## What is proved

* `targetStrength_first`, `targetStrength_line`: what a piece of the line should have, from its
  neighbours on the line: 15 for the first, one less than the stronger neighbour for the
  others.
* `decay_of_chain`: the arithmetic: a sequence with `f 0 = 15` in which every later term is one
  less than the larger of its two neighbours (none after the last) is `15 - i`. The step is a
  downward induction (no term is larger than its predecessor less one), then an upward one.
* **`settled_iff`**: the line is at rest exactly when the powers are `15, 14, 13, ...`. The
  direction `→` says that the decaying line is the *only* state of rest; `←` that it *is* one.
* `power_le`: in a line at rest, the piece `i` never has more than `15 - i`; in particular the
  sixteenth piece and those after it have no power (`power_eq_zero_of_le`).
* `Example.line`, `Example.settled`: the hypotheses are not empty. A lever that is on and
  three pieces of dust east of it on a floor of stone form a `Line`, checked by evaluation, and
  the powers 15, 14, 13 make it `Settled`, by `settled_iff`.

## Left out

* That a run *reaches* the state of rest. Switching the source on runs `updatePowerStrength`
  piece by piece, through neighbour updates that may reach any block of the level; that the run
  of one game tick ends with every piece settled is a statement about the whole update loop,
  and is proved for concrete lines by evaluation
  (`formal/RedstoneProps/RedstoneProps/DustLosesOnePerBlock.lean`,
  `formal/RedstoneProps/RedstoneProps/DustRangeIsFifteen.lean`). A general version needs the frame
  rule that `formal/RedstoneProps/RedstoneProps/FrameRuleFailsAtDistanceTwo.lean` states and does
  not prove.
* Lines that turn or climb, and dust that receives a signal along the way: `reach` and `quiet`
  exclude them. A line that climbs a staircase satisfies the hypotheses when the steps are
  written into `reach` (dust one level up or down is part of `wireReach`), but the lemma that
  derives `reach` from the blocks of a staircase is not written.
-/

set_option Elab.async false

namespace Redstone.Component.Dust

private theorem ite_of_pos {α : Sort _} {c : Prop} [Decidable c] {t e : α} (h : c) :
    ite c t e = t := by
  simp [h]

private theorem ite_of_neg {α : Sort _} {c : Prop} [Decidable c] {t e : α} (h : ¬c) :
    ite c t e = e := by
  simp [h]

/-- The position `i` blocks from `p` in the direction `d`. -/
def linePos (p : Pos) (d : Direction) (i : ℕ) : Pos := (fun q => q.step d)^[i] p

@[simp]
theorem linePos_zero (p : Pos) (d : Direction) : linePos p d 0 = p := rfl

theorem linePos_succ (p : Pos) (d : Direction) (i : ℕ) :
    linePos p d (i + 1) = (linePos p d i).step d :=
  Function.iterate_succ_apply' _ _ _

/-- One step back along the line. -/
theorem linePos_succ_opposite (p : Pos) (d : Direction) (i : ℕ) :
    (linePos p d (i + 1)).step d.opposite = linePos p d i := by
  rw [linePos_succ, Pos.step_opposite_step]

/-- The power of the dust at the `i`-th position of the line (zero if there is no dust). -/
def linePower (l : Level) (p : Pos) (d : Direction) (i : ℕ) : ℕ :=
  wireSignal (l.blockAt (linePos p d i))

/-- The power of the next piece of a line of `n` pieces, zero after the last. -/
def nextPower (l : Level) (p : Pos) (d : Direction) (n i : ℕ) : ℕ :=
  if i + 1 < n then linePower l p d (i + 1) else 0

/-- The power of the previous piece, zero before the first. -/
def prevPower (l : Level) (p : Pos) (d : Direction) (i : ℕ) : ℕ :=
  if 0 < i then linePower l p d (i - 1) else 0

/-- A straight line of `n` pieces of dust from `p` in the horizontal direction `d`, fed with 15
at its first piece, with nothing else around it that gives a signal or is dust (see the top of
the file). -/
structure Line (env : Env) (l : Level) (p : Pos) (d : Direction) (n : ℕ) : Prop where
  /-- The direction of the line is horizontal. -/
  horizontal : d ∈ Direction.horizontals
  /-- The first piece receives 15 from a block that is not dust. -/
  source : 0 < n → blockSignal env l p = 15
  /-- No other piece receives a signal from a block that is not dust. -/
  quiet : ∀ i, 0 < i → i < n → blockSignal env l (linePos p d i) = 0
  /-- No dust reaches a piece with more than the stronger of its neighbours on the line. -/
  reach : ∀ i < n, ∀ e ∈ Direction.horizontals,
    wireReach l (linePos p d i) e ≤ max (nextPower l p d n i) (prevPower l p d i)

theorem opposite_mem_horizontals {d : Direction} (h : d ∈ Direction.horizontals) :
    d.opposite ∈ Direction.horizontals := by
  simp only [Direction.horizontals, List.mem_cons, List.mem_nil_iff, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> simp [Direction.opposite]

variable {env : Env} {l : Level} {p : Pos} {d : Direction} {n : ℕ}

/-- What reaches a piece of the line from dust is one less than the stronger of its two
neighbours on the line. -/
theorem incomingWireSignal_line (h : Line env l p d n) {i : ℕ} (hi : i < n) :
    incomingWireSignal l (linePos p d i) =
      max (nextPower l p d n i) (prevPower l p d i) - 1 := by
  apply le_antisymm
  · exact incomingWireSignal_le _ _ _ (h.reach i hi)
  · have hnext : nextPower l p d n i - 1 ≤ incomingWireSignal l (linePos p d i) := by
      unfold nextPower
      split_ifs
      · have h₁ := pred_le_incomingWireSignal l (linePos p d i) d h.horizontal
        have h₂ := wireSignal_le_wireReach l (linePos p d i) d
        rw [← linePos_succ] at h₂
        unfold linePower
        omega
      · exact Nat.zero_le _
    have hprev : prevPower l p d i - 1 ≤ incomingWireSignal l (linePos p d i) := by
      unfold prevPower
      split_ifs with h0
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have h₁ := pred_le_incomingWireSignal l (linePos p d (j + 1)) d.opposite
          (opposite_mem_horizontals h.horizontal)
        have h₂ := wireSignal_le_wireReach l (linePos p d (j + 1)) d.opposite
        rw [linePos_succ_opposite] at h₂
        unfold linePower
        simp only [Nat.add_sub_cancel]
        omega
      · exact Nat.zero_le _
    rcases le_total (nextPower l p d n i) (prevPower l p d i) with hle | hle
    · rw [max_eq_right hle]; exact hprev
    · rw [max_eq_left hle]; exact hnext

/-- **The first piece should have 15.** -/
theorem targetStrength_first (h : Line env l p d n) (hn : 0 < n) :
    targetStrength env l p = 15 := by
  have h₁ := incomingWireSignal_le_14 l p
  rw [targetStrength_eq_max, h.source hn]
  exact max_eq_left (by omega)

/-- **Every later piece should have one less than the stronger of its neighbours on the
line.** -/
theorem targetStrength_line (h : Line env l p d n) {i : ℕ} (h0 : 0 < i) (hi : i < n) :
    targetStrength env l (linePos p d i) =
      max (nextPower l p d n i) (prevPower l p d i) - 1 := by
  rw [targetStrength_eq_max, h.quiet i h0 hi, incomingWireSignal_line h hi, Nat.zero_max]

/-! ### The arithmetic -/

/-- **A sequence that loses one per step.** Let `f 0 = 15` and let every later term of the first
`n` be one less than the larger of its predecessor and its successor (no successor for the last
term). Then the `i`-th term is `15 - i`. -/
theorem decay_of_chain (f : ℕ → ℕ) (n : ℕ) (h0 : 0 < n → f 0 = 15)
    (hstep : ∀ i, 0 < i → i < n →
      f i = max (if i + 1 < n then f (i + 1) else 0) (f (i - 1)) - 1) :
    ∀ i < n, f i = 15 - i := by
  -- Downward: no term is larger than its predecessor less one.
  have down : ∀ k i, n = i + 1 + k → 0 < i → f i ≤ f (i - 1) - 1 := by
    intro k
    induction k with
    | zero =>
      intro i hn hi
      have := hstep i hi (by omega)
      rw [ite_of_neg (by omega), Nat.zero_max] at this
      omega
    | succ k ih =>
      intro i hn hi
      have hs := hstep i hi (by omega)
      rw [ite_of_pos (by omega)] at hs
      have hnext := ih (i + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hnext
      rcases le_total (f (i + 1)) (f (i - 1)) with hle | hle
      · rw [max_eq_right hle] at hs; omega
      · rw [max_eq_left hle] at hs; omega
  -- So every later term is its predecessor less one.
  have pred : ∀ i, 0 < i → i < n → f i = f (i - 1) - 1 := by
    intro i hi hin
    have hle := down (n - (i + 1)) i (by omega) hi
    have hs := hstep i hi hin
    have : f (i - 1) - 1 ≤ f i := by
      rw [hs]
      exact Nat.sub_le_sub_right (le_max_right _ _) 1
    omega
  intro i
  induction i with
  | zero => intro hn; exact h0 hn
  | succ i ih =>
    intro hi
    rw [pred (i + 1) (by omega) hi, Nat.add_sub_cancel, ih (by omega)]
    omega

/-! ### The line at rest -/

/-- Every piece of the line has the power it should have. -/
def Settled (env : Env) (l : Level) (p : Pos) (d : Direction) (n : ℕ) : Prop :=
  ∀ i < n, linePower l p d i = targetStrength env l (linePos p d i)

/-- **A straight line of dust is at rest exactly when its powers fall by one per block from
15.** For every length `n`: the decaying line is a state of rest, and the only one. -/
theorem settled_iff (h : Line env l p d n) :
    Settled env l p d n ↔ ∀ i < n, linePower l p d i = 15 - i := by
  constructor
  · intro hs
    apply decay_of_chain (linePower l p d) n
    · intro hn
      rw [hs 0 hn, linePos_zero, targetStrength_first h hn]
    · intro i h0 hi
      rw [hs i hi, targetStrength_line h h0 hi]
      unfold nextPower prevPower
      rw [ite_of_pos h0]
  · intro hp i hi
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · have := hp 0 hi
      rw [linePos_zero, targetStrength_first h hi]
      omega
    · rw [targetStrength_line h h0 hi, hp i hi]
      unfold nextPower prevPower
      rw [ite_of_pos h0, hp (i - 1) (by omega)]
      split_ifs with hn
      · rw [hp (i + 1) hn, max_def]
        split_ifs <;> omega
      · rw [max_def]
        split_ifs <;> omega

/-- In a line at rest the piece `i` has at most `15 - i`. -/
theorem power_le (h : Line env l p d n) (hs : Settled env l p d n) {i : ℕ} (hi : i < n) :
    linePower l p d i ≤ 15 - i :=
  Nat.le_of_eq ((settled_iff h).1 hs i hi)

/-- **A signal goes fifteen blocks and no further**: in a line at rest, the sixteenth piece and
every one after it have no power. -/
theorem power_eq_zero_of_le (h : Line env l p d n) (hs : Settled env l p d n) {i : ℕ}
    (hi : i < n) (h15 : 15 ≤ i) : linePower l p d i = 0 := by
  have := power_le h hs hi
  omega

/-! ### The hypotheses on a concrete level -/

namespace Example

/-- A dust line of three pieces east of a lever that is on, on a floor of stone, with the
powers the line has at rest. -/
def level : Level :=
  .ofCells ((List.range 4).map (fun x => ((⟨x, 0, 0⟩ : Pos), Block.plain .stone)) ++
    [(⟨0, 1, 0⟩, .lever ⟨.floor, .north, true⟩),
      (⟨1, 1, 0⟩,
        blk% "minecraft:redstone_wire[east=side,north=none,power=15,south=none,west=side]"),
      (⟨2, 1, 0⟩,
        blk% "minecraft:redstone_wire[east=side,north=none,power=14,south=none,west=side]"),
      (⟨3, 1, 0⟩,
        blk% "minecraft:redstone_wire[east=side,north=none,power=13,south=none,west=side]")])

/-- The three pieces form a line in the sense of `Line`, under the rules of the game. -/
theorem line : Line (rules.env maxDepth) level ⟨1, 1, 0⟩ .east 3 where
  horizontal := by decide
  source _ := by circuit_decide
  quiet i h0 hi := by interval_cases i <;> circuit_decide
  reach := by circuit_decide

/-- The line is at rest: its powers are 15, 14 and 13. -/
theorem settled : Settled (rules.env maxDepth) level ⟨1, 1, 0⟩ .east 3 :=
  (settled_iff line).2 (by circuit_decide)

end Example

end Redstone.Component.Dust

assert_standard_axioms Redstone.Component.Dust.Example.line
assert_standard_axioms Redstone.Component.Dust.Example.settled
assert_standard_axioms Redstone.Component.Dust.incomingWireSignal_line
assert_standard_axioms Redstone.Component.Dust.targetStrength_first
assert_standard_axioms Redstone.Component.Dust.targetStrength_line
assert_standard_axioms Redstone.Component.Dust.decay_of_chain
assert_standard_axioms Redstone.Component.Dust.settled_iff
assert_standard_axioms Redstone.Component.Dust.power_le
assert_standard_axioms Redstone.Component.Dust.power_eq_zero_of_le
