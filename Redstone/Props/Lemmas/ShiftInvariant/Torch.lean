import Redstone.Props.Lemmas.ShiftInvariant.Basic

/-!
# The time shift: the redstone torch and the block of redstone

The reactions of the redstone torch (`Component.Torch`) commute with the time shift. The torch
is the one block of the class that reads the game time: its burn-out list
(`Level.recentTorchToggles`) holds the times of its recent switches, and the shift moves them
with the clock, so that every comparison the torch makes comes out the same.
-/

namespace Redstone

namespace ShiftInvariant

open Level Component

shift_invariant_opaque

variable {K : Kinds} {m : Bool} {dt dc : ℕ}

theorem allowed_torch (k : Torch.Kind) : allowed K k.toBlock = true := by
  cases k <;> rfl

theorem torch_hasNeighborSignal_inv (k : Torch.Kind) (p : Pos) :
    InvM K m dt dc T (Torch.hasNeighborSignal k p) :=
  hasSignal_inv _ _

theorem torch_notifyNeighbors_inv (k : Torch.Kind) (p : Pos) :
    InvM K m dt dc T (Torch.notifyNeighbors k p) :=
  InvM.forM fun _ _ => updateNeighborsAt_inv _ _

theorem toggleCount_shiftR (l : Level) (g : JavaRandom) (p : Pos) :
    ((l.shiftR dt dc g).recentTorchToggles.filter (·.1 == p)).length =
      (l.recentTorchToggles.filter (·.1 == p)).length := by
  rw [Level.recentTorchToggles_shiftR, List.filter_map, List.length_map]
  rfl

theorem isToggledTooFrequently_inv (p : Pos) (add : Bool) :
    InvM K m dt dc T (Torch.isToggledTooFrequently p add) := by
  unfold Torch.isToggledTooFrequently
  dsimp only
  have hget : InvM K m dt dc T (get >>= fun l : Level => (pure (decide
      ((l.recentTorchToggles.filter (·.1 == p)).length ≥ Torch.maxRecentToggles)) : M Bool)) :=
    InvM.get_bind' (R := T) fun l g hl => ⟨by rw [toggleCount_shiftR], InvM.pure trivial⟩
  have hmod : InvM K m dt dc T (modify fun l : Level =>
      { l with recentTorchToggles := l.recentTorchToggles ++ [(p, l.gameTime)] } : M Unit) := by
    refine InvM.modify fun l g hl => ⟨?_, hl⟩
    cases l
    simp [Level.shiftR, Level.withRandom, Level.shiftStamped, Level.shift]
  inv [hget, hmod]

theorem dropWhile_toggles_shift (g : ℕ) (ts : List (Pos × ℕ)) :
    (ts.map fun e => (e.1, e.2 + dt)).dropWhile
        (fun e => decide (g + dt - e.2 > Torch.recentToggleTimer)) =
      (ts.dropWhile fun e => decide (g - e.2 > Torch.recentToggleTimer)).map
        fun e => (e.1, e.2 + dt) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.dropWhile_cons, Nat.add_sub_add_right]
    split
    · exact ih
    · rfl

theorem dropOldToggles_inv : InvM K m dt dc T Torch.dropOldToggles := by
  refine InvM.modify fun l g hl => ⟨?_, hl⟩
  have h := dropWhile_toggles_shift (dt := dt) l.gameTime l.recentTorchToggles
  cases l
  simp only [Level.shiftR, Level.withRandom, Level.shiftStamped, Level.shift, Level.mk.injEq, true_and,
    and_true] at h ⊢
  exact h

attribute [local irreducible] Torch.hasNeighborSignal Torch.notifyNeighbors
  Torch.isToggledTooFrequently Torch.dropOldToggles

theorem torch_tick_inv (k : Torch.Kind) (p : Pos) [At K none p] : InvM K m dt dc T (Torch.tick k p) := by
  unfold Torch.tick
  inv [torch_hasNeighborSignal_inv k p, dropOldToggles_inv, setBlock_inv p (allowed_torch _) _ _,
    isToggledTooFrequently_inv p _, scheduleTick_inv _ _ _ _, getBlock_inv _]

theorem torch_neighborChanged_inv (k : Torch.Kind) (p : Pos) :
    InvM K m dt dc T (Torch.neighborChanged k p) := by
  unfold Torch.neighborChanged
  refine InvM.bind (torch_hasNeighborSignal_inv k p) fun s _ => InvM.get_bind' fun l g hl =>
    ⟨by simp only [Level.willTickThisTick_shiftR], ?_⟩
  inv [scheduleTick_inv _ _ _ _]

theorem torch_updateShape_inv (k : Torch.Kind) (p : Pos) (d : Direction) :
    InvM K m dt dc (fun b => allowed K b = true) (Torch.updateShape k p d) := by
  unfold Torch.updateShape
  refine InvM.get_bind' fun l g hl =>
    ⟨by simp only [Torch.canSurvive, Level.supportAttrs_shiftR_apply]; rfl, ?_⟩
  refine InvM.ite (fun _ => InvM.pure rfl) fun _ => InvM.pure (allowed_torch k)

theorem behOK_torch (k : Torch.Kind) : BehOK K m dt dc (Torch.torch k) :=
  { behOK_inert (allowed_torch k) with
    signal := fun _ _ _ _ => rfl
    directSignal := fun _ _ _ _ => rfl
    neighborChanged := fun p _ _ _ => torch_neighborChanged_inv k p
    onPlace := fun p _ _ _ => torch_notifyNeighbors_inv k p
    affectNeighborsAfterRemoval := fun p _ _ =>
      InvM.ite (fun _ => torch_notifyNeighbors_inv k p) fun _ => InvM.pure trivial
    updateShape := fun p d _ _ _ _ => torch_updateShape_inv k p d
    tick := fun p => fun _ => torch_tick_inv k p }

theorem behOK_poweredBlock {self : Block} (h : allowed K self = true) :
    BehOK K m dt dc (Torch.poweredBlock self) :=
  { behOK_inert h with
    signal := fun _ _ _ _ => rfl
    directSignal := fun _ _ _ _ => rfl }

end ShiftInvariant

end Redstone
