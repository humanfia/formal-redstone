import Redstone.Props.Lemmas.ShiftInvariant.Basic

/-!
# The time shift: redstone dust

The reactions of redstone dust (`Component.Dust`) commute with the time shift. Dust reads no
clock and schedules no tick: its shape and its power are computed from the blocks around it
and from the signals they give, and it sends neighbour updates. So the proof is the size of
its code and no more: the functions that read the level only read its blocks
(`dust_*_congr`), and the signal dust computes for itself is read in an environment in which
dust gives none (`Component.Dust.muted`), which is as good as the one it is made from
(`sigOK_muted`).
-/

namespace Redstone

namespace ShiftInvariant

open Level Component

shift_invariant_opaque

variable {K : Kinds} {m : Bool} {dt dc : ℕ}

theorem allowed_wire (s : Blocks.RedstoneWire) : allowed K (.redstoneWire s) = true := rfl

/-! ### What dust reads of the level: its blocks, and the faces they have -/

theorem dust_connectionState_congr {l l' : Level} (h : l'.blockAt = l.blockAt)
    (h' : l'.supportAttrs = l.supportAttrs)
    (s : Blocks.RedstoneWire) (p : Pos) :
    Dust.connectionState l' s p = Dust.connectionState l s p := by
  unfold Dust.connectionState Dust.missingConnections Dust.connectingSide Dust.canConnectUp
    Dust.canSurviveOn Dust.isConductorAt Dust.isFaceSturdyAt
  rw [h, h']

theorem dust_signal_congr {l l' : Level} (h : l'.blockAt = l.blockAt)
    (h' : l'.supportAttrs = l.supportAttrs)
    (s : Blocks.RedstoneWire) (p : Pos) (d : Direction) :
    Dust.signal s l' p d = Dust.signal s l p d := by
  unfold Dust.signal
  rw [dust_connectionState_congr h h']

theorem dust_updateShape_congr {l l' : Level} (h : l'.blockAt = l.blockAt)
    (h' : l'.supportAttrs = l.supportAttrs)
    (s : Blocks.RedstoneWire) (p : Pos) (d : Direction) (neighbor : Block) :
    Dust.updateShape s l' p d neighbor = Dust.updateShape s l p d neighbor := by
  unfold Dust.updateShape Dust.connectionState Dust.missingConnections Dust.connectingSide
    Dust.canConnectUp Dust.canSurviveOn Dust.isConductorAt Dust.isFaceSturdyAt
  rw [h, h']

theorem dust_incomingWireSignal_congr {l l' : Level} (h : l'.blockAt = l.blockAt)
    (h' : l'.supportAttrs = l.supportAttrs) (p : Pos) :
    Dust.incomingWireSignal l' p = Dust.incomingWireSignal l p := by
  unfold Dust.incomingWireSignal Dust.isConductorAt
  rw [h, h']

/-- The shape update of dust gives dust or air. -/
theorem allowed_dust_updateShape (s : Blocks.RedstoneWire) (l : Level) (p : Pos) (d : Direction)
    (neighbor : Block) : allowed K (Dust.updateShape s l p d neighbor) = true := by
  unfold Dust.updateShape
  dsimp only
  (repeat' split) <;> rfl

/-- The environment in which dust gives no signal is as good as the one it is made from. -/
theorem sigOK_muted {env : Env} (h : SigOK K dt dc env) : SigOK K dt dc (Dust.muted env) := by
  intro b hb p hp
  unfold Dust.muted
  dsimp only
  split
  · exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · exact h b hb p hp

theorem dust_targetStrength_shiftR {env : Env} (henv : SigOK K dt dc env) {l : Level}
    (hl : Joint K l) (g : JavaRandom) (p : Pos) :
    Dust.targetStrength env (l.shiftR dt dc g) p = Dust.targetStrength env l p := by
  unfold Dust.targetStrength Dust.blockSignal
  rw [bestNeighborSignalAt_shiftR (sigOK_muted henv) hl,
    dust_incomingWireSignal_congr (Level.blockAt_shiftR l dt dc g)
      (Level.supportAttrs_shiftR l dt dc g)]

/-! ### The reactions -/

theorem dust_updatePowerStrength_inv (p : Pos) [At K none p] (s : Blocks.RedstoneWire) :
    InvM K m dt dc T (Dust.updatePowerStrength p s) := by
  unfold Dust.updatePowerStrength
  refine InvM.read_bind fun env henv => InvM.get_bind' fun l g hl =>
    ⟨by rw [dust_targetStrength_shiftR henv.sigOK hl], ?_⟩
  inv [getBlock_inv _, setBlock_inv p (allowed_wire _) _ _, updateNeighborsAt_inv _ _]

theorem dust_checkCornerChangeAt_inv (p : Pos) : InvM K m dt dc T (Dust.checkCornerChangeAt p) := by
  unfold Dust.checkCornerChangeAt
  inv [getBlock_inv _, updateNeighborsAt_inv _ _]

attribute [local irreducible] Dust.updatePowerStrength Dust.checkCornerChangeAt

theorem dust_updateNeighborsOfNeighboringWires_inv (p : Pos) :
    InvM K m dt dc T (Dust.updateNeighborsOfNeighboringWires p) := by
  unfold Dust.updateNeighborsOfNeighboringWires
  inv [isRedstoneConductorAt_inv _, dust_checkCornerChangeAt_inv _]

attribute [local irreducible] Dust.updateNeighborsOfNeighboringWires

theorem dust_onPlace_inv (s : Blocks.RedstoneWire) (p : Pos) [At K none p] (old : Block) :
    InvM K m dt dc T (Dust.onPlace s p old) := by
  unfold Dust.onPlace
  inv [dust_updatePowerStrength_inv p s, updateNeighborsAt_inv _ _,
    dust_updateNeighborsOfNeighboringWires_inv p]

theorem dust_affectNeighborsAfterRemoval_inv (s : Blocks.RedstoneWire) (p : Pos) [At K none p]
    (movedByPiston : Bool) :
    InvM K m dt dc T (Dust.affectNeighborsAfterRemoval s p movedByPiston) := by
  unfold Dust.affectNeighborsAfterRemoval
  inv [dust_updatePowerStrength_inv p s, updateNeighborsAt_inv _ _,
    dust_updateNeighborsOfNeighboringWires_inv p]

theorem dust_neighborChanged_inv (s : Blocks.RedstoneWire) (p : Pos) [At K none p] :
    InvM K m dt dc T (Dust.neighborChanged s p) := by
  unfold Dust.neighborChanged
  refine InvM.get_bind' fun l g hl =>
    ⟨by simp only [Dust.canSurvive, Dust.canSurviveOn, Level.supportAttrs_shiftR_apply,
      Level.blockAt_shiftR_apply] <;> rfl, ?_⟩
  inv [dust_updatePowerStrength_inv p s, dropResources_inv (allowed_wire s) _ _,
    removeBlock_inv p _]

theorem dust_updateIndirectNeighbourShapes_inv (s : Blocks.RedstoneWire) (p : Pos)
    (flags limit : ℕ) :
    InvM K m dt dc T (Dust.updateIndirectNeighbourShapes s p flags limit) := by
  unfold Dust.updateIndirectNeighbourShapes
  refine InvM.forM fun d _ => InvM.bind (getBlock_inv _) fun b _ =>
    InvM.ite (fun _ => ?_) fun _ => InvM.pure trivial
  refine InvM.bind (Q := T) (InvM.forIn (Q := T) trivial fun q _ r _ => ?_) fun _ _ =>
    InvM.pure trivial
  refine InvM.bind (getBlock_inv _) fun b' _ => ?_
  inv [getBlock_inv _, neighborShapeChanged_good _ _ _ (Is.good' (by assumption)) _ _]

theorem dust_updateShape_inv (s : Blocks.RedstoneWire) (p : Pos) (d : Direction)
    (neighbor : Block) :
    InvM K m dt dc (fun b => allowed K b = true)
      (get >>= fun l : Level => (pure (Dust.updateShape s l p d neighbor) : M Block)) :=
  InvM.get_bind' fun l g _ =>
    ⟨by rw [dust_updateShape_congr (Level.blockAt_shiftR l dt dc g)
        (Level.supportAttrs_shiftR l dt dc g)],
      InvM.pure (allowed_dust_updateShape s l p d neighbor)⟩

theorem dust_updatesOnShapeChange_inv (p : Pos) (old new : Blocks.RedstoneWire) :
    InvM K m dt dc T (Dust.updatesOnShapeChange p old new) := by
  unfold Dust.updatesOnShapeChange
  inv [isRedstoneConductorAt_inv _, updateNeighborsAtExceptFromFacing_inv _ _ _]

theorem dust_useWithoutItem_inv (s : Blocks.RedstoneWire) (p : Pos) [At K none p] :
    InvM K m dt dc T (Dust.useWithoutItem s p) := by
  unfold Dust.useWithoutItem
  dsimp only
  simp only [Strict.wire_eq]
  refine InvM.ite (fun _ => InvM.get_bind' fun l g hl =>
    ⟨by rw [dust_connectionState_congr (Level.blockAt_shiftR l dt dc g)
        (Level.supportAttrs_shiftR l dt dc g)], ?_⟩)
    fun _ => InvM.pure trivial
  inv [setBlock_inv p (allowed_wire _) _ _, dust_updatesOnShapeChange_inv p _ _]

theorem behOK_dust (s : Blocks.RedstoneWire) :
    BehOK K m dt dc (Dust.behaviour (.redstoneWire s)) :=
  { behOK_inert (allowed_wire s) with
    signal := fun l g p d => dust_signal_congr (Level.blockAt_shiftR l dt dc g)
      (Level.supportAttrs_shiftR l dt dc g) s p d
    directSignal := fun l g p d => dust_signal_congr (Level.blockAt_shiftR l dt dc g)
      (Level.supportAttrs_shiftR l dt dc g) s p d
    neighborChanged := fun p _ _ _ => dust_neighborChanged_inv s p
    onPlace := fun p old _ _ => dust_onPlace_inv s p old
    affectNeighborsAfterRemoval := fun p mv _ => dust_affectNeighborsAfterRemoval_inv s p mv
    updateShape := fun p d _ neighbor _ _ => dust_updateShape_inv s p d neighbor
    updateIndirectNeighbourShapes := fun p f n _ => dust_updateIndirectNeighbourShapes_inv s p f n
    useWithoutItem := fun p _ _ => dust_useWithoutItem_inv s p }

end ShiftInvariant

end Redstone
