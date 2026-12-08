import Redstone.Props.Lemmas.ShiftInvariant.Basic

/-!
# The time shift: the repeater and the comparator

The reactions of `DiodeBlock`, of the repeater (`Component.Repeater`) and of the comparator
(`Component.Comparator`) commute with the time shift. None of them reads a clock. The
comparator keeps its output in a block entity, which the shift leaves alone; what it measures
behind it is asked of the behaviour of the block there (`BehaviourOf.analogSignal`), and is
therefore covered for the allowed blocks that have a measure (the copper bulbs), not for
containers, which are not allowed.
-/

namespace Redstone

namespace ShiftInvariant

open Level Component

shift_invariant_opaque

variable {K : Kinds} {m : Bool} {dt dc : ℕ}

/-! ### Diodes and the repeater -/

section Diode

/-! ### What the diodes read off the level besides blocks and signals

Whether the block below carries a diode is read off the block, and for a shulker box or a
moving block off its block entity; the output of a comparator is stored in its block entity.
None of this is the time stamp of a hopper, so the shift leaves it alone. -/

theorem diode_canSurviveOn_shiftR (l : Level) (g : JavaRandom) (q : Pos) (below : Block) :
    Diode.canSurviveOn (l.shiftR dt dc g) q below = Diode.canSurviveOn l q below := by
  unfold Diode.canSurviveOn
  rw [Level.supportAttrs_shiftR_apply]

theorem diode_canSurvive_shiftR (l : Level) (g : JavaRandom) (p : Pos) :
    Diode.canSurvive (l.shiftR dt dc g) p = Diode.canSurvive l p := by
  unfold Diode.canSurvive
  rw [diode_canSurviveOn_shiftR, Level.blockAt_shiftR_apply]

theorem comparator_canSurviveOn_shiftR (l : Level) (g : JavaRandom) (q : Pos) (below : Block) :
    Comparator.canSurviveOn (l.shiftR dt dc g) q below = Comparator.canSurviveOn l q below := by
  unfold Comparator.canSurviveOn
  rw [Level.supportAttrs_shiftR_apply]

theorem comparator_canSurvive_shiftR (l : Level) (g : JavaRandom) (p : Pos) :
    Comparator.canSurvive (l.shiftR dt dc g) p = Comparator.canSurvive l p := by
  unfold Comparator.canSurvive
  rw [comparator_canSurviveOn_shiftR, Level.blockAt_shiftR_apply]

theorem outputSignal_shiftR (l : Level) (g : JavaRandom) (p : Pos) :
    Comparator.outputSignal (l.shiftR dt dc g) p = Comparator.outputSignal l p := by
  unfold Comparator.outputSignal
  rw [Level.blockEntities_shiftR_apply]
  cases l.blockEntities p with
  | none => rfl
  | some be => cases be <;> rfl

theorem outputBelow_shiftR (l : Level) (g : JavaRandom) (p : Pos) :
    Comparator.outputBelow (l.shiftR dt dc g) p = Comparator.outputBelow l p := by
  unfold Comparator.outputBelow
  rw [Level.blockEntities_shiftR_apply]
  cases l.blockEntities p with
  | none => rfl
  | some be => cases be <;> rfl

/-- What follows a read of the level is the same for the level and for the shifted level: by
computation, or because it only asks for what the lemmas above are about. -/
macro "be_eq" : tactic => `(tactic| first
  | rfl
  | (simp only [diode_canSurviveOn_shiftR, diode_canSurvive_shiftR,
      comparator_canSurviveOn_shiftR, comparator_canSurvive_shiftR, outputSignal_shiftR,
      outputBelow_shiftR, Comparator.ownSignal] <;> rfl))

theorem getInputSignal_inv (facing : Direction) (p : Pos) :
    InvM K m dt dc T (Diode.getInputSignal facing p) := by
  unfold Diode.getInputSignal
  inv [getSignal_inv _ _, getBlock_inv _]

theorem getControlInputSignal_inv (p : Pos) (direction : Direction) (onlyDiodes : Bool) :
    InvM K m dt dc T (Diode.getControlInputSignal p direction onlyDiodes) := by
  unfold Diode.getControlInputSignal
  inv [getBlock_inv _, getDirectSignal_inv _ _]

attribute [local irreducible] Diode.getInputSignal Diode.getControlInputSignal

theorem getAlternateSignal_inv (facing : Direction) (p : Pos) (sideInputDiodesOnly : Bool) :
    InvM K m dt dc T (Diode.getAlternateSignal facing p sideInputDiodesOnly) := by
  unfold Diode.getAlternateSignal
  inv [getControlInputSignal_inv _ _ _]

attribute [local irreducible] Diode.getAlternateSignal

/-- What the lemmas about `DiodeBlock` need to know about a diode: its two questions commute
with the shift, and it only ever is or becomes an allowed block. -/
structure DiodeOK (K : Kinds) (m : Bool) (dt dc : ℕ) (d : Diode) : Prop where
  isLocked : ∀ p, InvM K m dt dc T (d.isLocked p)
  shouldTurnOn : ∀ p, InvM K m dt dc T (d.shouldTurnOn p)
  setPowered : ∀ v, allowed K (d.setPowered v) = true
  self : allowed K d.self = true

theorem diode_updateNeighborsInFront_inv (d : Diode) (p : Pos) :
    InvM K m dt dc T (d.updateNeighborsInFront p) := by
  unfold Diode.updateNeighborsInFront
  inv [neighborChanged_inv _ _, updateNeighborsAtExceptFromFacing_inv _ _ _]

variable {d : Diode} (hd : DiodeOK K m dt dc d)

include hd

theorem diode_tick_inv (p : Pos) [At K none p] : InvM K m dt dc T (d.tick p) := by
  unfold Diode.tick
  inv [hd.isLocked p, hd.shouldTurnOn p, setBlock_inv p (hd.setPowered _) _ _,
    scheduleTick_inv _ _ _ _]

theorem diode_checkTickOnNeighbor_inv (p : Pos) : InvM K m dt dc T (d.checkTickOnNeighbor p) := by
  unfold Diode.checkTickOnNeighbor
  refine InvM.bind (hd.isLocked p) fun locked _ => InvM.ite (fun _ => ?_) fun _ =>
    InvM.pure trivial
  refine InvM.bind (hd.shouldTurnOn p) fun on _ => InvM.get_bind' fun l g hl =>
    ⟨by simp only [Level.willTickThisTick_shiftR]; rfl, ?_⟩
  inv [scheduleTick_inv _ _ _ _]

attribute [local irreducible] Diode.updateNeighborsInFront Diode.tick Diode.checkTickOnNeighbor

theorem diode_neighborChanged_inv (p : Pos) [At K none p] : InvM K m dt dc T (d.neighborChanged p) := by
  unfold Diode.neighborChanged
  refine InvM.bind (getBlock_inv p) fun b _ => InvM.ite (fun _ => ?_) fun _ => InvM.pure trivial
  refine InvM.get_bind' fun l g hl => ⟨by be_eq, ?_⟩
  inv [diode_checkTickOnNeighbor_inv hd p, dropResources_inv hd.self _ _, removeBlock_inv p _,
    updateNeighborsAt_inv _ _]

end Diode

section Repeater

theorem repeater_isLocked_inv (s : Blocks.Repeater) (p : Pos) :
    InvM K m dt dc T (Repeater.isLocked s p) := by
  unfold Repeater.isLocked
  inv [getAlternateSignal_inv _ _ _]

attribute [local irreducible] Component.Repeater.isLocked

theorem repeater_diodeOK (s : Blocks.Repeater) : DiodeOK K m dt dc (Repeater.diode s) where
  isLocked := repeater_isLocked_inv s
  shouldTurnOn p := by
    change InvM K m dt dc T (do
      let x ← Diode.getInputSignal s.facing.toDirection p
      pure (decide (x > 0)) : M Bool)
    inv [getInputSignal_inv _ _]
  setPowered _ := rfl
  self := rfl

theorem repeater_updateShape_inv (s : Blocks.Repeater) (p : Pos) (d : Direction)
    (neighbourState : Block) :
    InvM K m dt dc (fun b => allowed K b = true) (Repeater.updateShape s p d neighbourState) := by
  unfold Repeater.updateShape
  split
  · -- from below: whether the block there still carries the repeater is read off the blocks and
    -- the block entities, which the shift leaves alone
    refine InvM.get_bind' fun l g hl => ⟨by be_eq, ?_⟩
    inv [repeater_isLocked_inv s p]
  · inv [repeater_isLocked_inv s p]

theorem allowed_repeater (s : Blocks.Repeater) : allowed K (.repeater s) = true := rfl

theorem behOK_repeater (s : Blocks.Repeater) : BehOK K m dt dc (Repeater.repeater s) :=
  { behOK_inert (self := .repeater s) rfl with
    signal := fun _ _ _ _ => rfl
    directSignal := fun _ _ _ _ => rfl
    neighborChanged := fun p _ _ _ => diode_neighborChanged_inv (repeater_diodeOK s) p
    onPlace := fun p _ _ _ => diode_updateNeighborsInFront_inv _ p
    affectNeighborsAfterRemoval := fun p _ _ =>
      InvM.ite (fun _ => diode_updateNeighborsInFront_inv _ p) fun _ => InvM.pure trivial
    updateShape := fun p d _ ns _ _ => repeater_updateShape_inv s p d ns
    tick := fun p => fun _ => diode_tick_inv (repeater_diodeOK s) p
    useWithoutItem := fun p _ _ => by
      change InvM K m dt dc T (do
        discard <| Level.setBlock p (.repeater (Repeater.cycleDelay s))
        return true)
      inv [setBlock_inv p (allowed_repeater _) _ _] }

end Repeater

/-! ### The comparator -/

section Comparator

theorem allowed_comparator (s : Blocks.Comparator) : allowed K (.comparator s) = true := rfl

theorem beOK_comparator (d : BlockEntities.Comparator) : beOK K (.comparator d) = true := rfl

theorem hasUnreadItemFrame_of_calm {l : Level} (hl : Joint K l) :
    Comparator.hasUnreadItemFrame l = false := by
  unfold Comparator.hasUnreadItemFrame
  rw [hl.noEntities]

theorem getItemFrame_of_calm {l : Level} (hl : Joint K l) (d : Direction) (q : Pos) :
    Comparator.getItemFrame l d q = none := by
  unfold Comparator.getItemFrame
  rw [hl.noEntities]

/-- Reading the measure of a block (`getAnalogOutputSignal`) from its closed behaviour. -/
theorem analogRead_inv {k : Option BlockId} {B : BehaviourOf (StateM Level)}
    (hB : HooksOK K m dt dc k B) (q : Pos)
    (d : Direction) (hq : At K k q) :
    InvM K m dt dc T (get >>= fun l : Level => (pure (B.analogSignal l q d) : M ℕ)) :=
  InvM.get_bind' (R := T) fun l g _ => ⟨by rw [hB.analogSignal _ _ _ _ hq], InvM.pure trivial⟩

theorem comparator_diodeInputSignal_inv (s : Blocks.Comparator) (p : Pos) :
    InvM K m dt dc T (Comparator.diodeInputSignal s p) := by
  unfold Comparator.diodeInputSignal
  inv [getSignal_inv _ _, getBlock_inv _]

attribute [local irreducible] Comparator.diodeInputSignal

theorem comparator_inputSignal_inv (s : Blocks.Comparator) (p : Pos) :
    InvM K m dt dc T (Comparator.inputSignal s p) := by
  unfold Comparator.inputSignal
  dsimp only
  refine InvM.bind (Q := T) (comparator_diodeInputSignal_inv s p) fun result _ => ?_
  refine InvM.bind (getBlock_inv _) fun target htarget => ?_
  refine InvM.ite (fun _ => ?_) fun _ => InvM.ite (fun _ => ?_) fun _ => InvM.pure trivial
  · exact InvM.bind (behaviour_is htarget) fun B hB => analogRead_inv hB _ _ (by at_tac)
  · refine InvM.bind (getBlock_inv _) fun target' htarget' => ?_
    refine InvM.get_bind' fun l g hl => ⟨by be_eq, ?_⟩
    refine InvM.ite (fun _ => InvM.bind (Q := T) setOverflow_inv fun _ _ => ?_) fun _ => ?_
    all_goals
      refine InvM.get_bind' fun l g hl => ⟨by be_eq, ?_⟩
      split
      · exact InvM.ite
          (fun _ => InvM.bind (behaviour_is htarget') fun B hB => analogRead_inv hB _ _ (by at_tac))
          fun _ => InvM.pure trivial
      · rename_i frame heq
        rw [getItemFrame_of_calm hl] at heq
        cases heq

theorem comparator_controlInputSignal_inv (p : Pos) (d : Direction) :
    InvM K m dt dc T (Comparator.controlInputSignal p d) := by
  unfold Comparator.controlInputSignal
  inv [getBlock_inv _, getDirectSignal_inv _ _]

theorem comparator_controlInputBelow_inv (p : Pos) (d : Direction) :
    InvM K m dt dc T (Comparator.controlInputBelow p d) := by
  unfold Comparator.controlInputBelow
  refine InvM.bind (getBlock_inv p) fun block _ => InvM.get_bind' fun l g hl => ⟨by be_eq, ?_⟩
  exact InvM.pure trivial

attribute [local irreducible] Comparator.inputSignal Comparator.controlInputSignal
  Comparator.controlInputBelow

theorem comparator_alternateSignal_inv (s : Blocks.Comparator) (p : Pos) :
    InvM K m dt dc T (Comparator.alternateSignal s p) := by
  unfold Comparator.alternateSignal
  inv [comparator_controlInputSignal_inv _ _]

theorem comparator_alternateBelow_inv (s : Blocks.Comparator) (p : Pos) :
    InvM K m dt dc T (Comparator.alternateBelow s p) := by
  unfold Comparator.alternateBelow
  inv [comparator_controlInputBelow_inv _ _]

attribute [local irreducible] Comparator.alternateSignal Comparator.alternateBelow

theorem comparator_calculateOutputSignal_inv (s : Blocks.Comparator) (p : Pos) :
    InvM K m dt dc T (Comparator.calculateOutputSignal s p) := by
  unfold Comparator.calculateOutputSignal
  inv [comparator_inputSignal_inv s p, comparator_alternateSignal_inv s p,
    comparator_alternateBelow_inv s p]

theorem comparator_shouldTurnOn_inv (s : Blocks.Comparator) (p : Pos) :
    InvM K m dt dc T (Comparator.shouldTurnOn s p) := by
  unfold Comparator.shouldTurnOn
  inv [comparator_inputSignal_inv s p, comparator_alternateSignal_inv s p]

theorem comparator_shouldPrioritize_inv (s : Blocks.Comparator) (p : Pos) :
    InvM K m dt dc T (Comparator.shouldPrioritize s p) := by
  unfold Comparator.shouldPrioritize
  inv [getBlock_inv _]

theorem comparator_updateNeighborsInFront_inv (s : Blocks.Comparator) (p : Pos) :
    InvM K m dt dc T (Comparator.updateNeighborsInFront s p) := by
  unfold Comparator.updateNeighborsInFront
  inv [neighborChanged_inv _ _, updateNeighborsAtExceptFromFacing_inv _ _ _]

attribute [local irreducible] Comparator.calculateOutputSignal Comparator.shouldTurnOn
  Comparator.shouldPrioritize Comparator.updateNeighborsInFront

theorem comparator_checkTickOnNeighbor_inv (s : Blocks.Comparator) (p : Pos) :
    InvM K m dt dc T (Comparator.checkTickOnNeighbor s p) := by
  unfold Comparator.checkTickOnNeighbor
  dsimp only
  refine InvM.get_bind' fun l g hl =>
    ⟨by simp only [Level.willTickThisTick_shiftR], ?_⟩
  refine InvM.ite (fun _ => ?_) fun _ => InvM.pure trivial
  refine InvM.bind (Q := T) (comparator_calculateOutputSignal_inv s p) fun out _ => ?_
  refine InvM.get_bind' fun l g hl => ⟨by be_eq, ?_⟩
  refine InvM.get_bind' fun l g hl => ⟨by be_eq, ?_⟩
  inv [comparator_shouldTurnOn_inv s p, comparator_shouldPrioritize_inv s p,
    scheduleTick_inv _ _ _ _]

theorem comparator_refreshOutputState_inv (s : Blocks.Comparator) (p : Pos) [At K none p] :
    InvM K m dt dc T (Comparator.refreshOutputState s p) := by
  unfold Comparator.refreshOutputState
  dsimp only
  refine InvM.bind (Q := T) (comparator_calculateOutputSignal_inv s p) fun out _ => ?_
  refine InvM.bind (getBlockEntity_inv p) fun o _ => ?_
  split
  · inv [setBlockEntity_inv p (beOK_comparator _), comparator_shouldTurnOn_inv s p,
      setBlock_inv p (allowed_comparator _) _ _, comparator_updateNeighborsInFront_inv s p]
  · inv [comparator_shouldTurnOn_inv s p, setBlock_inv p (allowed_comparator _) _ _,
      comparator_updateNeighborsInFront_inv s p]

attribute [local irreducible] Comparator.checkTickOnNeighbor Comparator.refreshOutputState

theorem comparator_neighborChanged_inv (s : Blocks.Comparator) (p : Pos) [At K none p] :
    InvM K m dt dc T (Comparator.neighborChanged s p) := by
  unfold Comparator.neighborChanged
  refine InvM.bind (getBlock_inv p) fun b _ => InvM.ite (fun _ => ?_) fun _ => InvM.pure trivial
  refine InvM.get_bind' fun l g hl => ⟨by be_eq, ?_⟩
  inv [comparator_checkTickOnNeighbor_inv s p, peekBlockEntity_inv _,
    dropResources_inv (allowed_comparator s) _ _, removeBlock_inv p _,
    updateNeighborsAt_inv _ _]

theorem comparator_useWithoutItem_inv (s : Blocks.Comparator) (p : Pos) [At K none p] :
    InvM K m dt dc T (Comparator.useWithoutItem s p) := by
  unfold Comparator.useWithoutItem
  dsimp only
  inv [setBlock_inv p (allowed_comparator _) _ _, getBlock_inv _,
    comparator_refreshOutputState_inv _ p]

theorem comparator_signal_shiftR (s : Blocks.Comparator) (l : Level) (g : JavaRandom)
    (p : Pos) (d : Direction) :
    Comparator.signal s (l.shiftR dt dc g) p d = Comparator.signal s l p d := by
  unfold Comparator.signal Comparator.ownSignal
  rw [outputSignal_shiftR]

theorem behOK_comparator (s : Blocks.Comparator) : BehOK K m dt dc (Comparator.comparator s) :=
  { behOK_inert (allowed_comparator s) with
    signal := fun l g p d => comparator_signal_shiftR s l g p d
    directSignal := fun l g p d => comparator_signal_shiftR s l g p d
    neighborChanged := fun p _ _ _ => comparator_neighborChanged_inv s p
    onPlace := fun p _ _ _ => comparator_updateNeighborsInFront_inv s p
    affectNeighborsAfterRemoval := fun p _ _ =>
      InvM.ite (fun _ => comparator_updateNeighborsInFront_inv s p) fun _ => InvM.pure trivial
    updateShape := fun _ _ _ _ _ _ =>
      InvM.ite
        (fun _ => InvM.get_bind' fun _ _ _ =>
          ⟨by be_eq,
            InvM.ite (fun _ => InvM.pure rfl) fun _ => InvM.pure (allowed_comparator s)⟩)
        fun _ => InvM.pure (allowed_comparator s)
    tick := fun p => fun _ => comparator_refreshOutputState_inv s p
    useWithoutItem := fun p _ _ => comparator_useWithoutItem_inv s p }

end Comparator

end ShiftInvariant

end Redstone
