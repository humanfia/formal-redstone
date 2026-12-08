import RedstoneProps.ShiftInvariance.Basic

/-!
# The time shift: pistons

The reactions of the piston base, the piston head and the moving block (`Component.Piston`,
with the structure resolver of `Mechanics.PistonMotion`) commute with the time shift.

Nothing in them reads a clock. Two things set them apart from the other components:

* **Each stroke draws a random number**, for the pitch of the piston's sound
  (`Component.Piston.nextFloat`), and drops it. So the level's random number generator moves
  with every stroke, but nothing a piston does depends on it: the lemmas hold in both modes of
  `formal/RedstoneProps/RedstoneProps/ShiftInvariance/Basic.lean`, exactly and up to the generator.
* **A moving block is a block entity that is ticked**, and it holds the block it moves
  (`BlockEntities.Piston.movedState`). The class of levels asks that block to be allowed
  (`beOK`), and the lemmas carry that fact to where the block is put down.

The structure resolver reads only the blocks of the level (`resolve_congr`).

Not covered: a piston that moves an entity. A calm level has none, and the branch that would
move them (`Entity.PistonPush.moveEntities`) is never entered.
-/

namespace Redstone

namespace ShiftInvariant

open Level Component

shift_invariant_opaque

variable {K : Kinds} {m : Bool} {dt dc : ℕ}

/-! ### The structure resolver reads only the blocks -/

section Resolve

open PistonMotion

variable {l l' : Level} (h : l'.blockAt = l.blockAt) (pp : Pos) (pd : Direction)

include h

theorem addBranchingBlocks_congr :
    (⟨l', pp, pd⟩ : ResolverCtx).addBranchingBlocks =
      (⟨l, pp, pd⟩ : ResolverCtx).addBranchingBlocks := by
  funext line fromPos
  unfold ResolverCtx.addBranchingBlocks
  dsimp only
  rw [h]

theorem countBehind_congr :
    (⟨l', pp, pd⟩ : ResolverCtx).countBehind = (⟨l, pp, pd⟩ : ResolverCtx).countBehind := by
  funext start pushed fuel
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext nextState blockCount
    rw [ResolverCtx.countBehind, ResolverCtx.countBehind]
    dsimp only
    rw [h, ih]

theorem branchUpTo_congr :
    (⟨l', pp, pd⟩ : ResolverCtx).branchUpTo = (⟨l, pp, pd⟩ : ResolverCtx).branchUpTo := by
  funext line last fuel
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext j
    rw [ResolverCtx.branchUpTo, ResolverCtx.branchUpTo]
    dsimp only
    rw [h, ih, addBranchingBlocks_congr h]

theorem walkForward_congr :
    (⟨l', pp, pd⟩ : ResolverCtx).walkForward = (⟨l, pp, pd⟩ : ResolverCtx).walkForward := by
  funext line start fuel
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext blocksAdded i
    rw [ResolverCtx.walkForward, ResolverCtx.walkForward]
    dsimp only
    rw [h, ih, branchUpTo_congr h]

theorem addBlockLine_congr (fuel : ℕ) :
    (⟨l', pp, pd⟩ : ResolverCtx).addBlockLine fuel =
      (⟨l, pp, pd⟩ : ResolverCtx).addBlockLine fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext start direction
    rw [ResolverCtx.addBlockLine, ResolverCtx.addBlockLine]
    dsimp only
    rw [h, ih, walkForward_congr h, countBehind_congr h]

theorem resolveBranches_congr (fuel : ℕ) :
    (⟨l', pp, pd⟩ : ResolverCtx).resolveBranches fuel =
      (⟨l, pp, pd⟩ : ResolverCtx).resolveBranches fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext i
    rw [ResolverCtx.resolveBranches, ResolverCtx.resolveBranches]
    dsimp only
    rw [h, ih, addBranchingBlocks_congr h, addBlockLine_congr h]

omit pp pd in
/-- **The structure resolver reads only the blocks of the level.** -/
theorem resolve_congr (p : Pos) (direction : Direction) (extending : Bool) :
    PistonMotion.resolve l' p direction extending =
      PistonMotion.resolve l p direction extending := by
  unfold PistonMotion.resolve
  dsimp only
  rw [h, addBlockLine_congr h, resolveBranches_congr h]

end Resolve

/-! ### Allowed blocks among the blocks a piston handles -/

/-- The kinds have pistons, and therefore no container: the hypothesis of every lemma of this
file from here on. -/
abbrev Pistons (K : Kinds) : Prop := Fact (K.pistons = true)

variable [hP : Pistons K]

/-- With pistons, no position holds a container. -/
instance At.pistons (q : Pos) : At K none q := At.of_pistons hP.out q

theorem allowed_pistonBase (id : Blocks.PistonBase.Id) (s : Blocks.PistonBase) :
    allowed K (.pistonBase id s) = true := hP.out

theorem allowed_pistonHead (s : Blocks.PistonHead) : allowed K (.pistonHead s) = true := hP.out

theorem allowed_moving (s : Blocks.MovingPiston) : allowed K (.movingPiston s) = true := hP.out

theorem allowed_of_mem_zip {ps : List Pos} {bs : List Block} {p : Pos} {b : Block}
    (hz : (p, b) ∈ ps.zip bs) (h : AllOK K bs) : allowed K b = true :=
  h b (List.of_mem_zip hz).2

theorem allowed_of_mem_zip_reverse {ps : List Pos} {bs : List Block} {p : Pos} {b : Block}
    (hz : (p, b) ∈ (ps.zip bs).reverse) (h : AllOK K bs) : allowed K b = true :=
  allowed_of_mem_zip (List.mem_reverse.1 hz) h

theorem allowed_of_mem_filterMap_find {qs ps : List Pos} {bs : List Block} {p : Pos} {b : Block}
    (hz : (p, b) ∈ qs.filterMap fun pos => (ps.zip bs).find? (·.1 == pos)) (h : AllOK K bs) :
    allowed K b = true := by
  obtain ⟨q, -, hq⟩ := List.mem_filterMap.1 hz
  exact allowed_of_mem_zip (List.mem_of_find?_eq_some hq) h

/-- The moving block entity that was read, if there was one, moves an allowed block. -/
@[reducible] def OptPistonOK (K : Kinds) (o : Option BlockEntities.Piston) : Prop :=
  ∀ d, o = some d → allowed K d.movedState = true

theorem OptPistonOK.get {d : BlockEntities.Piston} (h : OptPistonOK K (some d)) :
    allowed K d.movedState = true := h d rfl

/-- Proves that a block a piston handles is allowed: by hypothesis, because it is one of the
blocks the piston found allowed, because a moving block entity holds it, or by computation. -/
macro "ok" : tactic => `(tactic| first
  | assumption
  | exact allowed_of_mem_zip (by assumption) (by assumption)
  | exact allowed_of_mem_zip_reverse (by assumption) (by assumption)
  | exact allowed_of_mem_filterMap_find (by assumption) (by assumption)
  | exact OptPistonOK.get (by assumption)
  | exact allowed_moving _
  | exact allowed_pistonBase _ _
  | exact allowed_pistonHead _
  | with_unfolding_all rfl)

/-! ### The reactions -/

/-- With pistons every block of the level is an allowed one. -/
theorem getBlock_allowed (p : Pos) :
    InvM K m dt dc (fun b => allowed K b = true) (getBlock p) :=
  InvM.mono (fun _ h => h.allowed) (getBlock_inv p)

theorem piston_resolve_inv (p : Pos) (direction : Direction) (extending : Bool) :
    InvM K m dt dc T (Piston.resolve p direction extending) := by
  unfold Piston.resolve
  refine InvM.get_bind' fun l g hl =>
    ⟨by rw [resolve_congr (Level.blockAt_shiftR l dt dc g)], ?_⟩
  inv [setOverflow_inv]

theorem movingBlockEntity_inv (p : Pos) :
    InvM K m dt dc (OptPistonOK K) (Piston.movingBlockEntity? p) := by
  unfold Piston.movingBlockEntity?
  refine InvM.bind (getBlockEntity_inv p) fun o ho => ?_
  split
  · exact InvM.pure fun d' hd' => by cases hd'; exact ho
  · exact InvM.pure fun _ hd' => nomatch hd'

theorem piston_setBlockEntity_inv (p : Pos) {be : BlockEntities.Piston}
    (hbe : allowed K be.movedState = true) : InvM K m dt dc T (Piston.setBlockEntity p be) := by
  have hset := setBlockEntity_inv (K := K) (m := m) (dt := dt) (dc := dc) p (be := .piston be) hbe
  unfold Piston.setBlockEntity
  inv [getBlock_inv _, hset, addBlockEntityTicker_inv p]

theorem updateFromNeighbourShapes_inv {state : Block} (hs : allowed K state = true) (p : Pos) :
    InvM K m dt dc (fun b => allowed K b = true) (Piston.updateFromNeighbourShapes state p) := by
  unfold Piston.updateFromNeighbourShapes
  refine InvM.foldlM hs fun d _ s hs' => ?_
  refine InvM.bind (behaviour_inv hs') fun B hB => InvM.bind (getBlock_inv _) fun nb hnb => ?_
  exact InvM.mono (fun _ h => h.allowed) (lift_updateShape hB hnb.good' inferInstance)

theorem nextFloat_inv : InvM K m dt dc T Piston.nextFloat :=
  InvM.modify_random fun r => r.nextFloat24.2

attribute [local irreducible] Piston.resolve Piston.movingBlockEntity? Piston.setBlockEntity
  Piston.updateFromNeighbourShapes Piston.nextFloat

theorem finalTick_inv (p : Pos) {d : BlockEntities.Piston} (hd : allowed K d.movedState = true) :
    InvM K m dt dc T (Piston.finalTick p d) := by
  unfold Piston.finalTick
  refine InvM.ite (fun _ => ?_) fun _ => InvM.pure trivial
  refine InvM.bind (Q := T) (removeBlockEntity_inv p) fun _ _ =>
    InvM.bind (getBlock_inv p) fun b _ => InvM.ite (fun _ => ?_) fun _ => InvM.pure trivial
  dsimp only
  refine InvM.ite (fun _ => InvM.bind (Q := fun b => allowed K b = true) (InvM.pure rfl) ?_)
    fun _ => InvM.bind (updateFromNeighbourShapes_inv hd p) ?_
  all_goals
    intro newState hnew
    inv [setBlock_inv p hnew _ _, neighborChanged_inv _ _]

theorem piston_tick_inv (p : Pos) : InvM K m dt dc T (Piston.tick p) := by
  unfold Piston.tick
  dsimp only
  refine InvM.bind (movingBlockEntity_inv p) fun o ho => ?_
  split
  · rename_i d
    have hd : allowed K d.movedState = true := ho.get
    refine InvM.ite (fun _ => ?_) fun _ => ?_
    · refine InvM.bind (Q := T) (removeBlockEntity_inv p) fun _ _ =>
        InvM.bind (getBlock_inv p) fun b _ => InvM.ite (fun _ => ?_) fun _ => InvM.pure trivial
      refine InvM.bind (updateFromNeighbourShapes_inv hd p) fun newState hnew => ?_
      have hclear : allowed K newState.clearWaterlogged = true := by
        rw [clearWaterlogged_of_allowed hnew]
        exact hnew
      inv [setBlock_inv p hd _ _, updateOrDestroy_inv _ hnew _ _ _, setBlock_inv p hclear _ _,
        neighborChanged_inv _ _]
    · refine InvM.get_bind' fun l g hl => ⟨rfl, ?_⟩
      rw [hl.noEntities]
      dsimp only
      have hset := setBlockEntity_inv (K := K) (m := m) (dt := dt) (dc := dc) p
        (be := .piston { d with
          progressO := d.progress, progress := min (d.progress + 1 / 2) 1 }) hd
      inv [hset]
  · exact InvM.pure trivial

theorem getNeighborSignal_inv (p : Pos) (pushDirection : Direction) :
    InvM K m dt dc T (Piston.getNeighborSignal p pushDirection) := by
  unfold Piston.getNeighborSignal
  inv [hasSignal_inv _ _]

attribute [local irreducible] Piston.finalTick Piston.tick Piston.getNeighborSignal

theorem moveBlocks_inv (id : Blocks.PistonBase.Id) (pistonPos : Pos) (direction : Direction)
    (extending : Bool) : InvM K m dt dc T (Piston.moveBlocks id pistonPos direction extending) := by
  unfold Piston.moveBlocks
  dsimp only
  inv [getBlock_allowed _, setBlock_inv _ allowed_air _ _, piston_resolve_inv _ _ _,
    InvM.mapM (fun _ _ => getBlock_allowed _), peekBlockEntity_inv _,
    dropResources_inv (by assumption) _ _, gameEvent_inv _ _ _,
    setBlock_inv _ (allowed_moving _) _ _, piston_setBlockEntity_inv _ (by ok),
    setOverflow_inv, behaviour_inv allowed_air, behaviour_inv (by ok),
    updateNeighbourShapes_inv allowed_air _ _ _, updateNeighborsAt_inv _ _]

theorem checkIfExtend_inv (id : Blocks.PistonBase.Id) (s : Blocks.PistonBase) (p : Pos) :
    InvM K m dt dc T (Piston.checkIfExtend id s p) := by
  unfold Piston.checkIfExtend
  dsimp only
  inv [getNeighborSignal_inv _ _, piston_resolve_inv _ _ _, blockEvent_inv _ _ _ _,
    getBlock_inv _, movingBlockEntity_inv _]

attribute [local irreducible] Piston.moveBlocks Piston.checkIfExtend

theorem piston_triggerEvent_inv (id : Blocks.PistonBase.Id) (s : Blocks.PistonBase) (p : Pos)
    (b0 b1 : ℤ) : InvM K m dt dc T (Piston.triggerEvent id s p b0 b1) := by
  unfold Piston.triggerEvent
  dsimp only
  inv [getNeighborSignal_inv _ _, setBlock_inv _ (allowed_pistonBase _ _) _ _,
    setBlock_inv _ (allowed_moving _) _ _, moveBlocks_inv _ _ _ _, nextFloat_inv,
    gameEvent_inv _ _ _, movingBlockEntity_inv _, finalTick_inv _ (by ok),
    piston_setBlockEntity_inv _ (by ok), updateNeighborsAt_inv _ _,
    updateNeighbourShapes_inv (allowed_moving _) _ _ _, getBlock_inv _, removeBlock_inv _ _]

theorem behOK_pistonBase (id : Blocks.PistonBase.Id) (s : Blocks.PistonBase) :
    BehOK K m dt dc (Piston.base id s) :=
  { behOK_inert (allowed_pistonBase id s) with
    neighborChanged := fun p _ _ _ => checkIfExtend_inv id s p
    onPlace := fun p oldState _ _ => by
      change InvM K m dt dc T (do
        if !oldState.is (Block.pistonBase id s).id then
          if (← Level.getBlockEntity p).isNone then Piston.checkIfExtend id s p)
      inv [getBlockEntity_inv _, checkIfExtend_inv id s p]
    triggerEvent := fun p b0 b1 _ => piston_triggerEvent_inv id s p b0 b1 }

theorem behOK_pistonHead (s : Blocks.PistonHead) : BehOK K m dt dc (Piston.head s) :=
  { behOK_inert (allowed_pistonHead s) with
    affectNeighborsAfterRemoval := fun p _ _ => by
      change InvM K m dt dc T (do
        let basePos := p.step s.facing.opposite
        if Piston.isFittingBase s (← Level.getBlock basePos) then
          discard <| Level.destroyBlock basePos true)
      dsimp only
      inv [getBlock_inv _, destroyBlock_inv _ _ _]
    updateShape := fun p directionToNeighbour _ _ _ _ => by
      change InvM K m dt dc (fun b => allowed K b = true) (do
        if directionToNeighbour.opposite = s.facing && !Piston.headCanSurvive s (← get) p then
          return .AIR
        else return Block.pistonHead s)
      inv [InvM.pure (allowed_pistonHead s)]
    neighborChanged := fun p block _ _ => by
      change InvM K m dt dc T (do
        if Piston.headCanSurvive s (← get) p then
          Level.neighborChanged (p.step s.facing.opposite) block)
      inv [neighborChanged_inv _ _] }

theorem behOK_movingPiston (s : Blocks.MovingPiston) : BehOK K m dt dc (Piston.moving s) :=
  { behOK_inert (allowed_moving s) with
    newBlockEntity := rfl
    blockEntityTick := fun p => fun _ => piston_tick_inv p
    preRemoveSideEffects := fun p => by
      intro _
      change InvM K m dt dc T (do
        if let some d ← Piston.movingBlockEntity? p then Piston.finalTick p d)
      inv [movingBlockEntity_inv _, finalTick_inv _ (by ok)]
    useWithoutItem := fun p _ _ => by
      change InvM K m dt dc T (do
        if (← Level.getBlockEntity p).isNone then
          discard <| Level.removeBlock p false
          return true
        else return false)
      inv [getBlockEntity_inv _, removeBlock_inv _ _] }

end ShiftInvariant

end Redstone
