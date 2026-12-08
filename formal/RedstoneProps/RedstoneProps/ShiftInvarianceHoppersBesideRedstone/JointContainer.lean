import RedstoneProps.ShiftInvarianceWithHoppers.Container
import RedstoneProps.ShiftInvariance.Rules

/-!
# The time shift: hoppers and containers next to redstone that reacts

`formal/RedstoneProps/RedstoneProps/ShiftInvarianceWithHoppers/Container.lean` and `Hopper.lean`
follow the code of the hopper on levels where nothing a hopper does reaches the reaction of another
block (class `Depot`), in an arbitrary environment. Here the same code is followed in the framework
of `formal/RedstoneProps/RedstoneProps/ShiftInvariance/Basic.lean`, on the levels of the class
`Joint K`: the comparators that a hopper tells of every item are there and react, and so do the
dust, the repeaters and the torches behind them.

What makes this possible is the kinds `K` of the framework (`ShiftInvariant.Kinds`): the class
`Joint K` says for every position whether it holds a container and of which kind, a reaction
of a block that is no container is proved for the positions without a container only
(`At K none p`), and at the bound of the nesting depth a shape update keeps the block that is
there (`Behaviour.exhausted`). So no container is ever written over, none is created, and
every container keeps its block entity.

## What is the same and what is not

The lemmas are those of the two files for `Depot`, with the same names and, wherever the code
does not call another block, the same proofs, restated for `InvM` and `RelM`:

* reading a block entity gives the same block entity with its time stamp moved on the shifted
  level (`getBlockEntity_rel` of `Basic.lean`, `InvM.bind_be`, `getHopper_rel`,
  `InvM.bind_hopper`), and the two places that look at a stamp are proved two-sidedly
  (`tryMoveInItem_inv` with `jcooldown_tac`, `pushItemsTick_inv`);
* `updateNeighbourForOutputSignal_inv` is no longer "there is no comparator": it is the lemma
  of `Basic.lean` about the neighbour updater, and through it the reactions of the comparators
  (`behOK_comparator`), in the environment the induction on the nesting depth provides;
* the blocks are no longer those of a fixed world: a block that is read fits its position
  (`Is K p b`), and that is all the code of the hopper needs to know.

## The behaviours

`behOKAt_hopper`, `behOKAt_chest` and `behOKAt_barrel`: the reactions of a hopper, a chest and
a barrel that a game tick can reach commute with the shift at the positions of their kind.
Besides the ticker of the hopper these are: the hopper that is locked or unlocked by a signal
(`checkPoweredState`, which writes the hopper in its other state over itself), the comparators
that are told when a container is replaced by a container, the shape update of a chest (two
halves that join; a chest of the class holds no water), the scheduled tick that looks whether
a container is still open (`recheckOpeners`), and the block event of a chest.

Left out here, and therefore not in the class: **droppers and dispensers** (their reactions
to a signal are not followed in this file), furnaces, brewing stands, shulker boxes, crafters,
trapped chests, copper chests and composters, minecarts, and a player who opens a container
(`useWithoutItem` of a container is not asked for).
-/

namespace Redstone

open Component Component.Container Component.Hopper QuiescentBE

namespace ShiftInvariant

namespace Mixed

open Stamped (kindOf beKind stampH refOK OptRef combine_refOK items_shiftStamp beKind_withItems
  withItems_shiftStamp any_stamp bind_items_shiftStamped items_shiftStamped
  hasChestEntity_shiftStamped combine_shiftStamped isCollisionShapeFullBlock_shiftStamped)

/-! ### The rules of the two-sided framework, for `RelM` and `InvM` -/

section Combinators

variable {K : Kinds} {m : Bool} {dt dc : ℕ} {α β : Type}

theorem RelM.pure {S : α → α → Prop} {a a' : α} (h : S a a') :
    RelM K m dt dc S (pure a : M α) (pure a') :=
  fun _ _ _ g hl hg => ⟨h, ⟨g, hg, rfl⟩, hl⟩

/-- The same reaction on both sides, written in two ways. -/
theorem InvM.of_eq {Q : α → Prop} {x x' : M α} (e : x' = x) (h : InvM K m dt dc Q x) :
    RelM K m dt dc (fun a a' => a = a' ∧ Q a) x x' := by
  subst e
  exact h

theorem RelM.ite' {S : α → α → Prop} {c c' : Prop} [Decidable c] [Decidable c']
    {x y x' y' : M α} (hcc : c ↔ c') (hx : c → RelM K m dt dc S x x')
    (hy : ¬c → RelM K m dt dc S y y') :
    RelM K m dt dc S (if c then x else y) (if c' then x' else y') := by
  by_cases hc : c
  · rw [ite_pos hc, ite_pos (hcc.1 hc)]
    exact hx hc
  · rw [ite_neg hc, ite_neg fun h => hc (hcc.2 h)]
    exact hy hc

/-- Two reactions that begin by reading the level. -/
theorem RelM.get_bind {S : β → β → Prop} {f f' : Level → M β}
    (h : ∀ l g, Joint K l → (m = false → g = l.random) →
      RelM K m dt dc S (f l) (f' (l.shiftR dt dc g))) :
    RelM K m dt dc S (get >>= f) (get >>= f') :=
  fun env henv l g hl hg => h l g hl hg env henv l g hl hg

/-- A value read off the level that the shift does not change. -/
theorem InvM.read {Q : α → Prop} {r : Level → α}
    (h : ∀ l g, Joint K l → r (l.shiftR dt dc g) = r l ∧ Q (r l)) :
    InvM K m dt dc Q (get >>= fun l => (Pure.pure (r l) : M α)) :=
  InvM.get_bind' fun l g hl => by
    refine ⟨?_, InvM.pure (h l g hl).2⟩
    rw [(h l g hl).1]

theorem InvM.allM {l : List α} {f : α → M Bool} (h : ∀ a ∈ l, InvM K m dt dc T (f a)) :
    InvM K m dt dc T (l.allM f) := by
  induction l with
  | nil => exact InvM.pure trivial
  | cons a l ih =>
    rw [List.allM]
    refine InvM.bind (h a List.mem_cons_self) fun b _ => ?_
    cases b
    · exact InvM.pure trivial
    · exact ih fun c hc => h c (List.mem_cons_of_mem _ hc)

end Combinators

/-! ### Blocks and block entities -/

section Primitives

variable {K : Kinds} {m : Bool} {dt dc : ℕ}

theorem bind_items_shiftR (l : Level) (g : JavaRandom) (p : Pos) :
    ((l.shiftR dt dc g).blockEntities p).bind items? = (l.blockEntities p).bind items? :=
  bind_items_shiftStamped l dt dc p

theorem items_shiftR (c : ContainerRef) (l : Level) (g : JavaRandom) :
    c.items (l.shiftR dt dc g) = c.items l :=
  items_shiftStamped c l dt dc

theorem combine_shiftR (l : Level) (g : JavaRandom) (state : Block) (p : Pos) :
    combine (l.shiftR dt dc g) state p true = combine l state p true :=
  combine_shiftStamped l dt dc state p

theorem isCollisionShapeFullBlock_shiftR (l : Level) (g : JavaRandom) (p : Pos) :
    (l.shiftR dt dc g).isCollisionShapeFullBlock p = l.isCollisionShapeFullBlock p :=
  isCollisionShapeFullBlock_shiftStamped l dt dc p

/-- A level of the class has no composter. -/
theorem not_composter {α : Prop} {p : Pos} {s : Blocks.Composter}
    (h : Is K p (.composter s)) : α :=
  absurd (h.good.ok rfl) Bool.false_ne_true

/-- A block entity of the class is no furnace. -/
theorem furnace_dead {α : Prop} {p : Pos} {be : BlockEntity}
    {x : FurnaceKind × BlockEntities.Furnace} (h : furnace? be = some x)
    (hk : BEat K p (some be)) : α := by
  exfalso
  cases hkp : K.kind p with
  | none =>
    have hb : beOK K be = true := hk.1 hkp
    cases be <;> first
      | exact absurd hb Bool.false_ne_true
      | cases h
  | some k =>
    obtain ⟨be', e, hb⟩ := hk.2 k hkp
    cases e
    cases be <;> first
      | (cases hb <;> done)
      | cases h

/-- A block entity of the class that is neither that of a comparator or of a moving block
nor that of a container does not exist: the branch of the code for it is never entered. -/
theorem be_dead {α : Prop} {p : Pos} {be : BlockEntity} (h : BEat K p (some be))
    (h1 : beOK K be = false) (h2 : beKind be = none) : α := by
  exfalso
  cases hkp : K.kind p with
  | none => exact absurd ((h.1 hkp).symm.trans h1) (by simp)
  | some k =>
    obtain ⟨be', e, hb⟩ := h.2 k hkp
    cases e
    exact absurd (h2.symm.trans hb) (by simp)

/-- The position of the block entity of a hopper is that of a hopper. -/
theorem hopper_cell {p : Pos} {d : BlockEntities.Hopper} (h : BEat K p (some (.hopper d))) :
    K.kind p = some .hopper := by
  cases hkp : K.kind p with
  | none => exact absurd (h.1 hkp) Bool.false_ne_true
  | some k =>
    obtain ⟨be', e, hb⟩ := h.2 k hkp
    cases e
    exact hb.symm

/-- At the position of a hopper, the block entity of a hopper is what is asked for. -/
theorem beAt_hopper {p : Pos} (hp : K.kind p = some .hopper) (d : BlockEntities.Hopper) :
    BEat K p (some (.hopper d)) :=
  ⟨fun h0 => absurd (hp.symm.trans h0) (by simp), fun _ hk' => ⟨_, rfl, hp.symm.trans hk'⟩⟩

/-- A reaction that reads a block entity and then does the same for a block entity and for the
block entity with its time stamp moved. -/
theorem InvM.bind_be {β : Type} {R : β → Prop} {p : Pos} {f : Option BlockEntity → M β}
    (hσ : ∀ o, f (o.map (BlockEntity.shiftStamp dt)) = f o)
    (hf : ∀ o, BEat K p o → InvM K m dt dc R (f o)) :
    InvM K m dt dc R (Level.getBlockEntity p >>= f) :=
  InvM.bind_rel (getBlockEntity_rel p) (fun o _ => hσ o) hf

/-- **A change of the block entity at `p`** that keeps its kind, leaves the block entity of a
comparator or of a moving block allowed, and commutes with the time stamps. -/
theorem modifyBE_inv (p : Pos) (f : BlockEntity → BlockEntity)
    (hk : ∀ be, beKind (f be) = beKind be)
    (hok : ∀ be, beOK K be = true → beOK K (f be) = true)
    (hσ : ∀ be, f (BlockEntity.shiftStamp dt be) = BlockEntity.shiftStamp dt (f be)) :
    InvM K m dt dc T (do
      if let some be ← Level.getBlockEntity p then Level.setBlockEntity p (f be)) := by
  refine RelM.bind (getBlockEntity_rel p) ?_
  rintro o _ ⟨rfl, h⟩
  cases o with
  | none => exact InvM.pure trivial
  | some be =>
    have hb : BEat K p (some (f be)) :=
      ⟨fun h0 => hok be (h.1 h0), fun k hk' => by
        obtain ⟨be', e, hbk⟩ := h.2 k hk'
        cases e
        exact ⟨_, rfl, (hk be).trans hbk⟩⟩
    have hs := setBlockEntity_rel (K := K) (m := m) (dt := dt) (dc := dc) p hb
    rw [← hσ be] at hs
    exact fun env henv l g hl hg => ⟨⟨rfl, trivial⟩, (hs env henv l g hl hg).2⟩

/-- **The record of the hopper at `p`.** On the shifted level it is the record with its time
stamp moved; if there is one, `p` is the position of a hopper. -/
theorem getHopper_rel (p : Pos) :
    RelM K m dt dc (fun o o' => o' = o.map (stampH dt) ∧
        (o.isSome = true → K.kind p = some .hopper))
      (getHopper p) (getHopper p) := by
  unfold getHopper
  refine RelM.bind (getBlockEntity_rel p) ?_
  rintro o _ ⟨rfl, hc⟩
  cases o with
  | none => exact RelM.pure ⟨rfl, fun h => absurd h Bool.false_ne_true⟩
  | some be =>
    cases be <;> first
      | exact RelM.pure ⟨rfl, fun _ => hopper_cell hc⟩
      | exact RelM.pure ⟨rfl, fun h => absurd h Bool.false_ne_true⟩

/-- A reaction that reads the record of a hopper and then does the same for a record and for
the record with its time stamp moved. -/
theorem InvM.bind_hopper {β : Type} {R : β → Prop} {p : Pos}
    {f : Option BlockEntities.Hopper → M β} (hσ : ∀ o, f (o.map (stampH dt)) = f o)
    (hf : ∀ o, (o.isSome = true → K.kind p = some .hopper) → InvM K m dt dc R (f o)) :
    InvM K m dt dc R (getHopper p >>= f) :=
  InvM.bind_rel (getHopper_rel p) (fun o _ => hσ o) hf

/-- **A change of the record of the hopper at `p`** that commutes with the time stamps. -/
theorem modifyHopper_inv (p : Pos) (f : BlockEntities.Hopper → BlockEntities.Hopper)
    (hσ : ∀ h, f (stampH dt h) = stampH dt (f h)) : InvM K m dt dc T (modifyHopper p f) := by
  unfold modifyHopper
  refine RelM.bind (getHopper_rel p) ?_
  rintro o _ ⟨rfl, hk⟩
  cases o with
  | none => exact InvM.pure trivial
  | some h =>
    have hs := setBlockEntity_rel (K := K) (m := m) (dt := dt) (dc := dc) p
      (beAt_hopper (hk rfl) (f h))
    have e : BlockEntity.shiftStamp dt (.hopper (f h)) = .hopper (f (stampH dt h)) := by
      rw [hσ]
      rfl
    rw [e] at hs
    exact fun env henv l g hl hg => ⟨⟨rfl, trivial⟩, (hs env henv l g hl hg).2⟩

/-! ### The comparators around -/

/-- **Telling the comparators around.** In a level of this class they are there, and what
they do is the lemma of the neighbour updater. -/
theorem updateNeighbourForOutputSignal_inv (p : Pos) (block : BlockId) :
    InvM K m dt dc T (Level.updateNeighbourForOutputSignal p block) :=
  core_updateNeighbourForOutputSignal_inv runUpdates_inv p block

theorem blockEntityChanged_inv (p : Pos) : InvM K m dt dc T (blockEntityChanged p) := by
  unfold blockEntityChanged
  refine InvM.bind (getBlock_inv p) fun state _ =>
    InvM.ite (fun _ => ?_) fun _ => InvM.pure trivial
  exact updateNeighbourForOutputSignal_inv p state.id

end Primitives

/-- Proves that a reaction commutes with the shift from the same fact about its parts: the
lemmas given in brackets and the hypotheses. A read of a block entity or of the record of a
hopper is passed if what follows does not look at the time stamp; a branch for a block entity
or a container that a level of this class does not have is closed by the hypothesis that
says so. -/
syntax "jinv" (" [" term,* "]")? : tactic

/-- `jinv` with one more step, which is tried before a read of the record of a hopper is split
into the read and what follows. -/
syntax "jinv_core " tactic " [" term,* "]" : tactic

macro_rules
  | `(tactic| jinv) => `(tactic| jinv_core fail [])
  | `(tactic| jinv [$ls,*]) => `(tactic| jinv_core fail [$ls,*])
  | `(tactic| jinv_core $extra [$ls,*]) => do
    let alts ← ls.getElems.mapM fun l => `(tacticSeq| with_reducible exact $l)
    let alts' ← ls.getElems.mapM fun l =>
      `(tacticSeq| with_reducible exact InvM.mono (fun _ _ => trivial) $l)
    `(tactic| repeat' first
      | exact absurd (by assumption) Bool.false_ne_true
      | exact absurd (by assumption) List.not_mem_nil
      | exact be_dead (by assumption) rfl rfl
      | with_reducible assumption
      | with_reducible exact trivial
      | ((with_reducible apply InvM.pure); first | exact trivial | exact rfl | assumption)
      $[| $alts]*
      | ((with_reducible apply InvM.bind_be) <;>
          [(intro o; rcases o with _ | be <;> [rfl; (cases be <;> rfl)]); intro _ _])
      | ((with_reducible apply InvM.bind_hopper) <;> [(intro o; cases o <;> rfl); intro _ _])
      | ($extra:tactic)
      | (with_reducible apply InvM.forIn (Q := T) trivial; intro _ _ _ _)
      | (with_reducible apply InvM.forM; intro _ _)
      | (with_reducible apply InvM.allM; intro _ _)
      | (with_reducible apply InvM.bind; rotate_left; intro _ _; rotate_right)
      | (with_reducible apply InvM.ite <;> intro _)
      $[| $alts']*
      | dsimp only
      | split)

/-! ### The operations of a container -/

section Containers

variable {K : Kinds} {m : Bool} {dt dc : ℕ}

theorem getItems_inv (p : Pos) : InvM K m dt dc T (getItems p) :=
  InvM.read fun l g _ => ⟨by rw [bind_items_shiftR], trivial⟩

theorem setItems_inv (p : Pos) (inv : Inventory) : InvM K m dt dc T (setItems p inv) :=
  modifyBE_inv p (withItems inv) (beKind_withItems inv)
    (fun be h => by
      cases be <;> first
        | exact h
        | exact absurd h Bool.false_ne_true)
    (withItems_shiftStamp dt inv)

theorem blockEntitySetChanged_inv (p : Pos) : InvM K m dt dc T (blockEntitySetChanged p) := by
  unfold blockEntitySetChanged
  jinv [blockEntityChanged_inv _]

variable {c : ContainerRef} (hc : refOK c = true)

include hc

theorem size_inv : InvM K m dt dc T c.size := by
  cases c with
  | single p => exact InvM.read fun l g _ => ⟨by rw [items_shiftR], trivial⟩
  | double p q => exact InvM.read fun l g _ => ⟨by rw [items_shiftR], trivial⟩
  | composter p s => exact absurd hc Bool.false_ne_true
  | entity i => exact absurd hc Bool.false_ne_true

theorem isEmpty_inv : InvM K m dt dc T c.isEmpty := by
  cases c with
  | single p => exact InvM.read fun l g _ => ⟨by rw [items_shiftR], trivial⟩
  | double p q => exact InvM.read fun l g _ => ⟨by rw [items_shiftR], trivial⟩
  | composter p s => exact absurd hc Bool.false_ne_true
  | entity i => exact absurd hc Bool.false_ne_true

theorem locate_inv (slot : ℕ) : InvM K m dt dc T (c.locate slot) := by
  cases c with
  | single p => exact InvM.pure trivial
  | double p q => exact InvM.bind (getItems_inv p) fun _ _ => InvM.pure trivial
  | composter p s => exact absurd hc Bool.false_ne_true
  | entity i => exact absurd hc Bool.false_ne_true

theorem getItem_inv (slot : ℕ) : InvM K m dt dc T (c.getItem slot) := by
  on_refs c hc =>
    unfold ContainerRef.getItem
    jinv [locate_inv hc _, getItems_inv _]

theorem setChanged_inv : InvM K m dt dc T c.setChanged := by
  cases c with
  | single p => exact blockEntitySetChanged_inv p
  | double p q => exact InvM.bind (blockEntityChanged_inv p) fun _ _ => blockEntityChanged_inv q
  | composter p s => exact absurd hc Bool.false_ne_true
  | entity i => exact absurd hc Bool.false_ne_true

theorem isWorldly_inv : InvM K m dt dc T c.isWorldly := by
  on_refs c hc =>
    unfold ContainerRef.isWorldly
    jinv

theorem slotsForFace_inv (d : Direction) : InvM K m dt dc T (c.slotsForFace d) := by
  on_refs c hc =>
    unfold ContainerRef.slotsForFace
    jinv

theorem slots_inv (d : Direction) : InvM K m dt dc T (c.slots d) := by
  unfold ContainerRef.slots
  jinv [isWorldly_inv hc, slotsForFace_inv hc d, size_inv hc]

theorem canPlaceItem_inv (slot : ℕ) (s : ItemStack) : InvM K m dt dc T (c.canPlaceItem slot s) := by
  on_refs c hc =>
    unfold ContainerRef.canPlaceItem
    jinv

theorem canPlaceItemThroughFace_inv (slot : ℕ) (s : ItemStack) (d : Option Direction) :
    InvM K m dt dc T (c.canPlaceItemThroughFace slot s d) := by
  on_refs c hc =>
    unfold ContainerRef.canPlaceItemThroughFace
    jinv [canPlaceItem_inv hc _ _]

theorem canPlaceItemInContainer_inv (s : ItemStack) (slot : ℕ) (d : Option Direction) :
    InvM K m dt dc T (c.canPlaceItemInContainer s slot d) := by
  unfold ContainerRef.canPlaceItemInContainer
  jinv [canPlaceItem_inv hc _ _, isWorldly_inv hc, canPlaceItemThroughFace_inv hc _ _ _]

theorem canTakeItem_inv (into : Inventory) (s : ItemStack) :
    InvM K m dt dc T (c.canTakeItem into s) := by
  on_refs c hc =>
    unfold ContainerRef.canTakeItem
    jinv

theorem canTakeItemThroughFace_inv (slot : ℕ) (s : ItemStack) (d : Direction) :
    InvM K m dt dc T (c.canTakeItemThroughFace slot s d) := by
  on_refs c hc =>
    unfold ContainerRef.canTakeItemThroughFace
    jinv

theorem canTakeItemFromContainer_inv (into : Inventory) (s : ItemStack) (slot : ℕ)
    (d : Direction) : InvM K m dt dc T (c.canTakeItemFromContainer into s slot d) := by
  unfold ContainerRef.canTakeItemFromContainer
  jinv [canTakeItem_inv hc _ _, isWorldly_inv hc, canTakeItemThroughFace_inv hc _ _ _]

theorem removeItem_inv (slot : ℕ) : InvM K m dt dc T (c.removeItem slot) := by
  on_refs c hc =>
    unfold ContainerRef.removeItem
    jinv [locate_inv hc _, getItems_inv _, setItems_inv _ _, blockEntitySetChanged_inv _]

theorem setItem_inv (slot : ℕ) (s : ItemStack) : InvM K m dt dc T (c.setItem slot s) := by
  on_refs c hc =>
    unfold ContainerRef.setItem
    jinv [locate_inv hc _, getItems_inv _, setItems_inv _ _, blockEntitySetChanged_inv _,
      furnace_dead (by assumption) (by assumption)]

theorem restoreItem_inv (slot : ℕ) (s : ItemStack) : InvM K m dt dc T (c.restoreItem slot s) := by
  on_refs c hc =>
    unfold ContainerRef.restoreItem
    jinv [locate_inv hc _, getItems_inv _, setItems_inv _ _, blockEntitySetChanged_inv _]

end Containers

/-! ### Finding containers -/

section Finding

variable {K : Kinds} {m : Bool} {dt dc : ℕ}

theorem getBlockContainer_inv (p : Pos) : InvM K m dt dc OptRef (getBlockContainer p) := by
  unfold getBlockContainer
  refine InvM.bind (getBlock_inv p) fun state hstate => ?_
  split
  · exact not_composter hstate
  · refine InvM.ite (fun _ => InvM.pure rfl) fun _ => ?_
    refine InvM.bind_be (fun o => ?_) fun o _ => ?_
    · rcases o with _ | be <;> [rfl; (cases be <;> rfl)]
    · cases o with
      | none => exact InvM.pure rfl
      | some be =>
        refine InvM.ite (fun _ => InvM.pure rfl) fun _ =>
          InvM.ite (fun _ => ?_) fun _ => InvM.pure rfl
        exact InvM.read fun l g _ => ⟨combine_shiftR l g state p, combine_refOK _ _ _ _⟩

theorem getEntityContainer_inv (p : Pos) : InvM K m dt dc OptRef (getEntityContainer p) := by
  intro env _ l g hl hg
  have e1 : run ((getEntityContainer p).run env) l = (none, l) :=
    Level.getEntityContainer_of_empty p env l hl.noEntities
  have e2 : run ((getEntityContainer p).run env) (l.shiftR dt dc g) =
      (none, l.shiftR dt dc g) :=
    Level.getEntityContainer_of_empty p env _
      (show (l.shiftR dt dc g).entities = [] from hl.noEntities)
  rw [e1, e2]
  exact ⟨⟨rfl, rfl⟩, ⟨g, hg, rfl⟩, hl⟩

theorem getContainerAt_inv (p : Pos) : InvM K m dt dc OptRef (getContainerAt p) := by
  unfold getContainerAt
  refine InvM.bind (getBlockContainer_inv p) fun o ho => ?_
  cases o with
  | some c => exact InvM.pure ho
  | none => exact getEntityContainer_inv p

theorem asHopper_inv (c : ContainerRef) : InvM K m dt dc T (asHopper c) := by
  unfold asHopper
  jinv

end Finding

/-! ### Moving an item into a container -/

/-- The step of `Container.tryMoveInItem` that looks at the time stamps. The hopper that
received an item while it was empty gets its cooldown: eight ticks, or seven if it was ticked
no earlier than the hopper `fh` the item comes from. The record of the receiver is read
(`getHopper_rel`), then that of the sender; on the shifted level both stamps are `dt` later, so
the comparison has the same outcome and what follows is the same reaction on both sides. -/
macro "jcooldown_tac " fh:ident : tactic => `(tactic|
  (refine RelM.bind (getHopper_rel _) ?_; rintro o o2 ⟨e, -⟩; subst e;
   rcases o with _ | h <;>
    [refine InvM.of_eq rfl ?_;
     (refine RelM.ite' Iff.rfl (fun _ => ?_) (fun _ => ?_) <;>
      [(rcases $fh:ident with _ | f <;>
        [refine InvM.of_eq (by simp only [pure_bind, Option.any_none]) ?_;
         (refine RelM.bind (getHopper_rel _) ?_; rintro o' o3 ⟨e', -⟩; subst e';
          refine InvM.of_eq (by simp only [pure_bind, any_stamp]) ?_)]);
       refine InvM.of_eq rfl ?_])]))

section Moving

variable {K : Kinds} {m : Bool} {dt dc : ℕ}

set_option maxHeartbeats 4000000 in
-- The function is long, and the two forms of a container are followed separately.
/-- **Putting a stack into a slot.** The one place in `Component.Container` that compares time
stamps (`jcooldown_tac`). -/
theorem tryMoveInItem_inv (fromHopper : Option Pos) {c : ContainerRef} (hc : refOK c = true)
    (stack : ItemStack) (slot : ℕ) (direction : Option Direction) :
    InvM K m dt dc T (tryMoveInItem fromHopper c stack slot direction) := by
  unfold tryMoveInItem
  on_refs c hc =>
    jinv_core (jcooldown_tac fromHopper) [getItem_inv hc _, canPlaceItemInContainer_inv hc _ _ _,
      isEmpty_inv hc, setItem_inv hc _ _, locate_inv hc _, getItems_inv _, setItems_inv _ _,
      asHopper_inv _, modifyHopper_inv _ _ (fun _ => by with_unfolding_all rfl),
      setChanged_inv hc]

theorem addItem_inv (fromHopper : Option Pos) {c : ContainerRef} (hc : refOK c = true)
    (stack : ItemStack) (direction : Option Direction) :
    InvM K m dt dc T (addItem fromHopper c stack direction) := by
  unfold addItem
  jinv [isWorldly_inv hc, slotsForFace_inv hc _, size_inv hc,
    tryMoveInItem_inv fromHopper hc _ _ _]

end Moving

/-! ### The code of the hopper -/

section HopperCode

variable {K : Kinds} {m : Bool} {dt dc : ℕ}

theorem isFullContainer_inv {c : ContainerRef} (hc : refOK c = true) (d : Direction) :
    InvM K m dt dc T (isFullContainer c d) := by
  unfold isFullContainer
  jinv [slots_inv hc d, getItem_inv hc _]

theorem ejectItems_inv (s : Blocks.Hopper) (p : Pos) : InvM K m dt dc T (ejectItems s p) := by
  unfold ejectItems
  dsimp only
  refine InvM.bind (getContainerAt_inv _) fun o ho => ?_
  cases o with
  | none => exact InvM.pure trivial
  | some c =>
    have hc : refOK c = true := ho
    jinv [isFullContainer_inv hc _, modifyHopper_inv _ _ (fun _ => by with_unfolding_all rfl),
      addItem_inv _ hc _ _, setChanged_inv hc]

theorem tryTakeInItemFromSlot_inv (p : Pos) {c : ContainerRef} (hc : refOK c = true)
    (slot : ℕ) : InvM K m dt dc T (tryTakeInItemFromSlot p c slot) := by
  have hs : refOK (ContainerRef.single p) = true := rfl
  unfold tryTakeInItemFromSlot
  jinv [getItem_inv hc _, canTakeItemFromContainer_inv hc _ _ _ _, removeItem_inv hc _,
    asHopper_inv _, addItem_inv _ hs _ _, setChanged_inv hc, restoreItem_inv hc _ _]

theorem suckInItems_inv (p : Pos) : InvM K m dt dc T (suckInItems p) := by
  unfold suckInItems
  dsimp only
  refine InvM.bind (getContainerAt_inv _) fun o ho => ?_
  cases o with
  | some c =>
    have hc : refOK c = true := ho
    jinv [slots_inv hc _, tryTakeInItemFromSlot_inv p hc _]
  | none =>
    refine InvM.bind (getBlock_inv _) fun state _ => ?_
    refine InvM.get_bind' fun l g _ => ⟨by rw [isCollisionShapeFullBlock_shiftR], ?_⟩
    refine InvM.ite (fun _ => ?_) fun _ => InvM.pure trivial
    refine InvM.get_bind' fun l g hl => ?_
    rw [Level.getItemsAtAndAbove_of_empty l p hl.noEntities,
      Level.getItemsAtAndAbove_of_empty (l.shiftR dt dc g) p hl.noEntities]
    refine ⟨rfl, InvM.bind (InvM.forIn (Q := T) trivial fun a ha => absurd ha List.not_mem_nil)
      fun r _ => ?_⟩
    split <;> exact InvM.pure trivial

theorem tryMoveItems_inv (s : Blocks.Hopper) (p : Pos) {action : M Bool}
    (ha : InvM K m dt dc T action) : InvM K m dt dc T (tryMoveItems s p action) := by
  unfold tryMoveItems
  refine InvM.bind_hopper (fun o => by cases o <;> rfl) fun o _ => ?_
  cases o with
  | none => exact InvM.pure trivial
  | some h =>
    refine InvM.ite (fun _ => ?_) fun _ => InvM.pure trivial
    dsimp only
    -- what follows the push, whether or not anything was pushed
    refine InvM.ite (fun _ => InvM.bind (ejectItems_inv s p) fun changed _ => ?_) fun _ => ?_
    all_goals
      refine InvM.bind_hopper (fun o => by cases o <;> rfl) fun o _ => ?_
      cases o with
      | none => exact InvM.pure trivial
      | some h' =>
        refine InvM.ite (fun _ => InvM.bind ha fun pulled _ => ?_) fun _ => ?_
        all_goals
          exact InvM.ite
            (fun _ => InvM.bind (Q := T) (modifyHopper_inv _ _ fun _ => rfl) fun _ _ =>
              updateNeighbourForOutputSignal_inv _ _)
            fun _ => InvM.pure trivial

/-- **The ticker of a hopper.** It writes the game time into the record of the hopper: on the
shifted level the game time is `dt` later, and so is the stamp that is written. -/
theorem pushItemsTick_inv (s : Blocks.Hopper) (p : Pos) :
    InvM K m dt dc T (pushItemsTick s p) := by
  unfold pushItemsTick
  refine RelM.bind (getHopper_rel p) ?_
  rintro o _ ⟨rfl, hk⟩
  cases o with
  | none => exact InvM.pure trivial
  | some h =>
    have hp : K.kind p = some .hopper := hk rfl
    refine RelM.get_bind fun l g _ _ => ?_
    refine RelM.ite' Iff.rfl (fun _ => ?_) fun _ => ?_
    · have hs := setBlockEntity_rel (K := K) (m := m) (dt := dt) (dc := dc) p
        (beAt_hopper hp { h with
          cooldownTime := h.cooldownTime - 1, tickedGameTime := l.gameTime })
      exact fun env henv l' g' hl' hg' => ⟨⟨rfl, trivial⟩, (hs env henv l' g' hl' hg').2⟩
    · have hs := setBlockEntity_rel (K := K) (m := m) (dt := dt) (dc := dc) p
        (beAt_hopper hp { h with cooldownTime := 0, tickedGameTime := l.gameTime })
      refine RelM.bind (S := fun _ _ => True) hs fun _ _ _ => ?_
      exact tryMoveItems_inv s p (suckInItems_inv p)

end HopperCode

end Mixed

end ShiftInvariant

end Redstone
