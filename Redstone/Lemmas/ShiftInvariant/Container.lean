import Redstone.Proof.QuiescentBE
import Redstone.Lemmas.ShiftInvariant.Basic

/-!
# The time shift with time stamps: the two-sided framework, and the containers

The first part of the proof that `Redstone/Lemmas/ShiftInvariant/Hopper.lean` states: a game
tick of a level of hoppers and containers commutes with `Level.shiftStamped`, the time shift
that also moves the game time every hopper records (`tickedGameTime`).

## Why the framework of `Basic.lean` does not fit

`Redstone/Lemmas/ShiftInvariant/Basic.lean` compares a reaction on a level with the same
reaction on the shifted level and asks for the *same* result on both sides (`Inv`, `InvM`).
With hoppers that is false: `Level.getBlockEntity` returns a hopper record on one side and the
record with another time stamp on the other. Here the two runs are related, not equated:

* `DRel S x x'` says that `x` on a level and `x'` on the shifted level give results related
  by `S`, that the level after `x'` is the level after `x`, shifted, and that `x` changes
  nothing but block entities.
* `DInv Q x` is the case of one reaction with the same result on both sides.
* A reaction that reads a block entity and does not look at the stamp is brought back to the
  one-sided form by `DInv.bind_be` and `DInv.bind_hopper`: what follows the read gives the
  same reaction for a record and for the record with its stamp moved.
* The two places that do look at the stamp are proved two-sidedly: the ticker of the hopper,
  which writes the game time into the record (`Hopper.pushItemsTick`, in `Hopper.lean`), and
  `Container.tryMoveInItem`, which compares the stamp of the hopper that receives an item
  with that of the hopper it comes from (`tryMoveInItem_inv`, `cooldown_tac`). Both stamps
  are moved by the same amount, so the comparison has the same outcome.

## The levels

`Inner w l`: the blocks of the level `l` are those of the world `w`, the level has no entity,
and its block entities are exactly those of the containers of `w`, each of the kind of its
block. The world itself is `WorldOK`: it has no comparator and no composter, and a block that
is not a container (`kindOf`: hopper, chest, barrel, dropper, dispenser) has no block entity.
Any other block may be there: stone, a lever, dust, a repeater.

In such a level nothing the code of the hopper does reaches the reaction of another block:
`setChanged` tells the comparators around, and there are none. So no reaction is looked up in
the environment, the neighbour updater never runs, and the blocks never change. That is what
makes the proof independent of the environment (`DRel` holds for every `Env`) and of the bound
on the nesting of reactions; `Hopper.lean` says why a level with a comparator is out of reach.

## What is covered of `Component.Container`

The paths a hopper takes with these containers: finding the container (`getContainerAt`,
`getBlockContainer` with the double chest of `combine`), its slots and what may go in and out
(`slots`, `canPlaceItemInContainer`, `canTakeItemFromContainer`), `getItem`, `removeItem`,
`setItem`, `restoreItem`, `setChanged`, `tryMoveInItem` and `addItem`. The branches for
furnaces, brewing stands, shulker boxes, crafters, jukeboxes, chiseled bookshelves, shelves,
decorated pots, composters and minecarts are not proved: a level of this class has none.
-/

namespace Redstone

open Component Component.Container QuiescentBE

namespace ShiftInvariant.Stamped

/-! ### The containers -/

/-- The kind of container a block is, for the containers of this class. -/
def kindOf : Block → Option BlockId
  | .hopper _ => some .hopper
  | .chest _ => some .chest
  | .barrel _ => some .barrel
  | .dropper _ => some .dropper
  | .dispenser _ => some .dispenser
  | _ => none

/-- The kind of container a block entity belongs to. -/
def beKind : BlockEntity → Option BlockId
  | .hopper _ => some .hopper
  | .chest _ => some .chest
  | .barrel _ => some .barrel
  | .dropper _ => some .dropper
  | .dispenser _ => some .dispenser
  | _ => none

/-- The block entity is that of a container of this class. -/
def kindBE (be : BlockEntity) : Bool := (beKind be).isSome

/-- The block entity that was read, if there was one, is that of a container of this class. -/
abbrev OptKind (o : Option BlockEntity) : Prop := o.all kindBE = true

/-- The record of a hopper with its time stamp moved on. -/
@[reducible] def stampH (dt : ℕ) (h : BlockEntities.Hopper) : BlockEntities.Hopper :=
  { h with tickedGameTime := h.tickedGameTime + dt }

theorem beKind_shiftStamp (dt : ℕ) (be : BlockEntity) :
    beKind (BlockEntity.shiftStamp dt be) = beKind be := by
  cases be <;> rfl

theorem items_shiftStamp (dt : ℕ) (be : BlockEntity) :
    items? (BlockEntity.shiftStamp dt be) = items? be := by
  cases be <;> rfl

theorem beKind_withItems (inv : Inventory) (be : BlockEntity) :
    beKind (withItems inv be) = beKind be := by
  cases be <;> rfl

theorem withItems_shiftStamp (dt : ℕ) (inv : Inventory) (be : BlockEntity) :
    withItems inv (BlockEntity.shiftStamp dt be) =
      BlockEntity.shiftStamp dt (withItems inv be) := by
  cases be <;> rfl

/-- A block entity of this class is no furnace. -/
theorem furnace_dead {α : Prop} {be : BlockEntity} {x : FurnaceKind × BlockEntities.Furnace}
    (h : furnace? be = some x) (hk : OptKind (some be)) : α := by
  cases be <;> first
    | exact absurd hk Bool.false_ne_true
    | cases h

/-- A block of the kind of the hopper is a hopper. -/
theorem hopper_of_kind {b : Block} (h : kindOf b = some .hopper) : ∃ s, b = .hopper s := by
  cases b <;> first
    | exact ⟨_, rfl⟩
    | cases h

/-- The world of a level of this class: no comparator, no composter, and no block with a block
entity besides the containers. -/
class WorldOK (w : World) : Prop where
  comparator : ∀ p, (w.blockAt p).is .comparator = false
  composter : ∀ p, (w.blockAt p).is .composter = false
  noBlockEntity : ∀ p, kindOf (w.blockAt p) = none → (w.blockAt p).hasBlockEntity = false

/-- The level has the blocks of `w` and no entity, and its block entities are those of the
containers of `w`, each of the kind of its block. -/
structure Inner (w : World) (l : Level) : Prop where
  world : l.world = w
  cells : ∀ p, (l.blockEntities p).bind beKind = kindOf (w.blockAt p)
  kinds : ∀ p, OptKind (l.blockEntities p)
  noEntities : l.entities = []

theorem Inner.blockAt {w : World} {l : Level} (h : Inner w l) (p : Pos) :
    l.blockAt p = w.blockAt p := by
  rw [← h.world]
  rfl

/-! ### The shift and the block entities -/

theorem shiftStamped_setBE (l : Level) (dt dc : ℕ) (bes : PosMap BlockEntity) :
    ({ l with blockEntities := bes } : Level).shiftStamped dt dc =
      { l.shiftStamped dt dc with blockEntities := bes.map (BlockEntity.shiftStamp dt) } := rfl

theorem map_insert {α β : Type} (f : α → β) (m : PosMap α) (p : Pos) (v : α) :
    (m.insert p v).map f = (m.map f).insert p (f v) := by
  refine PosMap.ext fun q => ?_
  rw [PosMap.map_apply, PosMap.insert_apply, PosMap.insert_apply, PosMap.map_apply]
  split <;> rfl

theorem bind_items_shiftStamped (l : Level) (dt dc : ℕ) (p : Pos) :
    ((l.shiftStamped dt dc).blockEntities p).bind items? = (l.blockEntities p).bind items? := by
  rw [Level.blockEntities_shiftStamped]
  cases l.blockEntities p with
  | none => rfl
  | some be => exact items_shiftStamp dt be

theorem items_shiftStamped (c : ContainerRef) (l : Level) (dt dc : ℕ) :
    c.items (l.shiftStamped dt dc) = c.items l := by
  unfold ContainerRef.items
  simp only [bind_items_shiftStamped]

theorem hasChestEntity_shiftStamped (l : Level) (dt dc : ℕ) (trapped : Bool) (p : Pos) :
    hasChestEntity (l.shiftStamped dt dc) trapped p = hasChestEntity l trapped p := by
  unfold hasChestEntity
  rw [Level.blockEntities_shiftStamped]
  cases l.blockEntities p with
  | none => rfl
  | some be => cases be <;> rfl

/-- The double chest a chest belongs to does not depend on the time stamps, when it is asked
for whether or not the chest is blocked, as the hopper asks. -/
theorem combine_shiftStamped (l : Level) (dt dc : ℕ) (state : Block) (p : Pos) :
    combine (l.shiftStamped dt dc) state p true = combine l state p true := by
  simp only [combine, hasChestEntity_shiftStamped, Level.blockAt_shiftStamped, Bool.not_true,
    Bool.false_and]

/-- Whether the block at `p` conducts does not depend on the time stamps (it is read off the
block, and for a shulker box off its lid). -/
theorem isRedstoneConductor_shiftStamped (l : Level) (dt dc : ℕ) (p : Pos) :
    (l.shiftStamped dt dc).isRedstoneConductor p = l.isRedstoneConductor p := by
  unfold Level.isRedstoneConductor Level.supportAttrs
  rw [Level.blockEntities_shiftStamped, Level.blockAt_shiftStamped]
  cases l.blockEntities p with
  | none => rfl
  | some be =>
    cases be with
    | hopper h =>
      generalize l.blockAt p = b
      cases b <;> rfl
    | _ => rfl

/-- Whether the block at `p` has the collision shape of a full block does not depend on the
time stamps (it is read off the block, and for a moving block off its block entity). -/
theorem isCollisionShapeFullBlock_shiftStamped (l : Level) (dt dc : ℕ) (p : Pos) :
    (l.shiftStamped dt dc).isCollisionShapeFullBlock p = l.isCollisionShapeFullBlock p := by
  unfold Level.isCollisionShapeFullBlock
  rw [Level.blockEntities_shiftStamped, Level.blockAt_shiftStamped]
  cases l.blockEntities p with
  | none => rfl
  | some be => cases be <;> rfl

/-- The containers a hopper is given: the block entity at a position, or the two halves of a
double chest. -/
def refOK : ContainerRef → Bool
  | .single _ | .double _ _ => true
  | _ => false

/-- The container that was found, if there was one, is one of `refOK`. -/
abbrev OptRef (o : Option ContainerRef) : Prop := o.all refOK = true

theorem combine_refOK (l : Level) (state : Block) (p : Pos) (b : Bool) :
    OptRef (combine l state p b) := by
  unfold combine
  dsimp only
  (repeat' split) <;> rfl

/-! ### The two runs -/

section Framework

variable (w : World) (dt dc : ℕ)

/-- `x` on a level `l` of the class and `x'` on `l.shiftStamped dt dc`, in any environment: the
results are related by `S`, the level after `x'` is the level after `x`, shifted, the level
after `x` is of the class again, and `x` has changed nothing but block entities. -/
def DRel {α : Type} (S : α → α → Prop) (x x' : M α) : Prop :=
  ∀ (env : Env) (l : Level), Inner w l →
    S (x env l).1 (x' env (l.shiftStamped dt dc)).1 ∧
      (x' env (l.shiftStamped dt dc)).2 = (x env l).2.shiftStamped dt dc ∧
      Inner w (x env l).2 ∧ ∃ bes, (x env l).2 = { l with blockEntities := bes }

/-- `x` commutes with the shift, gives the same result on the level and on the shifted level,
and the result satisfies `Q`. -/
def DInv {α : Type} (Q : α → Prop) (x : M α) : Prop :=
  DRel w dt dc (fun a a' => a = a' ∧ Q a) x x

/-- The postcondition that holds of everything. -/
abbrev T {α : Type} : α → Prop := fun _ => True

end Framework

section Combinators

variable {w : World} {dt dc : ℕ} {α β : Type}

theorem DRel.bind {S : α → α → Prop} {S' : β → β → Prop} {x x' : M α} {f f' : α → M β}
    (hx : DRel w dt dc S x x') (hf : ∀ a a', S a a' → DRel w dt dc S' (f a) (f' a')) :
    DRel w dt dc S' (x >>= f) (x' >>= f') := by
  intro env l hl
  obtain ⟨h1, h2, h3, bes, h4⟩ := hx env l hl
  rw [bind_apply, bind_apply, h2]
  obtain ⟨g1, g2, g3, bes', g4⟩ := hf _ _ h1 env _ h3
  exact ⟨g1, g2, g3, bes', g4.trans
    ((congrArg (fun L : Level => ({ L with blockEntities := bes' } : Level)) h4).trans rfl)⟩

theorem DRel.pure {S : α → α → Prop} {a a' : α} (h : S a a') :
    DRel w dt dc S (pure a : M α) (pure a') :=
  fun _ l hl => ⟨h, rfl, hl, l.blockEntities, rfl⟩

theorem DRel.congr_right {S : α → α → Prop} {x x' x'' : M α} (e : x'' = x')
    (h : DRel w dt dc S x x') : DRel w dt dc S x x'' := by
  subst e
  exact h

/-- The same reaction on both sides, written in two ways. -/
theorem DInv.of_eq {Q : α → Prop} {x x' : M α} (e : x' = x) (h : DInv w dt dc Q x) :
    DRel w dt dc (fun a a' => a = a' ∧ Q a) x x' := by
  subst e
  exact h

theorem DRel.ite' {S : α → α → Prop} {c c' : Prop} [Decidable c] [Decidable c']
    {x y x' y' : M α} (hcc : c ↔ c') (hx : c → DRel w dt dc S x x')
    (hy : ¬c → DRel w dt dc S y y') :
    DRel w dt dc S (if c then x else y) (if c' then x' else y') := by
  by_cases hc : c
  · rw [ite_pos hc, ite_pos (hcc.1 hc)]
    exact hx hc
  · rw [ite_neg hc, ite_neg fun h => hc (hcc.2 h)]
    exact hy hc

/-- Two reactions that begin by reading the level. -/
theorem DRel.get_bind {S : β → β → Prop} {f f' : Level → M β}
    (h : ∀ l, Inner w l → DRel w dt dc S (f l) (f' (l.shiftStamped dt dc))) :
    DRel w dt dc S (get >>= f) (get >>= f') :=
  fun env l hl => h l hl env l hl

theorem DInv.pure {Q : α → Prop} {a : α} (h : Q a) : DInv w dt dc Q (pure a : M α) :=
  DRel.pure ⟨rfl, h⟩

theorem DInv.bind {Q : α → Prop} {R : β → Prop} {x : M α} {f : α → M β}
    (hx : DInv w dt dc Q x) (hf : ∀ a, Q a → DInv w dt dc R (f a)) :
    DInv w dt dc R (x >>= f) :=
  DRel.bind hx (by rintro a _ ⟨rfl, ha⟩; exact hf a ha)

/-- A reaction whose result differs on the two sides by `σ`, followed by one that gives the
same reaction for `a` and for `σ a`. -/
theorem DInv.bind_rel {σ : α → α} {Q : α → Prop} {R : β → Prop} {x : M α} {f : α → M β}
    (hx : DRel w dt dc (fun a a' => a' = σ a ∧ Q a) x x) (hσ : ∀ a, Q a → f (σ a) = f a)
    (hf : ∀ a, Q a → DInv w dt dc R (f a)) : DInv w dt dc R (x >>= f) :=
  DRel.bind hx (by rintro a _ ⟨rfl, ha⟩; rw [hσ a ha]; exact hf a ha)

theorem DInv.mono {Q R : α → Prop} {x : M α} (h : ∀ a, Q a → R a) (hx : DInv w dt dc Q x) :
    DInv w dt dc R x :=
  fun env l hl => ⟨⟨(hx env l hl).1.1, h _ (hx env l hl).1.2⟩, (hx env l hl).2⟩

theorem DInv.ite {Q : α → Prop} {c : Prop} [Decidable c] {x y : M α}
    (hx : c → DInv w dt dc Q x) (hy : ¬c → DInv w dt dc Q y) :
    DInv w dt dc Q (if c then x else y) := by
  by_cases hc : c
  · rw [ite_pos hc]
    exact hx hc
  · rw [ite_neg hc]
    exact hy hc

/-- A reaction that begins by reading the level, when what follows reads nothing that the
shift changes. -/
theorem DInv.get_bind {R : β → Prop} {f : Level → M β}
    (h : ∀ l, Inner w l → f (l.shiftStamped dt dc) = f l ∧ DInv w dt dc R (f l)) :
    DInv w dt dc R (get >>= f) :=
  DRel.get_bind fun l hl => by
    rw [(h l hl).1]
    exact (h l hl).2

/-- A value read off the level that the shift does not change. -/
theorem DInv.read {Q : α → Prop} {g : Level → α}
    (h : ∀ l, Inner w l → g (l.shiftStamped dt dc) = g l ∧ Q (g l)) :
    DInv w dt dc Q (get >>= fun l => (Pure.pure (g l) : M α)) :=
  DInv.get_bind fun l hl => by
    refine ⟨?_, DInv.pure (h l hl).2⟩
    rw [(h l hl).1]

/-- The state a step of a loop hands on, whether the loop goes on or stops. -/
def stepValue {β : Type} : ForInStep β → β
  | .done b => b
  | .yield b => b

theorem DInv.forIn {Q : β → Prop} {l : List α} {f : α → β → M (ForInStep β)} {init : β}
    (hinit : Q init)
    (h : ∀ a ∈ l, ∀ b, Q b → DInv w dt dc (fun r => Q (stepValue r)) (f a b)) :
    DInv w dt dc Q (forIn l init f) := by
  induction l generalizing init with
  | nil => exact DInv.pure hinit
  | cons a l ih =>
    rw [List.forIn_cons]
    refine DInv.bind (h a List.mem_cons_self init hinit) fun r hr => ?_
    cases r with
    | done b => exact DInv.pure hr
    | yield b => exact ih hr fun c hc => h c (List.mem_cons_of_mem _ hc)

theorem DInv.forM {l : List α} {f : α → M PUnit} (h : ∀ a ∈ l, DInv w dt dc T (f a)) :
    DInv w dt dc T (l.forM f) := by
  induction l with
  | nil => exact DInv.pure trivial
  | cons a l ih =>
    change DInv w dt dc T (f a >>= fun _ => l.forM f)
    exact DInv.bind (h a List.mem_cons_self) fun _ _ =>
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem DInv.allM {l : List α} {f : α → M Bool} (h : ∀ a ∈ l, DInv w dt dc T (f a)) :
    DInv w dt dc T (l.allM f) := by
  induction l with
  | nil => exact DInv.pure trivial
  | cons a l ih =>
    rw [List.allM]
    refine DInv.bind (h a List.mem_cons_self) fun b _ => ?_
    cases b
    · exact DInv.pure trivial
    · exact ih fun c hc => h c (List.mem_cons_of_mem _ hc)

end Combinators

/-! ### Blocks and block entities -/

section Primitives

variable {w : World} [WorldOK w] {dt dc : ℕ}

omit [WorldOK w] in
/-- The block that is read is the block of the world. -/
theorem getBlock_inv (p : Pos) : DInv w dt dc (fun b => b = w.blockAt p) (Level.getBlock p) :=
  fun _ l hl => ⟨⟨rfl, hl.blockAt p⟩, rfl, hl, l.blockEntities, rfl⟩

/-- Reading the block entity of a block that has none, and needs none, leaves the level as it
is. -/
theorem getBlockEntity_of_none (q : Pos) (env : Env) (l : Level)
    (hbe : l.blockEntities q = none) (hb : (l.blockAt q).hasBlockEntity = false) :
    Level.getBlockEntity q env l = (none, l) := by
  have h1 : Level.peekBlockEntity q env l = (none, l) := by
    change (l.blockEntities q, l) = (none, l)
    rw [hbe]
  unfold Level.getBlockEntity
  simp only [bind_apply, h1, getBlock_apply, hb, Bool.not_false, ↓reduceIte]
  rfl

/-- **Reading a block entity.** On the shifted level it is the same block entity with its time
stamp moved; it is that of a container of this class, of the kind of the block at `p`. -/
theorem getBlockEntity_rel (p : Pos) :
    DRel w dt dc (fun o o' => o' = o.map (BlockEntity.shiftStamp dt) ∧ OptKind o ∧
        o.bind beKind = kindOf (w.blockAt p))
      (Level.getBlockEntity p) (Level.getBlockEntity p) := by
  intro env l hl
  cases hb : l.blockEntities p with
  | some be =>
    have hb' : (l.shiftStamped dt dc).blockEntities p = some (BlockEntity.shiftStamp dt be) :=
      (Level.blockEntities_shiftStamped l dt dc p).trans
        (congrArg (Option.map (BlockEntity.shiftStamp dt)) hb)
    rw [Level.getBlockEntity_of_some p env l be hb, Level.getBlockEntity_of_some p env _ _ hb']
    have h1 := hl.kinds p
    have h2 := hl.cells p
    rw [hb] at h1 h2
    exact ⟨⟨rfl, h1, h2⟩, rfl, hl, l.blockEntities, rfl⟩
  | none =>
    have h2 := hl.cells p
    rw [hb] at h2
    have hbe : (w.blockAt p).hasBlockEntity = false := WorldOK.noBlockEntity p h2.symm
    have hbl : (l.blockAt p).hasBlockEntity = false := by
      rw [hl.blockAt p]
      exact hbe
    have hb' : (l.shiftStamped dt dc).blockEntities p = none :=
      (Level.blockEntities_shiftStamped l dt dc p).trans
        (congrArg (Option.map (BlockEntity.shiftStamp dt)) hb)
    rw [getBlockEntity_of_none p env l hb hbl, getBlockEntity_of_none p env _ hb' hbl]
    exact ⟨⟨rfl, rfl, h2⟩, rfl, hl, l.blockEntities, rfl⟩

omit [WorldOK w] in
/-- **Writing a block entity** of the kind of the block at `p`: on the shifted level the
block entity with its time stamp moved is written. -/
theorem setBlockEntity_rel (p : Pos) {be : BlockEntity}
    (hc : beKind be = kindOf (w.blockAt p)) (hk : kindBE be = true) :
    DRel w dt dc (fun _ _ => True) (Level.setBlockEntity p be)
      (Level.setBlockEntity p (BlockEntity.shiftStamp dt be)) := by
  intro env l hl
  refine ⟨trivial, ?_, ⟨hl.world, fun q => ?_, fun q => ?_, hl.noEntities⟩, _, rfl⟩
  · have e1 : ({ l with blockEntities := l.blockEntities.insert p be } : Level).shiftStamped dt dc =
        { l.shiftStamped dt dc with
          blockEntities := (l.blockEntities.insert p be).map (BlockEntity.shiftStamp dt) } := rfl
    have e2 : (l.blockEntities.insert p be).map (BlockEntity.shiftStamp dt) =
        (l.blockEntities.map (BlockEntity.shiftStamp dt)).insert p
          (BlockEntity.shiftStamp dt be) := map_insert _ _ _ _
    exact (congrArg (fun m => ({ l.shiftStamped dt dc with blockEntities := m } : Level))
      e2.symm).trans e1.symm
  · change ((l.blockEntities.insert p be) q).bind beKind = kindOf (w.blockAt q)
    rw [PosMap.insert_apply]
    split
    · next hq =>
      rw [hq]
      exact hc
    · exact hl.cells q
  · change OptKind ((l.blockEntities.insert p be) q)
    rw [PosMap.insert_apply]
    split
    · exact hk
    · exact hl.kinds q

/-- A reaction that reads a block entity and then does the same for a block entity and for the
block entity with its time stamp moved. -/
theorem DInv.bind_be {β : Type} {R : β → Prop} {p : Pos} {f : Option BlockEntity → M β}
    (hσ : ∀ o, f (o.map (BlockEntity.shiftStamp dt)) = f o)
    (hf : ∀ o, OptKind o → DInv w dt dc R (f o)) :
    DInv w dt dc R (Level.getBlockEntity p >>= f) :=
  DInv.bind_rel (getBlockEntity_rel p) (fun o _ => hσ o) fun o h => hf o h.1

/-- **A change of the block entity at `p`** that keeps its kind and commutes with the time
stamps. -/
theorem modifyBE_inv (p : Pos) (g : BlockEntity → BlockEntity)
    (hk : ∀ be, beKind (g be) = beKind be)
    (hσ : ∀ be, g (BlockEntity.shiftStamp dt be) = BlockEntity.shiftStamp dt (g be)) :
    DInv w dt dc T (do
      if let some be ← Level.getBlockEntity p then Level.setBlockEntity p (g be)) := by
  refine DRel.bind (getBlockEntity_rel p) ?_
  rintro o _ ⟨rfl, h1, h2⟩
  cases o with
  | none => exact DInv.pure trivial
  | some be =>
    have hkb : kindBE (g be) = true := by
      have h1' : kindBE be = true := h1
      unfold kindBE at h1' ⊢
      rw [hk]
      exact h1'
    have h := setBlockEntity_rel (w := w) (dt := dt) (dc := dc) p (be := g be)
      ((hk be).trans h2) hkb
    rw [← hσ be] at h
    exact fun env l hl => ⟨⟨rfl, trivial⟩, (h env l hl).2⟩

/-- **The record of the hopper at `p`.** On the shifted level it is the record with its time
stamp moved; if there is one, the block at `p` is a hopper. -/
theorem getHopper_rel (p : Pos) :
    DRel w dt dc (fun o o' => o' = o.map (stampH dt) ∧
        (o.isSome = true → kindOf (w.blockAt p) = some .hopper))
      (getHopper p) (getHopper p) := by
  unfold getHopper
  refine DRel.bind (getBlockEntity_rel p) ?_
  rintro o _ ⟨rfl, -, hc⟩
  cases o with
  | none => exact DRel.pure ⟨rfl, fun h => absurd h Bool.false_ne_true⟩
  | some be =>
    cases be <;> first
      | exact DRel.pure ⟨rfl, fun _ => hc.symm⟩
      | exact DRel.pure ⟨rfl, fun h => absurd h Bool.false_ne_true⟩

/-- A reaction that reads the record of a hopper and then does the same for a record and for
the record with its time stamp moved. -/
theorem DInv.bind_hopper {β : Type} {R : β → Prop} {p : Pos}
    {f : Option BlockEntities.Hopper → M β} (hσ : ∀ o, f (o.map (stampH dt)) = f o)
    (hf : ∀ o, (o.isSome = true → kindOf (w.blockAt p) = some .hopper) → DInv w dt dc R (f o)) :
    DInv w dt dc R (getHopper p >>= f) :=
  DInv.bind_rel (getHopper_rel p) (fun o _ => hσ o) hf

/-- **A change of the record of the hopper at `p`** that commutes with the time stamps. -/
theorem modifyHopper_inv (p : Pos) (f : BlockEntities.Hopper → BlockEntities.Hopper)
    (hσ : ∀ h, f (stampH dt h) = stampH dt (f h)) : DInv w dt dc T (modifyHopper p f) := by
  unfold modifyHopper
  refine DRel.bind (getHopper_rel p) ?_
  rintro o _ ⟨rfl, hk⟩
  cases o with
  | none => exact DInv.pure trivial
  | some h =>
    have hs := setBlockEntity_rel (w := w) (dt := dt) (dc := dc) p (be := .hopper (f h))
      (hk rfl).symm rfl
    have e : BlockEntity.shiftStamp dt (.hopper (f h)) = .hopper (f (stampH dt h)) := by
      rw [hσ]
      rfl
    rw [e] at hs
    exact fun env l hl => ⟨⟨rfl, trivial⟩, (hs env l hl).2⟩

/-! ### The comparators around: there are none -/

omit [WorldOK w] in
theorem isRedstoneConductorAt_inv (p : Pos) :
    DInv w dt dc T (Level.isRedstoneConductorAt p) :=
  DInv.read fun l _ => ⟨isRedstoneConductor_shiftStamped l dt dc p, trivial⟩

theorem updateNeighbourForOutputSignal_inv (p : Pos) (block : BlockId) :
    DInv w dt dc T (Level.updateNeighbourForOutputSignal p block) := by
  unfold Level.updateNeighbourForOutputSignal Level.Core.updateNeighbourForOutputSignal
  refine DInv.forM fun d _ => ?_
  dsimp only
  refine DInv.bind (getBlock_inv _) fun s hs => ?_
  have h1 : s.is .comparator = false := by
    rw [hs]
    exact WorldOK.comparator _
  refine DInv.ite (fun h => absurd (h1.symm.trans h) Bool.false_ne_true) fun _ => ?_
  refine DInv.bind (isRedstoneConductorAt_inv _) fun conducts _ => ?_
  refine DInv.ite (fun _ => ?_) fun _ => DInv.pure trivial
  refine DInv.bind (getBlock_inv _) fun s' hs' => ?_
  have h2 : s'.is .comparator = false := by
    rw [hs']
    exact WorldOK.comparator _
  exact DInv.ite (fun h => absurd (h2.symm.trans h) Bool.false_ne_true) fun _ => DInv.pure trivial

theorem blockEntityChanged_inv (p : Pos) : DInv w dt dc T (blockEntityChanged p) := by
  unfold blockEntityChanged
  refine DInv.bind (getBlock_inv p) fun state _ =>
    DInv.ite (fun _ => ?_) fun _ => DInv.pure trivial
  exact updateNeighbourForOutputSignal_inv p state.id

end Primitives

/-- Proves that a reaction commutes with the shift from the same fact about its parts: the
lemmas given in brackets and the hypotheses. A read of a block entity or of the record of a
hopper is passed if what follows does not look at the time stamp; a branch for a block entity
or a container that a level of this class does not have is closed by the hypothesis that
says so. -/
syntax "dinv" (" [" term,* "]")? : tactic

/-- `dinv` with one more step, which is tried before a read of the record of a hopper is split
into the read and what follows. -/
syntax "dinv_core " tactic " [" term,* "]" : tactic

macro_rules
  | `(tactic| dinv) => `(tactic| dinv_core fail [])
  | `(tactic| dinv [$ls,*]) => `(tactic| dinv_core fail [$ls,*])
  | `(tactic| dinv_core $extra [$ls,*]) => do
    let alts ← ls.getElems.mapM fun l => `(tacticSeq| with_reducible exact $l)
    let alts' ← ls.getElems.mapM fun l =>
      `(tacticSeq| with_reducible exact DInv.mono (fun _ _ => trivial) $l)
    `(tactic| repeat' first
      | exact absurd (by assumption) Bool.false_ne_true
      | exact absurd (by assumption) List.not_mem_nil
      | with_reducible assumption
      | with_reducible exact trivial
      | ((with_reducible apply DInv.pure); first | exact trivial | exact rfl | assumption)
      $[| $alts]*
      | ((with_reducible apply DInv.bind_be) <;>
          [(intro o; rcases o with _ | be <;> [rfl; (cases be <;> rfl)]); intro _ _])
      | ((with_reducible apply DInv.bind_hopper) <;> [(intro o; cases o <;> rfl); intro _ _])
      | ($extra:tactic)
      | (with_reducible apply DInv.forIn (Q := T) trivial; intro _ _ _ _)
      | (with_reducible apply DInv.forM; intro _ _)
      | (with_reducible apply DInv.allM; intro _ _)
      | (with_reducible apply DInv.bind; rotate_left; intro _ _; rotate_right)
      | (with_reducible apply DInv.ite <;> intro _)
      $[| $alts']*
      | dsimp only
      | split)

/-- Runs the tactic for the two forms of a container that a hopper is given; the other two are
excluded by the hypothesis `hc`. -/
macro "on_refs " c:ident hc:ident " => " t:tacticSeq : tactic =>
  `(tactic| cases $c:ident with
    | composter _ _ => exact absurd $hc Bool.false_ne_true
    | entity _ => exact absurd $hc Bool.false_ne_true
    | single _ => ($t)
    | double _ _ => ($t))

/-! ### The operations of a container -/

section Containers

variable {w : World} [WorldOK w] {dt dc : ℕ}

omit [WorldOK w] in
theorem getItems_inv (p : Pos) : DInv w dt dc T (getItems p) :=
  DInv.read fun l _ => ⟨by rw [bind_items_shiftStamped], trivial⟩

theorem setItems_inv (p : Pos) (inv : Inventory) : DInv w dt dc T (setItems p inv) :=
  modifyBE_inv p (withItems inv) (beKind_withItems inv) (withItems_shiftStamp dt inv)

theorem blockEntitySetChanged_inv (p : Pos) : DInv w dt dc T (blockEntitySetChanged p) := by
  unfold blockEntitySetChanged
  dinv [blockEntityChanged_inv _]

variable {c : ContainerRef} (hc : refOK c = true)

include hc

omit [WorldOK w] in
theorem size_inv : DInv w dt dc T c.size := by
  cases c with
  | single p => exact DInv.read fun l _ => ⟨by rw [items_shiftStamped], trivial⟩
  | double p q => exact DInv.read fun l _ => ⟨by rw [items_shiftStamped], trivial⟩
  | composter p s => exact absurd hc Bool.false_ne_true
  | entity i => exact absurd hc Bool.false_ne_true

omit [WorldOK w] in
theorem isEmpty_inv : DInv w dt dc T c.isEmpty := by
  cases c with
  | single p => exact DInv.read fun l _ => ⟨by rw [items_shiftStamped], trivial⟩
  | double p q => exact DInv.read fun l _ => ⟨by rw [items_shiftStamped], trivial⟩
  | composter p s => exact absurd hc Bool.false_ne_true
  | entity i => exact absurd hc Bool.false_ne_true

omit [WorldOK w] in
theorem locate_inv (slot : ℕ) : DInv w dt dc T (c.locate slot) := by
  cases c with
  | single p => exact DInv.pure trivial
  | double p q => exact DInv.bind (getItems_inv p) fun _ _ => DInv.pure trivial
  | composter p s => exact absurd hc Bool.false_ne_true
  | entity i => exact absurd hc Bool.false_ne_true

omit [WorldOK w] in
theorem getItem_inv (slot : ℕ) : DInv w dt dc T (c.getItem slot) := by
  on_refs c hc =>
    unfold ContainerRef.getItem
    dinv [locate_inv hc _, getItems_inv _]

theorem setChanged_inv : DInv w dt dc T c.setChanged := by
  cases c with
  | single p => exact blockEntitySetChanged_inv p
  | double p q => exact DInv.bind (blockEntityChanged_inv p) fun _ _ => blockEntityChanged_inv q
  | composter p s => exact absurd hc Bool.false_ne_true
  | entity i => exact absurd hc Bool.false_ne_true

theorem isWorldly_inv : DInv w dt dc T c.isWorldly := by
  on_refs c hc =>
    unfold ContainerRef.isWorldly
    dinv

theorem slotsForFace_inv (d : Direction) : DInv w dt dc T (c.slotsForFace d) := by
  on_refs c hc =>
    unfold ContainerRef.slotsForFace
    dinv

theorem slots_inv (d : Direction) : DInv w dt dc T (c.slots d) := by
  unfold ContainerRef.slots
  dinv [isWorldly_inv hc, slotsForFace_inv hc d, size_inv hc]

theorem canPlaceItem_inv (slot : ℕ) (s : ItemStack) : DInv w dt dc T (c.canPlaceItem slot s) := by
  on_refs c hc =>
    unfold ContainerRef.canPlaceItem
    dinv

theorem canPlaceItemThroughFace_inv (slot : ℕ) (s : ItemStack) (d : Option Direction) :
    DInv w dt dc T (c.canPlaceItemThroughFace slot s d) := by
  on_refs c hc =>
    unfold ContainerRef.canPlaceItemThroughFace
    dinv [canPlaceItem_inv hc _ _]

theorem canPlaceItemInContainer_inv (s : ItemStack) (slot : ℕ) (d : Option Direction) :
    DInv w dt dc T (c.canPlaceItemInContainer s slot d) := by
  unfold ContainerRef.canPlaceItemInContainer
  dinv [canPlaceItem_inv hc _ _, isWorldly_inv hc, canPlaceItemThroughFace_inv hc _ _ _]

theorem canTakeItem_inv (into : Inventory) (s : ItemStack) :
    DInv w dt dc T (c.canTakeItem into s) := by
  on_refs c hc =>
    unfold ContainerRef.canTakeItem
    dinv

theorem canTakeItemThroughFace_inv (slot : ℕ) (s : ItemStack) (d : Direction) :
    DInv w dt dc T (c.canTakeItemThroughFace slot s d) := by
  on_refs c hc =>
    unfold ContainerRef.canTakeItemThroughFace
    dinv

theorem canTakeItemFromContainer_inv (into : Inventory) (s : ItemStack) (slot : ℕ)
    (d : Direction) : DInv w dt dc T (c.canTakeItemFromContainer into s slot d) := by
  unfold ContainerRef.canTakeItemFromContainer
  dinv [canTakeItem_inv hc _ _, isWorldly_inv hc, canTakeItemThroughFace_inv hc _ _ _]

theorem removeItem_inv (slot : ℕ) : DInv w dt dc T (c.removeItem slot) := by
  on_refs c hc =>
    unfold ContainerRef.removeItem
    dinv [locate_inv hc _, getItems_inv _, setItems_inv _ _, blockEntitySetChanged_inv _]

theorem setItem_inv (slot : ℕ) (s : ItemStack) : DInv w dt dc T (c.setItem slot s) := by
  on_refs c hc =>
    unfold ContainerRef.setItem
    dinv [locate_inv hc _, getItems_inv _, setItems_inv _ _, blockEntitySetChanged_inv _,
      furnace_dead (by assumption) (by assumption)]

theorem restoreItem_inv (slot : ℕ) (s : ItemStack) : DInv w dt dc T (c.restoreItem slot s) := by
  on_refs c hc =>
    unfold ContainerRef.restoreItem
    dinv [locate_inv hc _, getItems_inv _, setItems_inv _ _, blockEntitySetChanged_inv _]

end Containers

/-! ### Finding containers -/

section Finding

variable {w : World} [WorldOK w] {dt dc : ℕ}

theorem getBlockContainer_inv (p : Pos) : DInv w dt dc OptRef (getBlockContainer p) := by
  unfold getBlockContainer
  refine DInv.bind (getBlock_inv p) fun state hstate => ?_
  split
  · exact absurd ((WorldOK.composter (w := w) p).symm.trans (by rw [← hstate]; rfl))
      Bool.false_ne_true
  · refine DInv.ite (fun _ => DInv.pure rfl) fun _ => ?_
    refine DInv.bind_be (fun o => ?_) fun o _ => ?_
    · rcases o with _ | be <;> [rfl; (cases be <;> rfl)]
    · cases o with
      | none => exact DInv.pure rfl
      | some be =>
        refine DInv.ite (fun _ => DInv.pure rfl) fun _ =>
          DInv.ite (fun _ => ?_) fun _ => DInv.pure rfl
        exact DInv.read fun l _ => ⟨combine_shiftStamped l dt dc state p, combine_refOK _ _ _ _⟩

omit [WorldOK w] in
theorem getEntityContainer_inv (p : Pos) : DInv w dt dc OptRef (getEntityContainer p) := by
  intro env l hl
  rw [Level.getEntityContainer_of_empty p env l hl.noEntities,
    Level.getEntityContainer_of_empty p env _
      (show (l.shiftStamped dt dc).entities = [] from hl.noEntities)]
  exact ⟨⟨rfl, rfl⟩, rfl, hl, l.blockEntities, rfl⟩

theorem getContainerAt_inv (p : Pos) : DInv w dt dc OptRef (getContainerAt p) := by
  unfold getContainerAt
  refine DInv.bind (getBlockContainer_inv p) fun o ho => ?_
  cases o with
  | some c => exact DInv.pure ho
  | none => exact getEntityContainer_inv p

theorem asHopper_inv (c : ContainerRef) : DInv w dt dc T (asHopper c) := by
  unfold asHopper
  dinv

end Finding

/-! ### Moving an item into a container -/

/-- The comparison of two time stamps has the same outcome when both are moved on. -/
theorem any_stamp (dt : ℕ) (h : BlockEntities.Hopper) (o : Option BlockEntities.Hopper) :
    Option.any (fun x => decide ((stampH dt h).tickedGameTime ≥ x))
        (Option.map (fun x => x.tickedGameTime) (Option.map (stampH dt) o)) =
      Option.any (fun x => decide (h.tickedGameTime ≥ x))
        (Option.map (fun x => x.tickedGameTime) o) := by
  cases o with
  | none => rfl
  | some h2 => simp [stampH]

/-- The step of `Container.tryMoveInItem` that looks at the time stamps. The hopper that
received an item while it was empty gets its cooldown: eight ticks, or seven if it was ticked
no earlier than the hopper `fh` the item comes from. The record of the receiver is read
(`getHopper_rel`), then that of the sender; on the shifted level both stamps are `dt` later, so
the comparison has the same outcome and what follows is the same reaction on both sides. -/
macro "cooldown_tac " fh:ident : tactic => `(tactic|
  (refine DRel.bind (getHopper_rel _) ?_; rintro o o2 ⟨e, -⟩; subst e;
   rcases o with _ | h <;>
    [refine DInv.of_eq rfl ?_;
     (refine DRel.ite' Iff.rfl (fun _ => ?_) (fun _ => ?_) <;>
      [(rcases $fh:ident with _ | f <;>
        [refine DInv.of_eq (by simp only [pure_bind, Option.any_none]) ?_;
         (refine DRel.bind (getHopper_rel _) ?_; rintro o' o3 ⟨e', -⟩; subst e';
          refine DInv.of_eq (by simp only [pure_bind, any_stamp]) ?_)]);
       refine DInv.of_eq rfl ?_])]))

section Moving

variable {w : World} [WorldOK w] {dt dc : ℕ}

set_option maxHeartbeats 4000000 in
-- The function is long, and the two forms of a container are followed separately.
/-- **Putting a stack into a slot.** The one place in `Component.Container` that compares time
stamps (`cooldown_tac`). -/
theorem tryMoveInItem_inv (fromHopper : Option Pos) {c : ContainerRef} (hc : refOK c = true)
    (stack : ItemStack) (slot : ℕ) (direction : Option Direction) :
    DInv w dt dc T (tryMoveInItem fromHopper c stack slot direction) := by
  unfold tryMoveInItem
  on_refs c hc =>
    dinv_core (cooldown_tac fromHopper) [getItem_inv hc _, canPlaceItemInContainer_inv hc _ _ _,
      isEmpty_inv hc, setItem_inv hc _ _, locate_inv hc _, getItems_inv _, setItems_inv _ _,
      asHopper_inv _, modifyHopper_inv _ _ (fun _ => by with_unfolding_all rfl),
      setChanged_inv hc]

theorem addItem_inv (fromHopper : Option Pos) {c : ContainerRef} (hc : refOK c = true)
    (stack : ItemStack) (direction : Option Direction) :
    DInv w dt dc T (addItem fromHopper c stack direction) := by
  unfold addItem
  dinv [isWorldly_inv hc, slotsForFace_inv hc _, size_inv hc,
    tryMoveInItem_inv fromHopper hc _ _ _]

end Moving

end ShiftInvariant.Stamped

end Redstone
