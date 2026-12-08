import RedstoneProps.HopperOnCooldownOnlyCountsDown
import RedstoneProps.QuiescentLevelStaysForever.Axioms
import RedstoneProps.QuiescentLevelStaysForever.Build
import RedstoneProps.QuiescentLevelStaysForever

/-!
# Levels at rest with ticking block entities that do nothing

`Level.Quiescent` asks that the level has no ticking block entity, so a level with a hopper is
never quiescent: the hopper is ticked in every game tick and records the game time. This file
has the notion of rest for such levels.

A level is `Level.QuiescentBE` (decidable, so a checkpoint is shown to be by evaluation) when
nothing in it is waiting to happen, as for `Level.Quiescent`, except that it may have ticking
block entities, each of which is a **hopper with nothing to do** (`Level.hopperRests`):

* a *locked* hopper (its block state has `enabled = false`), whatever it holds and whatever is
  around it; or
* an enabled hopper that has **nothing to push** and **nothing to pull**. Nothing to push: it
  is empty, or the block it faces is no container, or the container it faces is full (every
  slot holds a full stack). Nothing to pull: it is full, or the block above it is no container
  (and the level has no entity, so no item lies on it), or the container above it is empty.

Block entities that are not ticked are allowed as they are: a comparator, a chest, a dropper,
a sign. A comparator "at rest" needs nothing here; what keeps it at rest is that no neighbour
update and no scheduled tick is pending, which `QuiescentBE` asks for.

**The theorem** (`Rules.step_of_quiescentBE`, `Rules.steps_of_quiescentBE`): under the rules
of the game a game tick of such a level moves the clocks, counts the cooldowns of the hoppers
down to zero and writes the game time into them, and does nothing else (`Level.tickLocked`),
and the level is `QuiescentBE` again; so it stays as it is **for ever**. The blocks, the slots
of every container and the flag `overflow` never change (`Rules.blockAt_steps_of_quiescentBE`,
`Rules.containerItems_steps_of_quiescentBE`, `Rules.itemCount_steps_of_quiescentBE`,
`Rules.overflow_steps_of_quiescentBE`). Unlike `Rules.steps_of_quiescent` this is a theorem
about `Redstone.rules`, not about any rules: it rests on what the hopper does.

`Level.Quiescent` and `Level.HoppersLocked`
(`formal/RedstoneProps/RedstoneProps/HopperOnCooldownOnlyCountsDown.lean`, the case of locked
hoppers, on whose proof this one is built) are special cases (`Level.Quiescent.quiescentBE`,
`Level.HoppersLocked.quiescentBE`).

## How it is proved

Whether a hopper has something to do is read off the blocks and the *slots* of the block
entities; the cooldowns and time stamps of the hoppers, which a game tick does change, are
not looked at. `Level.restView` is the level reduced to what the test reads (the blocks, and
the block entities with every hopper's cooldown and time stamp set to zero), and the test is a
function of that view, so it gives the same answer before and after the tick of any hopper.
The lemmas `getContainerAt_eq`, `isFullContainer_eq`, `ejectItems_of_rests`,
`suckInItems_of_rests` and `tryMoveItems_of_rests` then follow the code of the hopper
(`Redstone.Component.Hopper`) on an arbitrary level whose view passes the test.

## What is left out

* **Containers the test does not read.** A container counts as full or empty here only if it
  is a single block entity that is not a `WorldlyContainer`, or a double chest: hopper, chest,
  trapped chest, barrel, dropper, dispenser, crafter, chiseled bookshelf, shelf, jukebox,
  decorated pot. A hopper that faces or sits under a furnace, a brewing stand, a shulker box
  or a composter is not accepted (their slots depend on the face, and what they take on the
  item), nor one next to a minecart with a chest (an entity). For those only bounded runs can
  be stated.
* **A hopper that cannot push for another reason**: the container it faces has room, but not
  for the items the hopper holds (a slot of another item that is not full). The game tries
  and fails in every game tick; the test here says "full" only when every slot is.
* **Other ticking block entities** at rest: a furnace that is not burning, a brewing stand
  without a recipe, a sculk sensor that hears nothing, a moving piston (never at rest). A level
  with one of them among its tickers is not `QuiescentBE`.
* **A block that needs a block entity and has none** next to a hopper (the game would create
  it on the first look): such a level is not accepted (`Level.beReady`).
-/

namespace Redstone

open Component Component.Container Component.Hopper

/-! ### The monad of reactions, applied -/

namespace QuiescentBE

theorem bind_apply {α β : Type} (x : M α) (f : α → M β) (env : Env) (l : Level) :
    (x >>= f) env l = f (x env l).1 env (x env l).2 := rfl

theorem pure_apply {α : Type} (a : α) (env : Env) (l : Level) : (pure a : M α) env l = (a, l) :=
  rfl

theorem modify_apply (g : Level → Level) (env : Env) (l : Level) :
    (modify g : M Unit) env l = ((), g l) := rfl

theorem get_apply (env : Env) (l : Level) : (get : M Level) env l = (l, l) := rfl

theorem getBlock_apply (p : Pos) (env : Env) (l : Level) :
    Level.getBlock p env l = (l.blockAt p, l) := rfl

theorem behaviour_apply (b : Block) (env : Env) (l : Level) :
    Level.behaviour b env l = (env.block b, l) := rfl

theorem liftM_apply {α : Type} (x : StateM Level α) (env : Env) (l : Level) :
    (liftM x : M α) env l = x l := rfl

/-- A loop whose body, from the state `b`, goes on with the state `b` and leaves the level as
it is, ends in the state `b` with the level as it is. -/
theorem forIn_const {α β : Type} (xs : List α) (b : β) (f : α → β → M (ForInStep β)) (env : Env)
    (l : Level) (h : ∀ x ∈ xs, f x b env l = (ForInStep.yield b, l)) :
    forIn xs b f env l = (b, l) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, bind_apply, h x List.mem_cons_self]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- `allM` of a test that only reads the level is `all` of what it reads. -/
theorem allM_eq_all {α : Type} (xs : List α) (f : α → M Bool) (g : α → Bool) (env : Env)
    (l : Level) (h : ∀ x ∈ xs, f x env l = (g x, l)) : xs.allM f env l = (xs.all g, l) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.allM, bind_apply, h x List.mem_cons_self, List.all_cons]
    cases g x
    · rfl
    · exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- Both branches of a choice give the same result. -/
theorem ite_apply_eq {α : Type} (c : Prop) [Decidable c] (x y : M α) (env : Env) (l : Level)
    (r : α × Level) (hx : x env l = r) (hy : y env l = r) : (if c then x else y) env l = r := by
  split <;> assumption

end QuiescentBE

open QuiescentBE

/-! ### What the test reads -/

namespace BlockEntity

/-- The block entity as the test for rest sees it: a hopper with its cooldown and its time
stamp set to zero, any other block entity as it is. -/
def restForm : BlockEntity → BlockEntity
  | .hopper h => .hopper { h with cooldownTime := 0, tickedGameTime := 0 }
  | be => be

theorem restForm_stampHopper (time : ℕ) (be : BlockEntity) :
    restForm (Level.stampHopper time be) = restForm be := by
  cases be <;> rfl

theorem items_restForm (be : BlockEntity) : items? (restForm be) = items? be := by
  cases be <;> rfl

theorem counted_restForm (be : BlockEntity) :
    (counted? (restForm be)).isSome = (counted? be).isSome := by
  cases be <;> rfl

/-- The block entity is a `WorldlyContainer`: a shulker box, a furnace or a brewing stand
(`ContainerRef.isWorldly`). -/
def worldly : BlockEntity → Bool
  | .shulkerBox _ | .furnace _ | .blastFurnace _ | .smoker _ | .brewingStand _ => true
  | _ => false

theorem worldly_restForm (be : BlockEntity) : worldly (restForm be) = worldly be := by
  cases be <;> rfl

/-- A block entity that the view shows as a hopper is a hopper with the same slots. -/
theorem eq_hopper_of_restForm {be : BlockEntity} {h' : BlockEntities.Hopper}
    (e : restForm be = .hopper h') : ∃ h, be = .hopper h ∧ h.items = h'.items := by
  cases be with
  | hopper h =>
    refine ⟨h, rfl, ?_⟩
    have := BlockEntity.hopper.inj e
    rw [← this]
  | _ => simp [restForm] at e

end BlockEntity

namespace Level

/-- The level as the test for rest sees it: the blocks, and the block entities with the
cooldown and the time stamp of every hopper set to zero (`BlockEntity.restForm`). Every other
field is that of the empty level. -/
def restView (l : Level) : Level :=
  { Level.empty with
    world := l.world
    blockEntities := l.blockEntities.map BlockEntity.restForm }

@[simp]
theorem blockAt_restView (l : Level) : l.restView.blockAt = l.blockAt := rfl

@[simp]
theorem blockEntities_restView (l : Level) (q : Pos) :
    l.restView.blockEntities q = (l.blockEntities q).map BlockEntity.restForm :=
  PosMap.map_apply _ _ _

/-- Two levels with the same blocks whose block entities differ only in what the view hides
have the same view. -/
theorem restView_congr {l l' : Level} (hw : l'.world = l.world)
    (hb : ∀ q, (l'.blockEntities q).map BlockEntity.restForm =
      (l.blockEntities q).map BlockEntity.restForm) : l'.restView = l.restView := by
  have : l'.blockEntities.map BlockEntity.restForm = l.blockEntities.map BlockEntity.restForm := by
    ext q
    rw [PosMap.map_apply, PosMap.map_apply, hb]
  unfold restView
  rw [hw, this]

/-- The block entity at `q` is there if the block at `q` has one: reading it does not create
it. -/
def beReady (v : Level) (q : Pos) : Bool :=
  !(v.blockAt q).hasBlockEntity || (v.blockEntities q).isSome

/-- `HopperBlockEntity.getBlockContainer` for a block that is not a composter and whose block
entity is there if it has one, as a function of the level. -/
def blockContainer (v : Level) (q : Pos) : Option ContainerRef :=
  if !(v.blockAt q).hasBlockEntity then none
  else
    match v.blockEntities q with
    | none => none
    | some be =>
      if (items? be).isNone then none
      else if (chestState? (v.blockAt q)).isSome && (counted? be).isSome then
        combine v (v.blockAt q) q true
      else some (.single q)

/-- The container is one whose slots the test reads: a single block entity that is not a
`WorldlyContainer`, or a double chest. -/
def plainRef (v : Level) : ContainerRef → Bool
  | .single q =>
    match v.blockEntities q with
    | some be => !be.worldly
    | none => false
  | .double _ _ => true
  | _ => false

/-- The slots of the block entity at `q`; none if it is not a container (`Container.getItems`). -/
def itemsAt (v : Level) (q : Pos) : Inventory := ((v.blockEntities q).bind items?).getD []

/-- `ContainerRef.getItem` of a single block entity or a double chest, as a function of the
level. -/
def itemAt (v : Level) : ContainerRef → ℕ → ItemStack
  | .single q, slot => (itemsAt v q).getItem slot
  | .double q q', slot =>
    if slot ≥ (itemsAt v q).length then (itemsAt v q').getItem (slot - (itemsAt v q).length)
    else (itemsAt v q).getItem slot
  | _, _ => .empty

/-- `HopperBlockEntity.isFullContainer`: every slot of the container holds a full stack. -/
def fullRef (v : Level) (c : ContainerRef) : Bool :=
  (List.range (c.items v).length).all fun slot =>
    !(itemAt v c slot).isEmpty && decide ((itemAt v c slot).count ≥ (itemAt v c slot).maxStackSize)

/-- Every slot of the container is empty. -/
def emptyRef (v : Level) (c : ContainerRef) : Bool :=
  (List.range (c.items v).length).all fun slot => (itemAt v c slot).isEmpty

/-- The block at `q` gives a hopper nothing to do: it is no composter, its block entity is
there if it has one, and it is no container, or a container the test reads that passes
`ok`. -/
def nothingAt (v : Level) (q : Pos) (ok : Level → ContainerRef → Bool) : Bool :=
  !(v.blockAt q).is .composter && beReady v q &&
    match blockContainer v q with
    | none => true
    | some c => plainRef v c && ok v c

/-- The hopper at `p`, with the slots `items`, has nothing to push: it is empty, or the block
it faces is no container, or a full one. -/
def pushRests (v : Level) (s : Blocks.Hopper) (p : Pos) (items : Inventory) : Bool :=
  items.isEmpty || nothingAt v (p.step s.facing.toDirection) fullRef

/-- The hopper at `p`, with the slots `items`, has nothing to pull: it is full, or the block
above it is no container, or an empty one. -/
def pullRests (v : Level) (p : Pos) (items : Inventory) : Bool :=
  inventoryFull items || nothingAt v (p.step .up) emptyRef

/-- There is a hopper with nothing to do at `p`, in a level seen through `restView`: the block
is a hopper with its block entity, and it is locked, or has nothing to push and nothing to
pull. -/
def hopperRestsIn (v : Level) (p : Pos) : Bool :=
  match v.blockAt p, v.blockEntities p with
  | .hopper s, some (.hopper h) => !s.enabled || (pushRests v s p h.items && pullRests v p h.items)
  | _, _ => false

/-- There is a hopper with nothing to do at `p`: a locked hopper, or one that has nothing to
push (it is empty, or faces no container, or a full one) and nothing to pull (it is full, or
has no container above it, or an empty one). The cooldown and the time stamp of the hopper are
not looked at. -/
def hopperRests (l : Level) (p : Pos) : Bool := hopperRestsIn l.restView p

/-- Nothing in the level is waiting to happen, and its ticking block entities are hoppers with
nothing to do. See `QuiescentBE`. -/
def quiescentBE (l : Level) : Bool :=
  decide (l.ticks = []) && decide (l.ticksToRun = []) && decide (l.fluidTicks = []) &&
  decide (l.fluidTicksToRun = []) && decide (l.blockEvents = []) && l.entities.isEmpty &&
  decide (l.pendingBlockEntityTickers = []) && decide (l.handlingTick = false) &&
  decide (l.tickingBlockEntities = false) && decide (l.randomTickSpeed = 0) &&
  decide (l.updateStack = []) && decide (l.lightWorld = l.world) &&
  l.blockEntityTickers.all l.hopperRests

/-- The level is at rest between two game ticks but for its hoppers, and they have nothing to
do: no scheduled block or fluid tick, no block event, no entity, no pending neighbour update,
no random ticks, the light engine has seen the blocks as they are, and every ticking block
entity is a hopper that is locked, or has nothing to push and nothing to pull
(`Level.hopperRests`). This is `Level.Quiescent` with idle hoppers allowed. -/
def QuiescentBE (l : Level) : Prop := l.quiescentBE = true

instance (l : Level) : Decidable l.QuiescentBE := inferInstanceAs (Decidable (_ = true))

/-! ### The view does not change when a hopper is ticked -/

theorem restView_tickLockedHopper (l : Level) (p : Pos) :
    (l.tickLockedHopper p).restView = l.restView := by
  refine restView_congr rfl fun q => ?_
  change (stampHoppers l.gameTime l.blockEntities [p] q).map _ = _
  rw [stampHoppers_singleton]
  split
  · cases l.blockEntities q with
    | none => rfl
    | some be => exact congrArg some (BlockEntity.restForm_stampHopper _ be)
  · rfl

theorem map_restForm_stampHoppers (time : ℕ) (m : PosMap BlockEntity) (ps : List Pos) (q : Pos) :
    (stampHoppers time m ps q).map BlockEntity.restForm = (m q).map BlockEntity.restForm := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
    rw [stampHoppers_cons, ih, stampHoppers_singleton]
    split
    · cases m q with
      | none => rfl
      | some be => exact congrArg some (BlockEntity.restForm_stampHopper _ be)
    · rfl

theorem restView_tickLocked (l : Level) : l.tickLocked.restView = l.restView :=
  restView_congr rfl fun q => map_restForm_stampHoppers _ _ _ q

/-- Writing a hopper with the same slots where a hopper is leaves the view as it is. -/
theorem restView_insert_hopper (l : Level) (p : Pos) (h h' : BlockEntities.Hopper)
    (hbe : l.blockEntities p = some (.hopper h)) (hi : h'.items = h.items) :
    ({ l with blockEntities := l.blockEntities.insert p (.hopper h') } : Level).restView =
      l.restView := by
  refine restView_congr rfl fun q => ?_
  change ((l.blockEntities.insert p (.hopper h')) q).map _ = _
  rw [PosMap.insert_apply]
  split
  · next hq =>
    rw [hq, hbe]
    change some (BlockEntity.hopper _) = some (BlockEntity.hopper _)
    rw [hi]
  · rfl

/-- A level whose hoppers have nothing to do is one after the game tick. -/
theorem QuiescentBE.tickLocked {l : Level} (h : l.QuiescentBE) : l.tickLocked.QuiescentBE := by
  simp only [QuiescentBE, quiescentBE, Bool.and_eq_true, decide_eq_true_eq,
    List.isEmpty_iff, List.all_eq_true, and_assoc] at h ⊢
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩ := h
  refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, fun p hp => ?_⟩
  rw [hopperRests, restView_tickLocked]
  exact h₁₃ p hp

/-- A quiescent level is one whose hoppers have nothing to do: it has none. -/
theorem Quiescent.quiescentBE {l : Level} (h : l.Quiescent) : l.QuiescentBE := by
  simp only [Quiescent, quiescent, QuiescentBE, Level.quiescentBE, Bool.and_eq_true,
    decide_eq_true_eq, List.isEmpty_iff, List.all_eq_true, and_assoc] at h ⊢
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := h
  refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₈, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, fun p hp => ?_⟩
  rw [h₇] at hp
  cases hp

/-- A locked hopper has nothing to do. -/
theorem hopperRests_of_lockedHopperAt {l : Level} {p : Pos} (h : l.lockedHopperAt p = true) :
    l.hopperRests p = true := by
  simp only [lockedHopperAt, Bool.and_eq_true] at h
  obtain ⟨hb, he⟩ := h
  split at hb
  · next s hblock =>
    unfold isHopperEntity at he
    split at he
    · next d hbe =>
      have hv : l.restView.blockEntities p =
          some (.hopper { d with cooldownTime := 0, tickedGameTime := 0 }) := by
        rw [blockEntities_restView, hbe]
        rfl
      have hblock' : l.restView.blockAt p = .hopper s := hblock
      simp only [hopperRests, hopperRestsIn, hblock', hv, hb, Bool.true_or]
    · exact absurd he (by simp)
  · exact absurd hb (by simp)

/-- A level whose hoppers are locked is one whose hoppers have nothing to do. -/
theorem HoppersLocked.quiescentBE {l : Level} (h : l.HoppersLocked) : l.QuiescentBE := by
  simp only [HoppersLocked, hoppersLocked, QuiescentBE, Level.quiescentBE, Bool.and_eq_true,
    decide_eq_true_eq, List.isEmpty_iff, List.all_eq_true, and_assoc] at h ⊢
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂,
    fun p hp => hopperRests_of_lockedHopperAt (h₁₃ p hp)⟩

/-- The number of items in a block entity, if it is a hopper, and `none` if it is not
(`Level.itemCount`). -/
def hopperCount : Option BlockEntity → Option ℕ
  | some (.hopper d) => some (d.items.map (·.count)).sum
  | _ => none

theorem itemCount_eq_hopperCount (l : Level) (p : Pos) :
    l.itemCount p = hopperCount (l.blockEntities p) := by
  unfold itemCount hopperCount
  cases l.blockEntities p with
  | none => rfl
  | some be => cases be <;> rfl

theorem hopperCount_stampHoppers (time : ℕ) (m : PosMap BlockEntity) (ps : List Pos) (q : Pos) :
    hopperCount (stampHoppers time m ps q) = hopperCount (m q) := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
    rw [stampHoppers_cons, ih, stampHoppers_singleton]
    split
    · cases m q with
      | none => rfl
      | some be => cases be <;> rfl
    · rfl

/-- Ticking the hoppers without moving anything leaves the number of items in each as it
was. -/
@[simp]
theorem itemCount_tickLocked (l : Level) (p : Pos) : l.tickLocked.itemCount p = l.itemCount p := by
  rw [itemCount_eq_hopperCount, itemCount_eq_hopperCount]
  exact hopperCount_stampHoppers _ _ _ p

/-! ### What the test reads is what the game reads -/

theorem blockContainer_restView (l : Level) (q : Pos) :
    blockContainer l.restView q = blockContainer l q := by
  unfold blockContainer
  rw [blockAt_restView, blockEntities_restView]
  cases l.blockEntities q with
  | none => rfl
  | some be =>
    have hc : ∀ (t : Bool) (r : Pos), hasChestEntity l.restView t r = hasChestEntity l t r := by
      intro t r
      unfold hasChestEntity
      rw [blockEntities_restView]
      cases l.blockEntities r with
      | none => rfl
      | some be' => cases be' <;> rfl
    simp only [Option.map_some, BlockEntity.items_restForm, BlockEntity.counted_restForm,
      combine, blockAt_restView, hc, Bool.not_true, Bool.false_and]

theorem beReady_restView (l : Level) (q : Pos) : beReady l.restView q = beReady l q := by
  unfold beReady
  rw [blockAt_restView, blockEntities_restView]
  cases l.blockEntities q <;> rfl

theorem itemsAt_restView (l : Level) (q : Pos) : itemsAt l.restView q = itemsAt l q := by
  unfold itemsAt
  rw [blockEntities_restView]
  cases l.blockEntities q with
  | none => rfl
  | some be => exact congrArg (fun o => Option.getD o []) (BlockEntity.items_restForm be)

theorem itemAt_restView (l : Level) (c : ContainerRef) (slot : ℕ) :
    itemAt l.restView c slot = itemAt l c slot := by
  cases c <;> simp only [itemAt, itemsAt_restView]

theorem items_restView (l : Level) (c : ContainerRef) : c.items l.restView = c.items l := by
  have h : (fun p => ((l.restView.blockEntities p).bind items?).getD []) =
      fun p => ((l.blockEntities p).bind items?).getD [] :=
    funext fun q => itemsAt_restView l q
  unfold ContainerRef.items
  rw [h]

theorem plainRef_restView (l : Level) (c : ContainerRef) :
    plainRef l.restView c = plainRef l c := by
  cases c with
  | single q =>
    simp only [plainRef, blockEntities_restView]
    cases l.blockEntities q with
    | none => rfl
    | some be => exact congrArg not (BlockEntity.worldly_restForm be)
  | _ => rfl

theorem fullRef_restView (l : Level) (c : ContainerRef) : fullRef l.restView c = fullRef l c := by
  simp only [fullRef, items_restView, itemAt_restView]

theorem emptyRef_restView (l : Level) (c : ContainerRef) :
    emptyRef l.restView c = emptyRef l c := by
  simp only [emptyRef, items_restView, itemAt_restView]

theorem nothingAt_restView (l : Level) (q : Pos) :
    nothingAt l.restView q fullRef = nothingAt l q fullRef ∧
      nothingAt l.restView q emptyRef = nothingAt l q emptyRef := by
  simp only [nothingAt, blockAt_restView, beReady_restView, blockContainer_restView]
  cases blockContainer l q <;>
    simp only [plainRef_restView, fullRef_restView, emptyRef_restView, and_self]

/-! ### The code of the hopper on a level that passes the test -/

/-- Reading a block entity that is there leaves the level as it is. -/
theorem getBlockEntity_of_some (q : Pos) (env : Env) (l : Level) (be : BlockEntity)
    (hbe : l.blockEntities q = some be) : Level.getBlockEntity q env l = (some be, l) := by
  simp only [Level.getBlockEntity, Level.peekBlockEntity, bind, ReaderT.bind, StateT.bind, get,
    getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, pure,
    ReaderT.pure, StateT.pure, hbe]

/-- The slots of a block entity are read without changing the level. -/
theorem getItems_apply (q : Pos) (env : Env) (l : Level) : getItems q env l = (itemsAt l q, l) :=
  rfl

/-- In a level without entities no minecart is a container. -/
theorem getEntityContainer_of_empty (q : Pos) (env : Env) (l : Level) (he : l.entities = []) :
    getEntityContainer q env l = (none, l) := by
  obtain ⟨⟩ := l
  simp only at he
  subst he
  rfl

/-- `HopperBlockEntity.getBlockContainer` reads the container off the level. -/
theorem getBlockContainer_eq (q : Pos) (env : Env) (l : Level)
    (hc : (l.blockAt q).is .composter = false) (hr : beReady l q = true) :
    getBlockContainer q env l = (blockContainer l q, l) := by
  have hne : ∀ s, l.blockAt q ≠ .composter s := fun s e => by
    have hs : (Block.composter s).is .composter = true := rfl
    rw [e, hs] at hc
    cases hc
  unfold getBlockContainer blockContainer
  rw [bind_apply, getBlock_apply]
  dsimp only
  by_cases hb : (l.blockAt q).hasBlockEntity = true
  · cases hbe : l.blockEntities q with
    | none =>
      simp only [beReady, hb, hbe, Bool.not_true, Option.isSome_none, Bool.or_self,
        Bool.false_eq_true] at hr
    | some be =>
      -- `simp` settles the match on the block with `hne`: the block is no composter
      simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [bind_apply, getBlockEntity_of_some q env l be hbe]
      dsimp only
      by_cases hi : (items? be).isNone = true
      · simp only [hi, ↓reduceIte]
        rfl
      · by_cases hch : ((chestState? (l.blockAt q)).isSome && (counted? be).isSome) = true
        · simp only [hi, hch, ↓reduceIte]
          rfl
        · simp only [hi, hch]
          rfl
  · have hb' : (l.blockAt q).hasBlockEntity = false := by simpa using hb
    simp only [hb', Bool.not_false, ↓reduceIte]
    rfl

/-- `HopperBlockEntity.getContainerAt` in a level without entities. -/
theorem getContainerAt_eq (q : Pos) (env : Env) (l : Level) (he : l.entities = [])
    (hc : (l.blockAt q).is .composter = false) (hr : beReady l q = true) :
    getContainerAt q env l = (blockContainer l q, l) := by
  rw [getContainerAt, bind_apply, getBlockContainer_eq q env l hc hr]
  dsimp only
  cases blockContainer l q with
  | none => exact getEntityContainer_of_empty q env l he
  | some c => rfl

/-- A container whose slots the test reads is no `WorldlyContainer`. -/
theorem isWorldly_of_plainRef (c : ContainerRef) (env : Env) (l : Level)
    (hp : plainRef l c = true) : c.isWorldly env l = (false, l) := by
  cases c with
  | single q =>
    simp only [plainRef] at hp
    cases hbe : l.blockEntities q with
    | none => simp [hbe] at hp
    | some be =>
      rw [hbe] at hp
      simp only [ContainerRef.isWorldly, bind_apply, getBlockEntity_of_some q env l be hbe,
        pure_apply]
      cases be <;> first | rfl | simp [BlockEntity.worldly] at hp
  | double q q' => rfl
  | composter q s => simp [plainRef] at hp
  | entity i => simp [plainRef] at hp

/-- The slots a hopper tries in a container whose slots the test reads: all of them. -/
theorem slots_of_plainRef (c : ContainerRef) (d : Direction) (env : Env) (l : Level)
    (hp : plainRef l c = true) : c.slots d env l = (List.range (c.items l).length, l) := by
  rw [ContainerRef.slots, bind_apply, isWorldly_of_plainRef c env l hp]
  cases c with
  | single q => rfl
  | double q q' => rfl
  | composter q s => simp [plainRef] at hp
  | entity i => simp [plainRef] at hp

/-- `ContainerRef.getItem` reads the slot off the level. -/
theorem getItem_of_plainRef (c : ContainerRef) (slot : ℕ) (env : Env) (l : Level)
    (hp : plainRef l c = true) : c.getItem slot env l = (itemAt l c slot, l) := by
  cases c with
  | single q => rfl
  | double q q' =>
    simp only [ContainerRef.getItem, ContainerRef.locate, bind_apply, getItems_apply, pure_apply,
      itemAt]
    split <;> rename_i hslot <;> simp only [hslot, ↓reduceIte]
  | composter q s => simp [plainRef] at hp
  | entity i => simp [plainRef] at hp

/-- `HopperBlockEntity.isFullContainer` reads the answer off the level. -/
theorem isFullContainer_eq (c : ContainerRef) (d : Direction) (env : Env) (l : Level)
    (hp : plainRef l c = true) : isFullContainer c d env l = (fullRef l c, l) := by
  rw [isFullContainer, bind_apply, slots_of_plainRef c d env l hp]
  exact allM_eq_all _ _ _ env l fun slot _ => by
    rw [bind_apply, getItem_of_plainRef c slot env l hp]
    rfl

/-- **Nothing to push.** A hopper that faces no container, or a full one, pushes nothing:
`ejectItems` answers `false` and leaves the level as it is. -/
theorem ejectItems_of_rests (s : Blocks.Hopper) (p : Pos) (env : Env) (l : Level)
    (he : l.entities = []) (h : nothingAt l (p.step s.facing.toDirection) fullRef = true) :
    ejectItems s p env l = (false, l) := by
  simp only [nothingAt, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hc, hr⟩, hk⟩ := h
  rw [ejectItems, bind_apply, getContainerAt_eq _ env l he hc hr]
  cases hbc : blockContainer l (p.step s.facing.toDirection) with
  | none => rfl
  | some c =>
    rw [hbc] at hk
    simp only [Bool.and_eq_true] at hk
    dsimp only
    rw [bind_apply, isFullContainer_eq c _ env l hk.1, hk.2]
    rfl

/-- An empty slot gives nothing. -/
theorem tryTakeInItemFromSlot_of_empty (p : Pos) (c : ContainerRef) (slot : ℕ) (env : Env)
    (l : Level) (hp : plainRef l c = true) (hs : (itemAt l c slot).isEmpty = true) :
    tryTakeInItemFromSlot p c slot env l = (false, l) := by
  rw [tryTakeInItemFromSlot, bind_apply, getItem_of_plainRef c slot env l hp]
  dsimp only
  rw [hs]
  rfl

/-- In a level without entities no item lies on a hopper. -/
theorem getItemsAtAndAbove_of_empty (l : Level) (p : Pos) (he : l.entities = []) :
    getItemsAtAndAbove l p = [] := by
  simp [getItemsAtAndAbove, he]

/-- **Nothing to pull.** A hopper under no container, or under an empty one, in a level
without entities, pulls nothing: `suckInItems` answers `false` and leaves the level as it
is. -/
theorem suckInItems_of_rests (p : Pos) (env : Env) (l : Level) (he : l.entities = [])
    (h : nothingAt l (p.step .up) emptyRef = true) : suckInItems p env l = (false, l) := by
  simp only [nothingAt, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hc, hr⟩, hk⟩ := h
  rw [suckInItems, bind_apply, getContainerAt_eq _ env l he hc hr]
  cases hbc : blockContainer l (p.step .up) with
  | none =>
    dsimp only
    rw [bind_apply, getBlock_apply]
    dsimp only
    refine ite_apply_eq _ _ _ env l _ ?_ rfl
    rw [bind_apply, get_apply]
    dsimp only
    rw [getItemsAtAndAbove_of_empty l p he]
    rfl
  | some c =>
    rw [hbc] at hk
    simp only [Bool.and_eq_true, emptyRef, List.all_eq_true, List.mem_range] at hk
    dsimp only
    rw [bind_apply, slots_of_plainRef c .down env l hk.1]
    dsimp only
    rw [bind_apply, forIn_const]
    · rfl
    · intro slot hslot
      rw [bind_apply,
        tryTakeInItemFromSlot_of_empty p c slot env l hk.1 (hk.2 slot (List.mem_range.1 hslot))]
      rfl

/-- **A hopper with nothing to do moves nothing**: `tryMoveItems` of an enabled hopper that
has nothing to push and nothing to pull leaves the level as it is. -/
theorem tryMoveItems_of_rests (s : Blocks.Hopper) (p : Pos) (env : Env) (l : Level)
    (h : BlockEntities.Hopper) (hbe : l.blockEntities p = some (.hopper h))
    (he : l.entities = []) (hpush : pushRests l s p h.items = true)
    (hpull : pullRests l p h.items = true) :
    tryMoveItems s p (suckInItems p) env l = ((), l) := by
  have hget : getHopper p env l = (some h, l) := getHopper_of_eq p env l h hbe
  have hej : (!h.items.isEmpty) = true → ejectItems s p env l = (false, l) := fun hne => by
    simp only [pushRests, Bool.or_eq_true] at hpush
    rcases hpush with hpush | hpush
    · rw [hpush] at hne
      exact absurd hne (by simp)
    · exact ejectItems_of_rests s p env l he hpush
  have hsuck : (!inventoryFull h.items) = true → suckInItems p env l = (false, l) := fun hnf => by
    simp only [pullRests, Bool.or_eq_true] at hpull
    rcases hpull with hpull | hpull
    · rw [hpull] at hnf
      exact absurd hnf (by simp)
    · exact suckInItems_of_rests p env l he hpull
  rw [tryMoveItems, bind_apply, hget]
  dsimp only
  split
  · split
    · next hne =>
      rw [bind_apply, hej hne]
      dsimp only
      rw [bind_apply, hget]
      dsimp only
      split
      · next hnf =>
        rw [bind_apply, hsuck hnf]
        rfl
      · rfl
    · rw [bind_apply, hget]
      dsimp only
      split
      · next hnf =>
        rw [bind_apply, hsuck hnf]
        rfl
      · rfl
  · rfl

/-- **The ticker of a hopper with nothing to do only counts down.** The block entity tick of
an enabled hopper that has nothing to push and nothing to pull lowers the cooldown by one, not
below zero, and records the game time; nothing else in the level changes. -/
theorem pushItemsTick_of_rests (s : Blocks.Hopper) (p : Pos) (env : Env) (l : Level)
    (h : BlockEntities.Hopper) (hbe : l.blockEntities p = some (.hopper h))
    (he : l.entities = []) (hpush : pushRests l.restView s p h.items = true)
    (hpull : pullRests l.restView p h.items = true) :
    pushItemsTick s p env l =
      ((), { l with
        blockEntities := l.blockEntities.insert p (.hopper (ticked h l.gameTime)) }) := by
  have hv := restView_insert_hopper l p h
    { cooldownTime := 0, tickedGameTime := l.gameTime, items := h.items } hbe rfl
  have hpush₂ : pushRests ({ l with blockEntities := (l.blockEntities.insert p
      (.hopper { cooldownTime := 0, tickedGameTime := l.gameTime, items := h.items })) } : Level)
      s p h.items = true := by
    simp only [pushRests] at hpush ⊢
    rw [← (nothingAt_restView _ _).1, hv]
    exact hpush
  have hpull₂ : pullRests ({ l with blockEntities := (l.blockEntities.insert p
      (.hopper { cooldownTime := 0, tickedGameTime := l.gameTime, items := h.items })) } : Level)
      p h.items = true := by
    simp only [pullRests] at hpull ⊢
    rw [← (nothingAt_restView _ _).2, hv]
    exact hpull
  by_cases hc : 1 < h.cooldownTime
  · exact pushItemsTick_of_cooldown s p env l h hbe hc
  · have hc' : ¬ (h.cooldownTime - 1 > 0) := by omega
    have hmax : max (h.cooldownTime - 1) 0 = 0 := by omega
    have hbe' : ∀ be : BlockEntity,
        ({ l with blockEntities := l.blockEntities.insert p be } : Level).blockEntities p =
          some be := fun be => by simp [PosMap.insert_apply]
    simp only [pushItemsTick, bind, ReaderT.bind, StateT.bind, getHopper_of_eq p env l h hbe, get,
      getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, pure,
      hc', ite_false, Level.setBlockEntity, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, ticked, hmax]
    exact tryMoveItems_of_rests s p env _ _ (hbe' _) he hpush₂ hpull₂

/-! ### The game tick -/

/-- A run of block entity tickers, each of which is a hopper with nothing to do, changes the
level as `tickLockedHopper` says. -/
theorem forM_restingHoppers (f : Pos → M Unit) (env : Env) (ps : List Pos) (l : Level)
    (hf : ∀ p ∈ ps, ∀ l' : Level, l'.hopperRests p = true → l'.entities = [] →
      l'.blockEntityTickers = l.blockEntityTickers → f p env l' = ((), l'.tickLockedHopper p))
    (he : l.entities = []) (hl : ∀ p ∈ ps, l.hopperRests p = true) :
    ps.forM f env l = ((), ps.foldl tickLockedHopper l) := by
  induction ps generalizing l with
  | nil => rfl
  | cons p ps ih =>
    have h₁ := hf p List.mem_cons_self l (hl p List.mem_cons_self) he rfl
    have h₂ : ∀ q, (l.tickLockedHopper p).hopperRests q = l.hopperRests q := by
      intro q
      rw [hopperRests, restView_tickLockedHopper]
      rfl
    have h₃ : (p :: ps).forM f = (do f p; ps.forM f) := rfl
    rw [h₃, List.foldl_cons]
    simp only [bind, ReaderT.bind, StateT.bind, h₁]
    exact ih (l.tickLockedHopper p)
      (fun q hq l' hl' he' ht => hf q (List.mem_cons_of_mem _ hq) l' hl' he' ht) he
      (fun q hq => (h₂ q).trans (hl q (List.mem_cons_of_mem _ hq)))

/-- In a level without entities the entity phase leaves the level as it is. -/
theorem tickEntities_of_empty (env : Env) (l : Level) (h : l.entities = []) :
    tickEntities env l = ((), l) := by
  obtain ⟨⟩ := l
  simp only at h
  subst h
  rfl

/-- What the block entity tick of a hopper with nothing to do does, in the block entity phase:
the hopper is listed as ticked, and its cooldown and time stamp move. -/
theorem blockEntityTick_of_hopperRests (p : Pos) (l' : Level) (hr : l'.hopperRests p = true)
    (he : l'.entities = []) (hc : l'.blockEntityTickers.contains p = true) :
    (do
      let l ← get
      if l.blockEntityTickers.contains p && (l.blockEntities p).isSome then
        modify fun l => { l with tickedBlockEntities := p :: l.tickedBlockEntities }
        (← behaviour (← getBlock p)).blockEntityTick p : M Unit) (rules.env maxDepth) l' =
      ((), l'.tickLockedHopper p) := by
  simp only [hopperRests, hopperRestsIn] at hr
  split at hr
  · next s h' hblock hview =>
    have hblock₀ : l'.blockAt p = .hopper s := hblock
    rw [blockEntities_restView] at hview
    cases hbe₀ : l'.blockEntities p with
    | none => rw [hbe₀] at hview; cases hview
    | some be =>
      rw [hbe₀] at hview
      obtain ⟨h, rfl, hitems⟩ := BlockEntity.eq_hopper_of_restForm (Option.some.inj hview)
      have hbe' : ({ l' with tickedBlockEntities := p :: l'.tickedBlockEntities } :
          Level).blockEntities p = some (.hopper h) := hbe₀
      have hblock' : ({ l' with tickedBlockEntities := p :: l'.tickedBlockEntities } :
          Level).blockAt p = .hopper s := hblock₀
      have hcond : (l'.blockEntityTickers.contains p && (l'.blockEntities p).isSome) = true := by
        rw [hc, hbe₀]
        rfl
      have hstamp : stampHoppers l'.gameTime l'.blockEntities [p] =
          l'.blockEntities.insert p (.hopper (Hopper.ticked h l'.gameTime)) := by
        simp only [stampHoppers, List.foldl_cons, List.foldl_nil, hbe₀, stampHopper]
      rw [bind_apply, get_apply]
      dsimp only
      rw [hcond]
      simp only [↓reduceIte]
      rw [bind_apply, modify_apply, bind_apply, getBlock_apply, bind_apply, behaviour_apply]
      dsimp only
      rw [liftM_apply, hblock', blockEntityTick_hopper, tickLockedHopper, hstamp]
      by_cases hs : s.enabled = false
      · exact Hopper.pushItemsTick_of_disabled s p _ _ h hbe' hs
      · have hen : s.enabled = true := by simpa using hs
        rw [hen, hitems.symm] at hr
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hr
        exact pushItemsTick_of_rests s p _ _ h hbe' he hr.1 hr.2
  · exact absurd hr (by simp)

/-- The block entity phase of a level whose tickers are all hoppers with nothing to do: every
hopper is ticked without moving anything. -/
theorem tickBlockEntities_of_restingHoppers (l : Level) (hp : l.pendingBlockEntityTickers = [])
    (ht : l.tickingBlockEntities = false) (he : l.entities = [])
    (hl : ∀ p ∈ l.blockEntityTickers, l.hopperRests p = true) :
    tickBlockEntities (rules.env maxDepth) l =
      ((), { l with
        tickedBlockEntities := l.blockEntityTickers.reverse ++ l.tickedBlockEntities
        blockEntities := stampHoppers l.gameTime l.blockEntities l.blockEntityTickers }) := by
  rw [tickBlockEntities, bind_apply, modify_apply, bind_apply, get_apply]
  dsimp only
  rw [hp, List.append_nil, bind_apply, forM_restingHoppers, foldl_tickLockedHopper, modify_apply]
  · cases l
    simp only at hp ht
    subst hp ht
    rfl
  · intro p hp l' hl' he' ht'
    have hc : l'.blockEntityTickers.contains p = true := by
      rw [ht']
      simpa using hp
    exact blockEntityTick_of_hopperRests p l' hl' he' hc
  · exact he
  · exact hl

/-- **A game tick of a level whose hoppers have nothing to do** moves the clocks and ticks the
hoppers, which move nothing: the level after it is `tickLocked`. -/
theorem tick_of_quiescentBE {l : Level} (h : l.QuiescentBE) :
    Level.tick (rules.env maxDepth) l = ((), l.tickLocked) := by
  simp only [QuiescentBE, quiescentBE, Bool.and_eq_true, decide_eq_true_eq,
    List.isEmpty_iff, List.all_eq_true, and_assoc] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩ := h
  have key := tickBlockEntities_of_restingHoppers
    { l with
      gameTime := l.gameTime + 1
      handlingTick := false
      dayTime := if l.advanceTime then l.dayTime + 1 else l.dayTime
      lightWorld := l.world
      tickedBlockEntities := [] } h₇ h₉ h₆ h₁₃
  cases l
  simp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ key
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  simp only [List.append_nil] at key
  have e₁ : ∀ L : Level, L.ticks = [] → L.ticksToRun = [] →
      runScheduledTicks (rules.env maxDepth) L = ((), L) :=
    fun L a b => runScheduledTicks_of_empty _ L a b
  have e₂ : ∀ L : Level, L.fluidTicks = [] → L.fluidTicksToRun = [] →
      runFluidTicks (rules.env maxDepth) L = ((), L) :=
    fun L a b => runFluidTicks_of_empty _ L a b
  have e₃ : ∀ L : Level, L.randomTickSpeed = 0 → tickChunks (rules.env maxDepth) L = ((), L) :=
    fun L a => tickChunks_of_speed_zero _ L a
  have e₄ : ∀ L : Level, L.blockEvents = [] → runBlockEvents (rules.env maxDepth) L = ((), L) :=
    fun L a => runBlockEvents_of_empty _ L a
  have e₅ : ∀ L : Level, L.entities = [] → tickEntities (rules.env maxDepth) L = ((), L) :=
    fun L a => tickEntities_of_empty _ L a
  rw [Level.tick, bind_apply, modify_apply, bind_apply, e₁ _ rfl rfl, bind_apply, e₂ _ rfl rfl,
    bind_apply, e₃ _ rfl, bind_apply, e₄ _ rfl, bind_apply, modify_apply, bind_apply, e₅ _ rfl]
  exact key

end Level

namespace Rules

/-- **A level whose hoppers have nothing to do stays as it is over a game tick**, under the
rules of the game, up to its clocks and the time stamps and cooldowns of the hoppers. -/
theorem step_of_quiescentBE {l : Level} (h : l.QuiescentBE) : rules.step l = l.tickLocked := by
  rw [Rules.step, Rules.run, ReaderT.run, StateT.run, Level.tick_of_quiescentBE h]

/-- A level whose hoppers have nothing to do is one after a game tick. -/
theorem quiescentBE_step {l : Level} (h : l.QuiescentBE) : (rules.step l).QuiescentBE := by
  rw [step_of_quiescentBE h]
  exact h.tickLocked

/-- **A level whose hoppers have nothing to do stays so for ever**: after any number of game
ticks it is the level with `Level.tickLocked` applied as many times, and its hoppers have
nothing to do. -/
theorem steps_of_quiescentBE {l : Level} (h : l.QuiescentBE) (n : ℕ) :
    rules.steps n l = Level.tickLocked^[n] l ∧ (rules.steps n l).QuiescentBE := by
  induction n generalizing l with
  | zero =>
    have h₀ : rules.steps 0 l = l := rfl
    rw [h₀]
    exact ⟨rfl, h⟩
  | succ n ih =>
    have h' := ih h.tickLocked
    rw [← step_of_quiescentBE h] at h'
    rw [Rules.steps, iterate_succ_apply, Function.iterate_succ_apply,
      ← step_of_quiescentBE h]
    exact h'

/-- The blocks of a level whose hoppers have nothing to do never change. -/
theorem world_steps_of_quiescentBE {l : Level} (h : l.QuiescentBE) (n : ℕ) :
    (rules.steps n l).world = l.world := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [Rules.steps, iterate_succ_apply, step_of_quiescentBE h]
    exact (ih h.tickLocked).trans (Level.world_tickLocked l)

/-- The block at a position of a level whose hoppers have nothing to do never changes. -/
theorem blockAt_steps_of_quiescentBE {l : Level} (h : l.QuiescentBE) (n : ℕ) (p : Pos) :
    (rules.steps n l).blockAt p = l.blockAt p := by
  rw [Level.blockAt, world_steps_of_quiescentBE h]
  rfl

/-- **Hoppers with nothing to do hold their items for ever**: in a level whose hoppers have
nothing to do, the slots of every container are the same after any number of game ticks. -/
theorem containerItems_steps_of_quiescentBE {l : Level} (h : l.QuiescentBE) (n : ℕ) (p : Pos) :
    (rules.steps n l).containerItems p = l.containerItems p := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [Rules.steps, iterate_succ_apply, step_of_quiescentBE h]
    exact (ih h.tickLocked).trans (Level.containerItems_tickLocked l p)

/-- **The number of items in a hopper with nothing to do never changes.** -/
theorem itemCount_steps_of_quiescentBE {l : Level} (h : l.QuiescentBE) (n : ℕ) (p : Pos) :
    (rules.steps n l).itemCount p = l.itemCount p := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [Rules.steps, iterate_succ_apply, step_of_quiescentBE h]
    exact (ih h.tickLocked).trans (Level.itemCount_tickLocked l p)

/-- A level whose hoppers have nothing to do never reaches a bound of the model. -/
theorem overflow_steps_of_quiescentBE {l : Level} (h : l.QuiescentBE) (n : ℕ) :
    (rules.steps n l).overflow = l.overflow := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [Rules.steps, iterate_succ_apply, step_of_quiescentBE h]
    exact (ih h.tickLocked).trans (Level.overflow_tickLocked l)

end Rules

assert_standard_axioms Level.restView_tickLocked
assert_standard_axioms Level.Quiescent.quiescentBE
assert_standard_axioms Level.HoppersLocked.quiescentBE
assert_standard_axioms Level.getContainerAt_eq
assert_standard_axioms Level.isFullContainer_eq
assert_standard_axioms Level.ejectItems_of_rests
assert_standard_axioms Level.suckInItems_of_rests
assert_standard_axioms Level.tryMoveItems_of_rests
assert_standard_axioms Level.pushItemsTick_of_rests
assert_standard_axioms Level.tick_of_quiescentBE
assert_standard_axioms Rules.step_of_quiescentBE
assert_standard_axioms Rules.steps_of_quiescentBE
assert_standard_axioms Rules.blockAt_steps_of_quiescentBE
assert_standard_axioms Rules.containerItems_steps_of_quiescentBE
assert_standard_axioms Rules.itemCount_steps_of_quiescentBE
assert_standard_axioms Rules.overflow_steps_of_quiescentBE

end Redstone
