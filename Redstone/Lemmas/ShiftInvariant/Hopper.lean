import Redstone.Lemmas.ShiftInvariant.Container
import Redstone.Lemmas.ShiftInvariant

/-!
# A game tick of hoppers and containers commutes with the time shift

A hopper writes the game time into its block entity at every game tick
(`Component.Hopper.pushItemsTick`, the field `tickedGameTime`), so for a level with a hopper the
statement of `Redstone/Lemmas/ShiftInvariant.lean` is false for `Level.shift`. The shift that
fits is `Level.shiftStamped`, which moves those stamps too. This file proves the commutation
for it, on one class of levels, and with it that a clock of hoppers runs for ever.

## The class of levels

`ShiftInvariant.Depot`: a level of **hoppers, chests, barrels, droppers, dispensers and blocks
that have nothing to do**. Precisely:

* every block is a hopper, a chest, a barrel, a dropper, a dispenser (`Stamped.kindOf`), or a
  block without a block entity that is neither a comparator nor a composter (air, stone, glass,
  a block of redstone, a lever, dust, a repeater, a torch, ...);
* every container has its block entity, of its kind, and there is no other block entity;
* the level has no entity, no scheduled tick, no scheduled fluid tick, no block event and no
  random ticks, and every ticking block entity is a hopper.

`ShiftInvariant.depot` is the decidable form; a checkpoint is shown to be in the class by
`Depot.of_depot (by circuit_decide)`.

The hoppers may be locked or not, and hold anything. A dropper or a dispenser of such a level
is a container like a chest: a hopper fills and empties it, and nothing ever triggers it.
The other blocks are there but never get to react, because nothing is scheduled and a hopper
sends no neighbour update but to comparators: a lever is not switched, a block of redstone
keeps a hopper locked that was loaded locked, a repeater or a line of dust at rest stays as
it is. So the class does contain levels with redstone components; what it does not contain
is a level in which one of them *does* something (a scheduled tick, a comparator).

## The theorems

**A game tick** (`Depot.step_shiftStamped`): for a level `l` of the class and any `dt` and
`dc`, `rules.step (l.shiftStamped dt dc) = (rules.step l).shiftStamped dt dc`, and
`rules.step l` is of the class again. This is an equation of whole levels, the random number
generator included: a hopper draws no random number.

**Clocks of hoppers for ever.** With a cycle certificate `Rules.CycleStamped`:
`Depot.steps_cycleStamped` (`k` periods take the level to itself shifted `k` times, for every
`k`), `Depot.steps_cycleStamped_mod` and `Depot.steps_cycleStamped_take` (the level after `n`
game ticks is the level after `n % period` game ticks, moved on in time, and can be read off
the run the certificate was taken from), and the observations `blockAt_steps_cycleStamped`,
`containerItems_steps_cycleStamped`, `itemCount_steps_cycleStamped` and
`overflow_steps_cycleStamped`. The blocks of a level of the class never change at all
(`Depot.blockAt_steps`). `Redstone/Theorems/Hopper/ForeverBounce.lean` and `ForeverRing.lean`
use these.

**What a comparator would read.** `redstoneSignalAt_shiftStamped` and
`redstoneSignal_items_shiftStamped`: the signal of a container, as `getAnalogOutputSignal`
computes it from the slots of any block entity that has slots (the first lemma) and of a
chest or double chest (the second), is the same on a level and on the shifted level, for
every level. This is the fact about containers that a proof for a level
with comparators would use; such levels are not covered (below).

## How it is proved

In a level of this class nothing a hopper does reaches the reaction of another block: the
only calls that leave `Component.Hopper` and `Component.Container` tell the comparators around
a container that it changed, and the class has none. So a game tick is the ticker of each
hopper in turn, and that is followed line by line with the two-sided framework of
`Redstone/Lemmas/ShiftInvariant/Container.lean`, in an arbitrary environment. The two places
that read the game time or a time stamp are `pushItemsTick_inv` (the stamp that is written is
the game time, which the shift moves by `dt`) and `Stamped.tryMoveInItem_inv` (two stamps are
compared, both moved by `dt`).

## What is left out, and what is in the way

* **Levels in which another block reacts while there are containers**: a comparator (which a
  hopper tells of every item), or a scheduled tick of a repeater, a torch, dust or a piston.
  These are the item sorter, the hopper clock with pistons, every circuit that measures a
  container. For these the commutation is not proved, and the method
  of `Redstone/Lemmas/ShiftInvariant.lean` cannot prove it as the model stands, for a reason
  that is independent of this file:

  1. That proof is an induction on the nesting depth of reactions (`envOK_rules`), and its
     invariant is a class of levels that every reaction of every allowed block keeps. With
     containers the class has to say *where* the containers are: a container that is
     overwritten drops its contents as item entities (`Container.dropContents`, called by
     `preRemoveSideEffects`), and a level with an entity is outside every class here. No
     reaction of a real block overwrites a container, but `Level.setBlock` does it if asked,
     so the class must protect the cells of the containers.
  2. At the nesting bound the reactions are those of `Behaviour.exhausted`, and its
     `updateShape` returns its fourth argument, **the state of the neighbour**, not the state
     of the block itself. So a shape update that is delivered at the bound replaces the block
     by a copy of its neighbour (and sets `Level.overflow`): a container next to a block that
     changes is overwritten, and a block next to a hopper becomes a second hopper, whose new
     block entity has the time stamp 0 on both sides of the comparison. A class that protects
     the cells of the containers is therefore not kept at depth zero, and the induction has
     no base case; and where this happens next to a hopper the two sides of the commutation
     differ in that stamp, so that the statement itself needs the case ruled out.
  3. Ruling the case out needs one of two facts about *all* the code a game tick can run:
     that the reactions of the allowed blocks never nest as deep as the bound, or that
     `Level.overflow`, once set, is never reset (then the statement could be made for game
     ticks that end without overflow). Neither is proved anywhere, and the lemmas of
     `Redstone/Lemmas/ShiftInvariant` cannot give them: they speak about levels of the class
     only.

  A level of the class `Depot` never runs the neighbour updater, which is why it is not
  affected.
* **A dropper or dispenser that fires.** In this class none does. Besides the above: one with
  more than one filled slot chooses the slot by a random number
  (`DispenserBlockEntity.getRandomSlot`), so that for it only the statement with the same
  generator on both sides can hold, while every firing advances the generator, so that a
  circuit with it has a certificate only up to the generator; the statement up to the
  generator would need the class to keep "at most one filled slot", which hoppers that fill
  the dropper do not keep. And a dropper that faces no container throws an item entity.
* **Furnaces, brewing stands, shulker boxes, crafters, jukeboxes, chiseled bookshelves,
  shelves, decorated pots, composters, trapped chests and copper chests** as containers next
  to a hopper, and minecarts with a chest or a hopper (entities).
* **Item entities**: a hopper under no container looks for item entities; the class has none.
* **Inputs**: the theorem is about game ticks. An input that uses, sets or destroys a block
  runs the reactions of blocks, which are not covered here.
-/

namespace Redstone

open Component Component.Container Component.Hopper QuiescentBE

namespace ShiftInvariant

namespace Stamped

/-! ### The code of the hopper -/

section HopperCode

variable {w : World} [WorldOK w] {dt dc : ℕ}

theorem isFullContainer_inv {c : ContainerRef} (hc : refOK c = true) (d : Direction) :
    DInv w dt dc T (isFullContainer c d) := by
  unfold isFullContainer
  dinv [slots_inv hc d, getItem_inv hc _]

theorem ejectItems_inv (s : Blocks.Hopper) (p : Pos) : DInv w dt dc T (ejectItems s p) := by
  unfold ejectItems
  dsimp only
  refine DInv.bind (getContainerAt_inv _) fun o ho => ?_
  cases o with
  | none => exact DInv.pure trivial
  | some c =>
    have hc : refOK c = true := ho
    dinv [isFullContainer_inv hc _, modifyHopper_inv _ _ (fun _ => by with_unfolding_all rfl),
      addItem_inv _ hc _ _, setChanged_inv hc]

theorem tryTakeInItemFromSlot_inv (p : Pos) {c : ContainerRef} (hc : refOK c = true)
    (slot : ℕ) : DInv w dt dc T (tryTakeInItemFromSlot p c slot) := by
  have hs : refOK (ContainerRef.single p) = true := rfl
  unfold tryTakeInItemFromSlot
  dinv [getItem_inv hc _, canTakeItemFromContainer_inv hc _ _ _ _, removeItem_inv hc _,
    asHopper_inv _, addItem_inv _ hs _ _, setChanged_inv hc, restoreItem_inv hc _ _]

theorem suckInItems_inv (p : Pos) : DInv w dt dc T (suckInItems p) := by
  unfold suckInItems
  dsimp only
  refine DInv.bind (getContainerAt_inv _) fun o ho => ?_
  cases o with
  | some c =>
    have hc : refOK c = true := ho
    dinv [slots_inv hc _, tryTakeInItemFromSlot_inv p hc _]
  | none =>
    refine DInv.bind (getBlock_inv _) fun state _ => ?_
    refine DInv.get_bind fun l _ => ⟨by rw [isCollisionShapeFullBlock_shiftStamped], ?_⟩
    refine DInv.ite (fun _ => ?_) fun _ => DInv.pure trivial
    refine DInv.get_bind fun l hl => ?_
    rw [Level.getItemsAtAndAbove_of_empty l p hl.noEntities,
      Level.getItemsAtAndAbove_of_empty (l.shiftStamped dt dc) p hl.noEntities]
    refine ⟨rfl, DInv.bind (DInv.forIn (Q := T) trivial fun a ha => absurd ha List.not_mem_nil)
      fun r _ => ?_⟩
    split <;> exact DInv.pure trivial

theorem tryMoveItems_inv (s : Blocks.Hopper) (p : Pos) {action : M Bool}
    (ha : DInv w dt dc T action) : DInv w dt dc T (tryMoveItems s p action) := by
  unfold tryMoveItems
  refine DInv.bind_hopper (fun o => by cases o <;> rfl) fun o _ => ?_
  cases o with
  | none => exact DInv.pure trivial
  | some h =>
    refine DInv.ite (fun _ => ?_) fun _ => DInv.pure trivial
    dsimp only
    -- what follows the push, whether or not anything was pushed
    refine DInv.ite (fun _ => DInv.bind (ejectItems_inv s p) fun changed _ => ?_) fun _ => ?_
    all_goals
      refine DInv.bind_hopper (fun o => by cases o <;> rfl) fun o _ => ?_
      cases o with
      | none => exact DInv.pure trivial
      | some h' =>
        refine DInv.ite (fun _ => DInv.bind ha fun pulled _ => ?_) fun _ => ?_
        all_goals
          exact DInv.ite
            (fun _ => DInv.bind (Q := T) (modifyHopper_inv _ _ fun _ => rfl) fun _ _ =>
              updateNeighbourForOutputSignal_inv _ _)
            fun _ => DInv.pure trivial

/-- **The ticker of a hopper.** It writes the game time into the record of the hopper: on the
shifted level the game time is `dt` later, and so is the stamp that is written. -/
theorem pushItemsTick_inv (s : Blocks.Hopper) (p : Pos)
    (hp : kindOf (w.blockAt p) = some .hopper) : DInv w dt dc T (pushItemsTick s p) := by
  unfold pushItemsTick
  refine DRel.bind (getHopper_rel p) ?_
  rintro o _ ⟨rfl, -⟩
  cases o with
  | none => exact DInv.pure trivial
  | some h =>
    refine DRel.get_bind fun l _ => ?_
    refine DRel.ite' Iff.rfl (fun _ => ?_) fun _ => ?_
    · have hs := setBlockEntity_rel (w := w) (dt := dt) (dc := dc) p
        (be := .hopper { h with
          cooldownTime := h.cooldownTime - 1, tickedGameTime := l.gameTime }) hp.symm rfl
      exact fun env l' hl' => ⟨⟨rfl, trivial⟩, (hs env l' hl').2⟩
    · have hs := setBlockEntity_rel (w := w) (dt := dt) (dc := dc) p
        (be := .hopper { h with cooldownTime := 0, tickedGameTime := l.gameTime }) hp.symm rfl
      refine DRel.bind (S := fun _ _ => True) hs fun _ _ _ => ?_
      exact tryMoveItems_inv s p (suckInItems_inv p)

end HopperCode

/-! ### The block entity phase -/

/-- What the block entity phase does with one ticker (the body of the loop of
`Level.tickBlockEntities`). -/
def tickOne (p : Pos) : M Unit := do
  let l ← get
  if l.blockEntityTickers.contains p && (l.blockEntities p).isSome then
    modify fun l => { l with tickedBlockEntities := p :: l.tickedBlockEntities }
    (← Level.behaviour (← Level.getBlock p)).blockEntityTick p

/-- The level at the start of the block entity phase. -/
def beginPhase (l : Level) : Level :=
  { l with
    tickingBlockEntities := true
    blockEntityTickers := l.blockEntityTickers ++ l.pendingBlockEntityTickers
    pendingBlockEntityTickers := [] }

/-- The level at the end of the block entity phase. -/
def endPhase (l : Level) : Level := { l with tickingBlockEntities := false }

theorem tickBlockEntities_apply (env : Env) (l : Level) :
    Level.tickBlockEntities env l =
      ((), endPhase (((beginPhase l).blockEntityTickers.forM tickOne) env (beginPhase l)).2) :=
  rfl

/-- A loop over the tickers is a fold of the levels. -/
theorem forM_apply (f : Pos → M Unit) (env : Env) (ps : List Pos) (l : Level) :
    ps.forM f env l = ((), ps.foldl (fun l p => (f p env l).2) l) := by
  induction ps generalizing l with
  | nil => rfl
  | cons p ps ih =>
    have h₃ : (p :: ps).forM f = (do f p; ps.forM f) := rfl
    rw [h₃, bind_apply, List.foldl_cons]
    exact ih _

/-- One ticker that is a hopper, under the rules of the game: its ticker runs, or nothing
happens. -/
theorem tickOne_apply (p : Pos) (s : Blocks.Hopper) (l : Level) (hb : l.blockAt p = .hopper s) :
    tickOne p (rules.env maxDepth) l =
      if (l.blockEntityTickers.contains p && (l.blockEntities p).isSome) = true then
        pushItemsTick s p (rules.env 511)
          { l with tickedBlockEntities := p :: l.tickedBlockEntities }
      else ((), l) := by
  unfold tickOne
  rw [bind_apply, get_apply]
  dsimp only
  by_cases hc : (l.blockEntityTickers.contains p && (l.blockEntities p).isSome) = true
  · have hb' : ({ l with tickedBlockEntities := p :: l.tickedBlockEntities } : Level).blockAt p =
        .hopper s := hb
    rw [ite_pos hc, ite_pos hc, bind_apply, modify_apply, bind_apply, getBlock_apply, bind_apply,
      behaviour_apply]
    dsimp only
    rw [liftM_apply, hb', Level.blockEntityTick_hopper]
  · rw [ite_neg hc, ite_neg hc]
    rfl

section Phase

variable {w : World} [WorldOK w] {dt dc : ℕ}

/-- **One ticker of the block entity phase commutes with the shift**, keeps the class, and
changes nothing but block entities and the list of ticked block entities. -/
theorem tickOne_phase (p : Pos) (hp : kindOf (w.blockAt p) = some .hopper) (l : Level)
    (hl : Inner w l) :
    (tickOne p (rules.env maxDepth) (l.shiftStamped dt dc)).2 =
        (tickOne p (rules.env maxDepth) l).2.shiftStamped dt dc ∧
      Inner w (tickOne p (rules.env maxDepth) l).2 ∧
      ∃ bes tbe, (tickOne p (rules.env maxDepth) l).2 =
        { l with blockEntities := bes, tickedBlockEntities := tbe } := by
  obtain ⟨s, hs⟩ := hopper_of_kind hp
  have hb : l.blockAt p = .hopper s := (hl.blockAt p).trans hs
  have hc : ((l.shiftStamped dt dc).blockEntityTickers.contains p &&
      ((l.shiftStamped dt dc).blockEntities p).isSome) =
      (l.blockEntityTickers.contains p && (l.blockEntities p).isSome) := by
    rw [Level.blockEntities_shiftStamped]
    cases l.blockEntities p <;> rfl
  rw [tickOne_apply p s l hb, tickOne_apply p s (l.shiftStamped dt dc) hb, hc]
  by_cases hcond : (l.blockEntityTickers.contains p && (l.blockEntities p).isSome) = true
  · rw [ite_pos hcond, ite_pos hcond]
    have hl' : Inner w { l with tickedBlockEntities := p :: l.tickedBlockEntities } :=
      ⟨hl.world, hl.cells, hl.kinds, hl.noEntities⟩
    obtain ⟨-, h2, h3, bes, h4⟩ :=
      pushItemsTick_inv (w := w) (dt := dt) (dc := dc) s p hp (rules.env 511) _ hl'
    exact ⟨h2, h3, bes, p :: l.tickedBlockEntities, h4⟩
  · rw [ite_neg hcond, ite_neg hcond]
    exact ⟨rfl, hl, l.blockEntities, l.tickedBlockEntities, rfl⟩

/-- **The tickers of the block entity phase, one after the other.** -/
theorem tickAll_phase (ps : List Pos) (hps : ∀ p ∈ ps, kindOf (w.blockAt p) = some .hopper)
    (l : Level) (hl : Inner w l) :
    ps.foldl (fun l p => (tickOne p (rules.env maxDepth) l).2) (l.shiftStamped dt dc) =
        (ps.foldl (fun l p => (tickOne p (rules.env maxDepth) l).2) l).shiftStamped dt dc ∧
      Inner w (ps.foldl (fun l p => (tickOne p (rules.env maxDepth) l).2) l) ∧
      ∃ bes tbe, ps.foldl (fun l p => (tickOne p (rules.env maxDepth) l).2) l =
        { l with blockEntities := bes, tickedBlockEntities := tbe } := by
  induction ps generalizing l with
  | nil => exact ⟨rfl, hl, l.blockEntities, l.tickedBlockEntities, rfl⟩
  | cons p ps ih =>
    obtain ⟨h1, h2, bes, tbe, h3⟩ :=
      tickOne_phase (dt := dt) (dc := dc) p (hps p List.mem_cons_self) l hl
    obtain ⟨g1, g2, bes', tbe', g3⟩ :=
      ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) _ h2
    rw [List.foldl_cons, List.foldl_cons, h1]
    exact ⟨g1, g2, bes', tbe', g3.trans ((congrArg (fun L : Level =>
      ({ L with blockEntities := bes', tickedBlockEntities := tbe' } : Level)) h3).trans rfl)⟩

end Phase

end Stamped

open Stamped

/-! ### The game tick -/

/-- The level of an idle game tick when its block entity phase begins: the clocks have moved,
and nothing else has happened. -/
def started (l : Level) : Level :=
  { l with
    gameTime := l.gameTime + 1
    handlingTick := false
    dayTime := if l.advanceTime then l.dayTime + 1 else l.dayTime
    lightWorld := l.world
    tickedBlockEntities := [] }

theorem started_shiftStamped (l : Level) (dt dc : ℕ) :
    started (l.shiftStamped dt dc) = (started l).shiftStamped dt dc := by
  cases l
  simp only [started, Level.shiftStamped, Level.shift, Level.mk.injEq, true_and, and_true]
  refine ⟨by omega, ?_⟩
  split <;> omega

/-- **A game tick in which nothing is due** is the block entity phase after the clocks have
moved: no scheduled tick, no fluid tick, no block event, no entity, no random ticks. -/
theorem tick_of_idle (l : Level) (h₁ : l.ticks = []) (h₂ : l.ticksToRun = [])
    (h₃ : l.fluidTicks = []) (h₄ : l.fluidTicksToRun = []) (h₅ : l.blockEvents = [])
    (h₆ : l.entities = []) (h₇ : l.randomTickSpeed = 0) :
    Level.tick (rules.env maxDepth) l =
      Level.tickBlockEntities (rules.env maxDepth) (started l) := by
  cases l
  simp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have e₁ : ∀ L : Level, L.ticks = [] → L.ticksToRun = [] →
      Level.runScheduledTicks (rules.env maxDepth) L = ((), L) :=
    fun L a b => Level.runScheduledTicks_of_empty _ L a b
  have e₂ : ∀ L : Level, L.fluidTicks = [] → L.fluidTicksToRun = [] →
      Level.runFluidTicks (rules.env maxDepth) L = ((), L) :=
    fun L a b => Level.runFluidTicks_of_empty _ L a b
  have e₃ : ∀ L : Level, L.randomTickSpeed = 0 →
      Level.tickChunks (rules.env maxDepth) L = ((), L) :=
    fun L a => Level.tickChunks_of_speed_zero _ L a
  have e₄ : ∀ L : Level, L.blockEvents = [] →
      Level.runBlockEvents (rules.env maxDepth) L = ((), L) :=
    fun L a => Level.runBlockEvents_of_empty _ L a
  have e₅ : ∀ L : Level, L.entities = [] → Level.tickEntities (rules.env maxDepth) L = ((), L) :=
    fun L a => Level.tickEntities_of_empty _ L a
  rw [Level.tick, bind_apply, modify_apply, bind_apply, e₁ _ rfl rfl, bind_apply, e₂ _ rfl rfl,
    bind_apply, e₃ _ rfl, bind_apply, e₄ _ rfl, bind_apply, modify_apply, bind_apply, e₅ _ rfl]
  rfl

/-! ### The class of levels -/

/-- **The levels for which the commutation is proved**: hoppers, chests, barrels, droppers and
dispensers with their block entities, blocks without a block entity that are neither a
comparator nor a composter, no other block entity, no entity, nothing scheduled, no block
event, no random ticks, and no ticking block entity but hoppers. -/
structure Depot (l : Level) : Prop where
  worldOK : WorldOK l.world
  inner : Inner l.world l
  ticks : l.ticks = []
  ticksToRun : l.ticksToRun = []
  fluidTicks : l.fluidTicks = []
  fluidTicksToRun : l.fluidTicksToRun = []
  blockEvents : l.blockEvents = []
  randomTickSpeed : l.randomTickSpeed = 0
  tickers : ∀ p ∈ l.blockEntityTickers ++ l.pendingBlockEntityTickers,
    kindOf (l.world.blockAt p) = some .hopper

namespace Depot

variable {l : Level}

/-- The shifted level is of the class. -/
theorem shiftStamped (h : Depot l) (dt dc : ℕ) : Depot (l.shiftStamped dt dc) where
  worldOK := h.worldOK
  inner :=
    { world := rfl
      cells := fun p => by
        have e := h.inner.cells p
        rw [Level.blockEntities_shiftStamped]
        cases hb : l.blockEntities p with
        | none =>
          rw [hb] at e
          exact e
        | some be =>
          rw [hb] at e
          exact (beKind_shiftStamp dt be).trans e
      kinds := fun p => by
        have e := h.inner.kinds p
        rw [Level.blockEntities_shiftStamped]
        cases hb : l.blockEntities p with
        | none => rfl
        | some be =>
          rw [hb] at e
          change kindBE (BlockEntity.shiftStamp dt be) = true
          unfold kindBE
          rw [beKind_shiftStamp]
          exact e
      noEntities := h.inner.noEntities }
  ticks := show l.ticks.map _ = [] by rw [h.ticks]; rfl
  ticksToRun := show l.ticksToRun.map _ = [] by rw [h.ticksToRun]; rfl
  fluidTicks := show l.fluidTicks.map _ = [] by rw [h.fluidTicks]; rfl
  fluidTicksToRun := show l.fluidTicksToRun.map _ = [] by rw [h.fluidTicksToRun]; rfl
  blockEvents := h.blockEvents
  randomTickSpeed := h.randomTickSpeed
  tickers := h.tickers

/-- A game tick of a level of the class is its block entity phase: every ticker in turn. -/
theorem step_eq (h : Depot l) :
    rules.step l = endPhase ((beginPhase (started l)).blockEntityTickers.foldl
      (fun l p => (tickOne p (rules.env maxDepth) l).2) (beginPhase (started l))) := by
  rw [Rules.step, Rules.run, ReaderT.run, StateT.run,
    tick_of_idle l h.ticks h.ticksToRun h.fluidTicks h.fluidTicksToRun h.blockEvents
      h.inner.noEntities h.randomTickSpeed,
    tickBlockEntities_apply, forM_apply]

/-- **A game tick commutes with the time shift on the levels of the class, and keeps them in
the class.** The shift is `Level.shiftStamped`, which moves the time stamps of the hoppers
with the game time. -/
theorem step_shiftStamped (h : Depot l) (dt dc : ℕ) :
    rules.step (l.shiftStamped dt dc) = (rules.step l).shiftStamped dt dc ∧
      Depot (rules.step l) := by
  have := h.worldOK
  rw [step_eq h, step_eq (h.shiftStamped dt dc), started_shiftStamped]
  have hI : Inner l.world (beginPhase (started l)) :=
    ⟨h.inner.world, h.inner.cells, h.inner.kinds, h.inner.noEntities⟩
  obtain ⟨k1, k2, bes, tbe, k3⟩ := tickAll_phase (w := l.world) (dt := dt) (dc := dc)
    (beginPhase (started l)).blockEntityTickers h.tickers _ hI
  refine ⟨congrArg endPhase k1, ?_⟩
  rw [k3] at k2 ⊢
  exact
    { worldOK := h.worldOK
      inner := ⟨k2.world, k2.cells, k2.kinds, k2.noEntities⟩
      ticks := h.ticks
      ticksToRun := h.ticksToRun
      fluidTicks := h.fluidTicks
      fluidTicksToRun := h.fluidTicksToRun
      blockEvents := h.blockEvents
      randomTickSpeed := h.randomTickSpeed
      tickers := fun p hp => h.tickers p (by simpa [endPhase, beginPhase, started] using hp) }

/-- A game tick of a level of the class gives a level of the class. -/
theorem step (h : Depot l) : Depot (rules.step l) := (h.step_shiftStamped 0 0).2

/-- **A game tick of a level of the class changes no block.** -/
theorem world_step (h : Depot l) : (rules.step l).world = l.world := by
  have := h.worldOK
  have hI : Inner l.world (beginPhase (started l)) :=
    ⟨h.inner.world, h.inner.cells, h.inner.kinds, h.inner.noEntities⟩
  obtain ⟨-, -, bes, tbe, k3⟩ := tickAll_phase (w := l.world) (dt := 0) (dc := 0)
    (beginPhase (started l)).blockEntityTickers h.tickers _ hI
  rw [step_eq h, k3]
  rfl

/-- Any number of game ticks of a level of the class gives a level of the class. -/
theorem steps (h : Depot l) (n : ℕ) : Depot (rules.steps n l) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Rules.steps_add]
    exact ih.step

/-- Any number of game ticks of a level of the class changes no block. -/
theorem world_steps (h : Depot l) (n : ℕ) : (rules.steps n l).world = l.world := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : rules.steps 1 (rules.steps n l) = rules.step (rules.steps n l) := rfl
    rw [Rules.steps_add, e, world_step (h.steps n), ih]

/-- The blocks of a level of the class stay where they are for ever. -/
theorem blockAt_steps (h : Depot l) (n : ℕ) (p : Pos) :
    (rules.steps n l).blockAt p = l.blockAt p :=
  congrArg (fun w : World => w.blockAt p) (h.world_steps n)

/-! ### Clocks of hoppers for ever -/

variable {period dc : ℕ}

/-- **A clock of hoppers runs for ever.** If `period` game ticks take the level `l` of the
class to itself, shifted (a cycle certificate `Rules.CycleStamped`), then `k` periods take it
to itself shifted `k` times, for every `k`. -/
theorem steps_cycleStamped (hc : rules.CycleStamped l period dc) (hl : Depot l) (k : ℕ) :
    rules.steps (k * period) l = l.shiftStamped (k * period) (k * dc) := by
  have h := rules.periodic_of_commute (fun l : Level => l.shiftStamped period dc) hc
    (fun k i _ => by
      rw [Rules.iterate_shiftStamped, Rules.iterate_shiftStamped]
      exact ((hl.steps i).step_shiftStamped _ _).1) k
  rwa [Rules.iterate_shiftStamped] at h

/-- **A clock of hoppers after any number of game ticks**: the level after `n` game ticks is
the level after `n % period` game ticks, moved on in time by the whole periods. -/
theorem steps_cycleStamped_mod (hc : rules.CycleStamped l period dc) (hl : Depot l) (n : ℕ) :
    rules.steps n l =
      (rules.steps (n % period) l).shiftStamped ((n / period) * period) ((n / period) * dc) := by
  have h : rules.steps ((n / period) * period + n % period) l =
      (rules.steps (n % period) l).shiftStamped ((n / period) * period)
        ((n / period) * dc) := by
    rw [Rules.steps_add, steps_cycleStamped hc hl]
    exact rules.steps_commute
      (fun L : Level => L.shiftStamped ((n / period) * period) ((n / period) * dc))
      (m := n % period) (fun i _ => ((hl.steps i).step_shiftStamped _ _).1) (n % period) le_rfl
  rwa [Nat.div_add_mod'] at h

/-- The blocks of a clock of hoppers repeat for ever. -/
theorem blockAt_steps_cycleStamped (hc : rules.CycleStamped l period dc) (hl : Depot l) (n : ℕ)
    (p : Pos) : (rules.steps n l).blockAt p = (rules.steps (n % period) l).blockAt p := by
  rw [steps_cycleStamped_mod hc hl n]
  rfl

/-- The slots of the containers of a clock of hoppers repeat for ever. -/
theorem containerItems_steps_cycleStamped (hc : rules.CycleStamped l period dc) (hl : Depot l)
    (n : ℕ) (p : Pos) :
    (rules.steps n l).containerItems p = (rules.steps (n % period) l).containerItems p := by
  rw [steps_cycleStamped_mod hc hl n]
  exact bind_items_shiftStamped _ _ _ p

/-- The number of items in the hoppers of a clock of hoppers repeats for ever. -/
theorem itemCount_steps_cycleStamped (hc : rules.CycleStamped l period dc) (hl : Depot l)
    (n : ℕ) (p : Pos) :
    (rules.steps n l).itemCount p = (rules.steps (n % period) l).itemCount p := by
  rw [steps_cycleStamped_mod hc hl n, Level.itemCount_shiftStamped]

/-- A clock of hoppers never reaches a bound of the model, if it does not in one period. -/
theorem overflow_steps_cycleStamped (hc : rules.CycleStamped l period dc) (hl : Depot l)
    (n : ℕ) : (rules.steps n l).overflow = (rules.steps (n % period) l).overflow := by
  rw [steps_cycleStamped_mod hc hl n]
  rfl

end Depot

/-- **A clock of hoppers, read off its run.** If the certificate starts after game tick `k`
of a schedule that has no input in the period after it, the level `n` game ticks later is the
level after game tick `k + n % period` of the run, moved on in time by the whole periods. -/
theorem Depot.steps_cycleStamped_take {s : Schedule} {c : Level} {k period dc : ℕ}
    (hc : rules.CycleStamped (rules.runSchedule (s.take k) c) period dc)
    (hl : Depot (rules.runSchedule (s.take k) c)) (hp : 0 < period)
    (hidle : s.idleBetween k period = true) (n : ℕ) :
    rules.steps n (rules.runSchedule (s.take k) c) =
      (rules.runSchedule (s.take (k + n % period)) c).shiftStamped ((n / period) * period)
        ((n / period) * dc) := by
  rw [Depot.steps_cycleStamped_mod hc hl n, steps_take c hidle (Nat.le_of_lt (Nat.mod_lt n hp))]

/-! ### Deciding that a level is of the class -/

/-- What `depot` asks of a block of the level. -/
def blockCheck (l : Level) (e : Pos × Block) : Bool :=
  decide ((l.blockEntities e.1).bind beKind = kindOf e.2) &&
    ((kindOf e.2).isSome || !e.2.hasBlockEntity) && !e.2.is .comparator && !e.2.is .composter

/-- What `depot` asks of a block entity of the level. -/
def beCheck (l : Level) (e : Pos × BlockEntity) : Bool :=
  kindBE e.2 && decide (beKind e.2 = kindOf (l.world.blockAt e.1))

/-- The decidable form of `Depot`. -/
def depot (l : Level) : Bool :=
  l.world.cells.toList.all (blockCheck l) && l.blockEntities.toList.all (beCheck l) &&
    l.entities.isEmpty && l.ticks.isEmpty && l.ticksToRun.isEmpty && l.fluidTicks.isEmpty &&
    l.fluidTicksToRun.isEmpty && l.blockEvents.isEmpty && decide (l.randomTickSpeed = 0) &&
    (l.blockEntityTickers ++ l.pendingBlockEntityTickers).all fun p =>
      decide (kindOf (l.world.blockAt p) = some .hopper)

theorem blockAt_eq_getD (w : World) (p : Pos) : w.blockAt p = (w.cells p).getD .AIR := rfl

theorem Depot.of_depot {l : Level} (h : depot l = true) : Depot l := by
  simp only [depot, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  -- what is known of the block at a cell
  have hblock : ∀ p, ((l.world.cells p = none → (l.blockEntities p).bind beKind = none) ∧
      (l.world.blockAt p).is .comparator = false ∧ (l.world.blockAt p).is .composter = false ∧
      (kindOf (l.world.blockAt p) = none → (l.world.blockAt p).hasBlockEntity = false)) ∧
      (∀ b, l.world.cells p = some b → (l.blockEntities p).bind beKind = kindOf b) := by
    intro p
    cases hc : l.world.cells p with
    | none =>
      have e : l.world.blockAt p = .AIR :=
        (blockAt_eq_getD _ p).trans (congrArg (fun o => Option.getD o Block.AIR) hc)
      rw [e]
      refine ⟨⟨fun _ => ?_, rfl, rfl, fun _ => rfl⟩, fun b hb => nomatch hb⟩
      cases hb : l.blockEntities p with
      | none => rfl
      | some be =>
        have hm := List.all_eq_true.1 h2 (p, be) ((PosMap.mem_toList_iff _ _ _).2 hb)
        simp only [beCheck, Bool.and_eq_true, decide_eq_true_eq] at hm
        exact hm.2.trans (by rw [e]; rfl)
    | some b =>
      have e : l.world.blockAt p = b :=
        (blockAt_eq_getD _ p).trans (congrArg (fun o => Option.getD o Block.AIR) hc)
      have hm := List.all_eq_true.1 h1 (p, b) ((PosMap.mem_toList_iff _ _ _).2 hc)
      simp only [blockCheck, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
        Bool.not_eq_true'] at hm
      obtain ⟨⟨⟨m1, m2⟩, m3⟩, m4⟩ := hm
      rw [e]
      refine ⟨⟨(fun hn => nomatch hn), m3, m4, fun hk => ?_⟩, fun b' hb' => ?_⟩
      · rcases m2 with m2 | m2
        · rw [hk] at m2
          exact absurd m2 Bool.false_ne_true
        · exact m2
      · cases hb'
        exact m1
  have hcell : ∀ p, (l.blockEntities p).bind beKind = kindOf (l.world.blockAt p) := by
    intro p
    cases hc : l.world.cells p with
    | none =>
      have e : l.world.blockAt p = .AIR :=
        (blockAt_eq_getD _ p).trans (congrArg (fun o => Option.getD o Block.AIR) hc)
      rw [e]
      exact (hblock p).1.1 hc
    | some b =>
      have e : l.world.blockAt p = b :=
        (blockAt_eq_getD _ p).trans (congrArg (fun o => Option.getD o Block.AIR) hc)
      rw [e]
      exact (hblock p).2 b hc
  have hkind : ∀ p, OptKind (l.blockEntities p) := by
    intro p
    cases hb : l.blockEntities p with
    | none => rfl
    | some be =>
      have hm := List.all_eq_true.1 h2 (p, be) ((PosMap.mem_toList_iff _ _ _).2 hb)
      simp only [beCheck, Bool.and_eq_true, decide_eq_true_eq] at hm
      exact hm.1
  exact
    { worldOK :=
        ⟨fun p => (hblock p).1.2.1, fun p => (hblock p).1.2.2.1, fun p => (hblock p).1.2.2.2⟩
      inner := ⟨rfl, hcell, hkind, h3⟩
      ticks := h4
      ticksToRun := h5
      fluidTicks := h6
      fluidTicksToRun := h7
      blockEvents := h8
      randomTickSpeed := h9
      tickers := fun p hp => by
        have hm := List.all_eq_true.1 h10 p hp
        simpa using hm }

/-! ### What a comparator reads from a container -/

/-- The slots of a container do not depend on the time stamps. -/
theorem containerItems_shiftStamped (l : Level) (dt dc : ℕ) (p : Pos) :
    (l.shiftStamped dt dc).containerItems p = l.containerItems p :=
  bind_items_shiftStamped l dt dc p

/-- **The signal of the block entity at `p`**, as a comparator reads it from any block entity
with slots: a hopper, a barrel, a dropper, a dispenser
(`getRedstoneSignalFromBlockEntity`). It is the same on a level and on the shifted level, for
every level. -/
theorem redstoneSignalAt_shiftStamped (l : Level) (dt dc : ℕ) (p : Pos) :
    redstoneSignalAt (l.shiftStamped dt dc) p = redstoneSignalAt l p := by
  unfold redstoneSignalAt
  rw [bind_items_shiftStamped]

/-- **The signal of a container, a double chest included**, is the same on a level and on the
shifted level, for every level. -/
theorem redstoneSignal_items_shiftStamped (l : Level) (dt dc : ℕ) (c : ContainerRef) :
    redstoneSignal (c.items (l.shiftStamped dt dc)) = redstoneSignal (c.items l) := by
  rw [items_shiftStamped]

end ShiftInvariant

assert_standard_axioms ShiftInvariant.Stamped.pushItemsTick_inv
assert_standard_axioms ShiftInvariant.Stamped.tryMoveInItem_inv
assert_standard_axioms ShiftInvariant.Depot.step_shiftStamped
assert_standard_axioms ShiftInvariant.Depot.steps
assert_standard_axioms ShiftInvariant.Depot.blockAt_steps
assert_standard_axioms ShiftInvariant.Depot.steps_cycleStamped
assert_standard_axioms ShiftInvariant.Depot.steps_cycleStamped_mod
assert_standard_axioms ShiftInvariant.Depot.steps_cycleStamped_take
assert_standard_axioms ShiftInvariant.Depot.blockAt_steps_cycleStamped
assert_standard_axioms ShiftInvariant.Depot.containerItems_steps_cycleStamped
assert_standard_axioms ShiftInvariant.Depot.itemCount_steps_cycleStamped
assert_standard_axioms ShiftInvariant.Depot.overflow_steps_cycleStamped
assert_standard_axioms ShiftInvariant.Depot.of_depot
assert_standard_axioms ShiftInvariant.redstoneSignalAt_shiftStamped
assert_standard_axioms ShiftInvariant.redstoneSignal_items_shiftStamped

end Redstone
