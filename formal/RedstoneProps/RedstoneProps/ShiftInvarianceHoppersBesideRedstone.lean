import RedstoneProps.ShiftInvarianceHoppersBesideRedstone.JointContainer
import RedstoneProps.ShiftInvarianceWithHoppers

/-!
# A game tick commutes with the time shift where containers stand next to redstone that reacts

`formal/RedstoneProps/RedstoneProps/ShiftInvariance.lean` proves that a game tick commutes with the
time shift on levels of redstone components without containers (class `Calm`), and
`formal/RedstoneProps/RedstoneProps/ShiftInvarianceWithHoppers.lean` on levels of hoppers and
containers in which no other block reacts (class `Depot`). This file is about the levels in between,
which are the circuits that measure a container: an item sorter, a hopper under a comparator, a
hopper line that a torch locks.

## The class of levels

`ShiftInvariant.Joint K l`, for the kinds `K := Kinds.ofLevel l₀` of the level `l₀` the run
starts from. A level `l` is in the class if

* at every position where `l₀` has a **hopper, a chest or a barrel**, `l` has a block of the
  same kind, with its block entity (the chest holds no water);
* every other block is one of class `Calm`, **pistons excepted**: plain blocks, the block of
  redstone, repeaters, redstone torches, dust, comparators, observers, lamps, levers, buttons,
  copper bulbs, note blocks (`allowed`);
* every other block entity is that of a comparator (or that of a moving block that holds an
  allowed block, which no block of a level without pistons makes use of);
* the level has no entity, no scheduled fluid tick, no random ticks, and the game rule
  `block_drops` off.

`ShiftInvariant.joint` is the decidable form for a level between two game ticks, and
`Joint.of_joint` and `covered_of_joint` bring a checkpoint into the class
(`by circuit_decide`). Anything may be scheduled, the hoppers may be locked or not and hold
anything, and the comparators may read the containers.

## The theorems

**A game tick** (`Joint.step_shiftStamped`): for a level `l` of the class,
`rules.step (l.shiftStamped dt dc) = (rules.step l).shiftStamped dt dc`, and `rules.step l` is
of the class again. `Level.shiftStamped` is the time shift that also moves the game time every
hopper records. The statement is an equation of whole levels, the random number generator
included, and `Joint.step_upToRandom` is the statement for an arbitrary state of the
generator, up to that state: nothing in the class looks at a random number (a note block and
a barrel that closes draw one and drop it).

**For ever**, with a cycle certificate `Rules.CycleStamped`: `Joint.steps_cycleStamped`,
`steps_cycleStamped_mod`, `steps_cycleStamped_take` and the observations
`blockAt_steps_cycleStamped`, `containerItems_steps_cycleStamped`,
`itemCount_steps_cycleStamped`, `overflow_steps_cycleStamped`: the level after `n` game ticks
is the level after `n % period` game ticks, moved on in time. With a certificate
`Rules.CycleUpToRandom` the same up to the generator (`steps_cycleUpToRandom`, ...).

**Runs with inputs** (`Joint.runSchedule_shiftStamped`, `runSchedule_cycleStamped`): a
schedule that uses, sets or destroys blocks that are no containers commutes with the shift,
and a circuit under a periodic input does in a later round what it does in the first.

## What is left out, and what is in the way

* **Pistons next to containers.** A piston writes blocks to positions that the structure
  resolver computes (`Component.PistonMotion.resolve`). The class protects the cells of the
  containers by asking, of everything that writes a block, that the position holds no
  container; for a piston that is a statement about the resolver (every position it lists
  held a block that can be pushed or destroyed, or air, when it was read, and a container is
  none of these), which is proved in
  `formal/RedstoneProps/RedstoneProps/PistonResolverAvoidsContainers.lean`. A piston that retracts
  also removes the block in front of it without the resolver, and which piston does so, facing
  where, depends on the queue of block events, which the class does not describe (the top of
  `PistonResolve.lean` says how this goes wrong). So kinds with pistons still have no containers
  (`Kinds.solid`), and Etho's hopper clock, which moves a block of redstone over two hoppers with
  two pistons, is in no class.
* **Droppers and dispensers.** Their reactions are not followed (`NoDispensers`). A dropper
  that fires picks the slot by a random number, so with more than one filled slot only the
  statement with the same generator on both sides can hold; a dispenser, and a dropper that
  faces no container, throw an entity.
* **A player who opens a container**, items as entities, minecarts, and the containers that
  are neither a hopper, a chest nor a barrel.
-/

namespace Redstone

open Component Component.Container Component.Hopper QuiescentBE

namespace ShiftInvariant

open Stamped (kindOf beKind stampH refOK OptRef items_shiftStamped hasChestEntity_shiftStamped
  bind_items_shiftStamped)

namespace Mixed

open Level

section Behaviours

variable {K : Kinds} {m : Bool} {dt dc : ℕ}

/-! ### The hopper -/

theorem good_hopper (s : Blocks.Hopper) : Good K (.hopper s) := ⟨fun h => (by cases h), rfl⟩

/-- **A hopper is locked or unlocked**: the hopper in its other state is written over the
hopper, and the block entity stays. -/
theorem checkPoweredState_inv (s : Blocks.Hopper) (p : Pos) (hp : At K (some .hopper) p) :
    InvM K m dt dc T (checkPoweredState s p) := by
  unfold checkPoweredState
  have hs : ∀ e, Is K p (.hopper { s with enabled := e }) := fun e => ⟨hp.out, good_hopper _⟩
  inv [hasNeighborSignal_inv p, setBlock_is p (hs _) _ _]

theorem redstoneSignalAt_shiftR (l : Level) (g : JavaRandom) (p : Pos) :
    redstoneSignalAt (l.shiftR dt dc g) p = redstoneSignalAt l p :=
  redstoneSignalAt_shiftStamped l dt dc p

theorem behOKAt_hopper (s : Blocks.Hopper) :
    BehOKAt K m dt dc (some .hopper) (Hopper.behaviour (.hopper s)) where
  signal _ _ _ _ _ := rfl
  directSignal _ _ _ _ _ := rfl
  analogSignal l g p _ _ := redstoneSignalAt_shiftR l g p
  newBlockEntity h := nomatch h
  neighborChanged p _ _ hp := checkPoweredState_inv s p hp
  onPlace p _ _ hp :=
    InvM.ite (fun _ => checkPoweredState_inv s p hp) fun _ => InvM.pure trivial
  affectNeighborsAfterRemoval p _ _ := updateNeighbourForOutputSignal_inv p _
  updateShape _ _ _ _ _ hp := InvM.pure ⟨hp.out, good_hopper s⟩
  updateIndirectNeighbourShapes _ _ _ _ := InvM.pure trivial
  tick _ _ := InvM.pure trivial
  triggerEvent _ _ _ _ := InvM.pure trivial
  preRemoveSideEffects h := nomatch h
  blockEntityTick p _ := pushItemsTick_inv s p
  useWithoutItem h := nomatch h

/-! ### The counter of the players who have a container open -/

theorem openCount_shiftR (l : Level) (g : JavaRandom) (p : Pos) :
    openCount (l.shiftR dt dc g) p = openCount l p := by
  unfold openCount
  rw [Level.blockEntities_shiftR_apply]
  cases l.blockEntities p with
  | none => rfl
  | some be => cases be <;> rfl

theorem drawSoundPitch_inv : InvM K m dt dc T drawSoundPitch :=
  InvM.modify_random fun r => r.nextFloat24.2

theorem setOpenCount_inv (p : Pos) (n : ℤ) : InvM K m dt dc T (setOpenCount p n) :=
  modifyBE_inv p (withOpenCount n) (fun be => by cases be <;> rfl)
    (fun be h => by
      cases be <;> first
        | exact h
        | exact absurd h Bool.false_ne_true)
    (fun be => by cases be <;> rfl)

theorem onOpenOrClose_inv {state : Block} {p : Pos} (hs : Is K p state) (isOpen : Bool) :
    InvM K m dt dc T (onOpenOrClose state p isOpen) := by
  unfold onOpenOrClose
  split
  · rename_i s
    have hb : Is K p (.barrel { s with «open» := isOpen }) :=
      ⟨hs.kind, ⟨fun h => (by cases h), rfl⟩⟩
    inv [drawSoundPitch_inv, setBlock_is p hb _ _]
  · exact drawSoundPitch_inv
  · inv [drawSoundPitch_inv]

theorem openerCountChanged_inv (state : Block) (p : Pos) (previous current : ℤ) :
    InvM K m dt dc T (openerCountChanged state p previous current) := by
  unfold openerCountChanged
  jinv [blockEvent_inv _ _ _ _, updateNeighborsAt_inv _ _]

attribute [local irreducible] onOpenOrClose openerCountChanged setOpenCount

/-- **The scheduled tick of a chest or a barrel**: it looks whether a player still has the
container open. -/
theorem recheckOpeners_inv (p : Pos) : InvM K m dt dc T (recheckOpeners p) := by
  unfold recheckOpeners
  refine InvM.bind_be (fun o => by rcases o with _ | be <;> [rfl; (cases be <;> rfl)])
    fun o _ => ?_
  dsimp only
  refine InvM.ite (fun _ => InvM.pure trivial) fun _ => ?_
  refine InvM.bind (getBlock_inv p) fun state hstate => ?_
  refine InvM.get_bind' fun l g _ => ⟨by rw [openCount_shiftR], ?_⟩
  inv [onOpenOrClose_inv hstate _, gameEvent_inv _ _ _, setOpenCount_inv p _,
    openerCountChanged_inv state p _ _]

/-! ### The barrel -/

theorem good_barrel (s : Blocks.Barrel) : Good K (.barrel s) := ⟨fun h => (by cases h), rfl⟩

theorem behOKAt_barrel (s : Blocks.Barrel) :
    BehOKAt K m dt dc (some .barrel) (Container.behaviour (.barrel s)) where
  signal _ _ _ _ _ := rfl
  directSignal _ _ _ _ _ := rfl
  analogSignal l g p _ _ := redstoneSignalAt_shiftR l g p
  newBlockEntity h := nomatch h
  neighborChanged _ _ _ _ := InvM.pure trivial
  onPlace _ _ _ _ := InvM.pure trivial
  affectNeighborsAfterRemoval p _ _ := updateNeighbourForOutputSignal_inv p _
  updateShape _ _ _ _ _ hp := InvM.pure ⟨hp.out, good_barrel s⟩
  updateIndirectNeighbourShapes _ _ _ _ := InvM.pure trivial
  tick p _ := recheckOpeners_inv p
  triggerEvent _ _ _ _ := InvM.pure trivial
  preRemoveSideEffects h := nomatch h
  blockEntityTick _ _ := InvM.pure trivial
  useWithoutItem h := nomatch h

/-! ### The chest -/

/-- The double chest a chest belongs to does not depend on the time stamps, whether or not it
is asked for with the chests that are blocked. -/
theorem combine_shiftR' (l : Level) (g : JavaRandom) (state : Block) (p : Pos) (b : Bool) :
    combine (l.shiftR dt dc g) state p b = combine l state p b := by
  have h1 : ∀ t q, hasChestEntity (l.shiftR dt dc g) t q = hasChestEntity l t q :=
    fun t q => hasChestEntity_shiftStamped l dt dc t q
  have h2 : ∀ q, isChestBlockedAt (l.shiftR dt dc g) q = isChestBlockedAt l q := by
    intro q
    unfold isChestBlockedAt Container.isRedstoneConductor
    rw [Level.supportAttrs_shiftR_apply, Level.blockAt_shiftR_apply]
  simp only [combine, h1, h2, Level.blockAt_shiftR_apply]

/-- What a comparator reads from a chest. -/
theorem chest_analog_shiftR (self : Block) (l : Level) (g : JavaRandom) (p : Pos) :
    (match combine (l.shiftR dt dc g) self p false with
      | some container => redstoneSignal (container.items (l.shiftR dt dc g))
      | none => 0) =
      match combine l self p false with
      | some container => redstoneSignal (container.items l)
      | none => 0 := by
  rw [combine_shiftR']
  cases combine l self p false with
  | none => rfl
  | some c => exact congrArg redstoneSignal (items_shiftStamped c l dt dc)

/-- **The shape update of a chest** gives a chest again, with as much water as before. -/
theorem chestUpdateShape_chest (s : Blocks.Chest) (c : ChestState) (d : Direction)
    (neighbour : Block) :
    ∃ t, chestUpdateShape (.chest s) c d neighbour = .chest { s with «type» := t } := by
  have hself : ∀ t, withChestType t (.chest s) = .chest { s with «type» := t } := fun _ => rfl
  have hid : (Block.chest s) = .chest { s with «type» := s.type } := rfl
  unfold chestUpdateShape
  simp only [isCopperChest, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hself]
  (repeat' split) <;> first
    | exact ⟨_, rfl⟩
    | exact ⟨_, hid⟩

theorem good_chest {s : Blocks.Chest} (hw : s.waterlogged = false) (t : ChestType) :
    Good K (.chest { s with «type» := t }) :=
  ⟨fun h => (by cases h), (by
    change (!s.waterlogged) = true
    rw [hw]
    rfl)⟩

theorem behOKAt_chest (s : Blocks.Chest) (hw : s.waterlogged = false) :
    BehOKAt K m dt dc (some .chest) (Container.behaviour (.chest s)) := by
  have hc : Container.behaviour (.chest s) =
      Container.chest (.chest s) ⟨s.facing.toDirection, s.type, false, s.waterlogged⟩ := rfl
  rw [hc]
  exact
    { signal := fun _ _ _ _ _ => rfl
      directSignal := fun _ _ _ _ _ => rfl
      analogSignal := fun l g p _ _ => chest_analog_shiftR (.chest s) l g p
      newBlockEntity := fun h => nomatch h
      neighborChanged := fun _ _ _ _ => InvM.pure trivial
      onPlace := fun _ _ _ _ => InvM.pure trivial
      affectNeighborsAfterRemoval := fun p _ _ => updateNeighbourForOutputSignal_inv p _
      updateShape := fun p d _ neighbour _ hp => by
        change InvM K m dt dc (fun b => Is K p b) (do
          if s.waterlogged = true then Level.scheduleFluidTick p .water Fluid.water.tickDelay
          pure (chestUpdateShape (.chest s)
            ⟨s.facing.toDirection, s.type, false, s.waterlogged⟩ d neighbour))
        rw [hw]
        obtain ⟨t, ht⟩ := chestUpdateShape_chest s
          ⟨s.facing.toDirection, s.type, false, false⟩ d neighbour
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, ht]
        exact InvM.pure ⟨hp.out, good_chest hw t⟩
      updateIndirectNeighbourShapes := fun _ _ _ _ => InvM.pure trivial
      tick := fun p _ => recheckOpeners_inv p
      triggerEvent := fun p a _ _ => by
        change InvM K m dt dc T (do
          return ((← Level.getBlockEntity p).bind counted?).isSome && a = 1)
        jinv
      preRemoveSideEffects := fun h => nomatch h
      blockEntityTick := fun _ _ => InvM.pure trivial
      useWithoutItem := fun h => nomatch h }

end Behaviours

end Mixed

/-! ### The kinds that are covered -/

/-- The kinds have no dropper and no dispenser. -/
class NoDispensers (K : Kinds) : Prop where
  dropper : ∀ p, K.kind p ≠ some .dropper
  dispenser : ∀ p, K.kind p ≠ some .dispenser

/-- **Every block of a class with hoppers, chests and barrels has a behaviour whose reactions
commute with the shift.** -/
instance Covered.joint {K : Kinds} [h : NoDispensers K] : Covered K where
  behOK m dt dc b hb := by
    cases hk : kindOf b with
    | none => exact hk ▸ behOKAt_of_allowed (hb.ok hk)
    | some k =>
      cases b with
      | hopper s =>
        cases hk
        exact Mixed.behOKAt_hopper s
      | chest s =>
        cases hk
        have hw : s.waterlogged = false := by
          have := hb.dry
          change (!s.waterlogged) = true at this
          simpa using this
        exact Mixed.behOKAt_chest s hw
      | barrel s =>
        cases hk
        exact Mixed.behOKAt_barrel s
      | dropper s =>
        cases hk
        exact behOKAt_vacuous h.dropper _
      | dispenser s =>
        cases hk
        exact behOKAt_vacuous h.dispenser _
      | _ => cases hk

/-! ### The theorem -/

namespace Joint

variable {K : Kinds} [Covered K] {l : Level} {dt dc : ℕ}

attribute [local irreducible] Level.tick Rules.env maxDepth

/-- **A game tick commutes with the time shift on the levels of the class, and keeps them in
it.** The shift is the one that also moves the time stamps of the hoppers. -/
theorem step_shiftStamped (hl : Joint K l) :
    rules.step (l.shiftStamped dt dc) = (rules.step l).shiftStamped dt dc ∧
      Joint K (rules.step l) := by
  obtain ⟨⟨g', hg', h⟩, hc⟩ :=
    step_shiftR (m := false) (dt := dt) (dc := dc) hl l.random fun _ => rfl
  rw [hg' rfl] at h
  exact ⟨h, hc⟩

/-- **A game tick commutes with the time shift up to the state of the random number
generator, whatever that state is.** -/
theorem step_upToRandom (hl : Joint K l) (g : JavaRandom) :
    ∃ g', rules.step ((l.shiftStamped dt dc).withRandom g) =
      ((rules.step l).shiftStamped dt dc).withRandom g' := by
  obtain ⟨⟨g', -, h⟩, -⟩ :=
    step_shiftR (m := true) (dt := dt) (dc := dc) hl g fun h => nomatch h
  exact ⟨g', h⟩

/-! ### Circuits with a certificate `Rules.CycleStamped`, for ever -/

variable {period : ℕ}

/-- **A clock of the class runs for ever.** If `period` game ticks take the level `l` to
itself, shifted (a cycle certificate `Rules.CycleStamped`), then `k` periods take it to itself
shifted `k` times, for every `k`. -/
theorem steps_cycleStamped (hc : rules.CycleStamped l period dc) (hl : Joint K l) (k : ℕ) :
    rules.steps (k * period) l = l.shiftStamped (k * period) (k * dc) := by
  have h := rules.periodic_of_commute (fun l : Level => l.shiftStamped period dc) hc
    (fun k i _ => by
      rw [Rules.iterate_shiftStamped, Rules.iterate_shiftStamped]
      exact (step_shiftStamped (joint_steps hl i)).1) k
  rwa [Rules.iterate_shiftStamped] at h

/-- **After any number of game ticks**: the level after `n` game ticks is the level after
`n % period` game ticks, moved on in time by the whole periods. -/
theorem steps_cycleStamped_mod (hc : rules.CycleStamped l period dc) (hl : Joint K l) (n : ℕ) :
    rules.steps n l =
      (rules.steps (n % period) l).shiftStamped ((n / period) * period) ((n / period) * dc) := by
  have h : rules.steps ((n / period) * period + n % period) l =
      (rules.steps (n % period) l).shiftStamped ((n / period) * period)
        ((n / period) * dc) := by
    rw [Rules.steps_add, steps_cycleStamped hc hl]
    exact rules.steps_commute
      (fun L : Level => L.shiftStamped ((n / period) * period) ((n / period) * dc))
      (m := n % period) (fun i _ => (step_shiftStamped (joint_steps hl i)).1) (n % period)
      le_rfl
  rwa [Nat.div_add_mod'] at h

/-- The blocks repeat for ever. -/
theorem blockAt_steps_cycleStamped (hc : rules.CycleStamped l period dc) (hl : Joint K l)
    (n : ℕ) (p : Pos) :
    (rules.steps n l).blockAt p = (rules.steps (n % period) l).blockAt p := by
  rw [steps_cycleStamped_mod hc hl n]
  rfl

/-- The slots of the containers repeat for ever. -/
theorem containerItems_steps_cycleStamped (hc : rules.CycleStamped l period dc)
    (hl : Joint K l) (n : ℕ) (p : Pos) :
    (rules.steps n l).containerItems p = (rules.steps (n % period) l).containerItems p := by
  rw [steps_cycleStamped_mod hc hl n]
  exact bind_items_shiftStamped _ _ _ p

/-- The number of items in the hoppers repeats for ever. -/
theorem itemCount_steps_cycleStamped (hc : rules.CycleStamped l period dc) (hl : Joint K l)
    (n : ℕ) (p : Pos) :
    (rules.steps n l).itemCount p = (rules.steps (n % period) l).itemCount p := by
  rw [steps_cycleStamped_mod hc hl n, Level.itemCount_shiftStamped]

/-- The circuit never reaches a bound of the model, if it does not in one period. -/
theorem overflow_steps_cycleStamped (hc : rules.CycleStamped l period dc) (hl : Joint K l)
    (n : ℕ) : (rules.steps n l).overflow = (rules.steps (n % period) l).overflow := by
  rw [steps_cycleStamped_mod hc hl n]
  rfl

/-! ### Circuits with a certificate `Rules.CycleUpToRandom`, for ever -/

/-- **A clock of the class with a certificate up to the random number generator runs for
ever**: `i` game ticks after `k` periods the level is the level `i` game ticks into the first
period, shifted `k` times, up to the state of the generator. -/
theorem steps_cycleUpToRandom (hc : rules.CycleUpToRandom l period dc) (hl : Joint K l)
    (k i : ℕ) (hi : i ≤ period) :
    ∃ g, rules.steps (k * period + i) l =
      ((rules.steps i l).shiftStamped (k * period) (k * dc)).withRandom g :=
  rules.periodic_upToRandom hc (fun _ i _ g => step_upToRandom (joint_steps hl i) g) k i hi

/-- The level of such a clock after any number of game ticks. -/
theorem steps_cycleUpToRandom_mod (hc : rules.CycleUpToRandom l period dc) (hl : Joint K l)
    (hp : 0 < period) (n : ℕ) :
    ∃ g, rules.steps n l =
      ((rules.steps (n % period) l).shiftStamped ((n / period) * period)
        ((n / period) * dc)).withRandom g := by
  have h := steps_cycleUpToRandom hc hl (n / period) (n % period)
    (Nat.le_of_lt (Nat.mod_lt n hp))
  rwa [Nat.div_add_mod'] at h

/-- The blocks of such a clock repeat for ever. -/
theorem blockAt_steps_cycleUpToRandom (hc : rules.CycleUpToRandom l period dc)
    (hl : Joint K l) (hp : 0 < period) (n : ℕ) (p : Pos) :
    (rules.steps n l).blockAt p = (rules.steps (n % period) l).blockAt p := by
  obtain ⟨g, h⟩ := steps_cycleUpToRandom_mod hc hl hp n
  rw [h]
  rfl

/-- The slots of the containers of such a clock repeat for ever. -/
theorem containerItems_steps_cycleUpToRandom (hc : rules.CycleUpToRandom l period dc)
    (hl : Joint K l) (hp : 0 < period) (n : ℕ) (p : Pos) :
    (rules.steps n l).containerItems p = (rules.steps (n % period) l).containerItems p := by
  obtain ⟨g, h⟩ := steps_cycleUpToRandom_mod hc hl hp n
  rw [h]
  exact bind_items_shiftStamped (rules.steps (n % period) l) ((n / period) * period)
    ((n / period) * dc) p

/-- Such a clock never reaches a bound of the model, if it does not in one period. -/
theorem overflow_steps_cycleUpToRandom (hc : rules.CycleUpToRandom l period dc)
    (hl : Joint K l) (hp : 0 < period) (n : ℕ) :
    (rules.steps n l).overflow = (rules.steps (n % period) l).overflow := by
  obtain ⟨g, h⟩ := steps_cycleUpToRandom_mod hc hl hp n
  rw [h]
  rfl

/-! ### Runs with inputs -/

/-- **A run with inputs commutes with the time shift on the levels of the class, and keeps
them in it.** -/
theorem runSchedule_shiftStamped {s : Schedule} (hs : scheduleOKK K s = true) (hl : Joint K l) :
    rules.runSchedule s (l.shiftStamped dt dc) = (rules.runSchedule s l).shiftStamped dt dc ∧
      Joint K (rules.runSchedule s l) := by
  obtain ⟨⟨g', hg', h⟩, hc⟩ :=
    commutesK_runSchedule (m := false) (dt := dt) (dc := dc) hs l l.random hl fun _ => rfl
  rw [hg' rfl] at h
  exact ⟨h, hc⟩

/-- **A circuit of the class under a periodic input, for ever.** If the schedule `s` takes the
level `l` to itself, moved on in time, then `k` rounds of `s` followed by any schedule `t` take
`l` to where `t` alone takes it, moved on in time `k` times: what the circuit does in a later
round of the input is what it does in the first. -/
theorem runSchedule_cycleStamped {s : Schedule} (hs : scheduleOKK K s = true) (hl : Joint K l)
    (hc : rules.runSchedule s l = l.shiftStamped dt dc) (k : ℕ) {t : Schedule}
    (ht : scheduleOKK K t = true) :
    rules.runSchedule ((List.replicate k s).flatten ++ t) l =
      (rules.runSchedule t l).shiftStamped (k * dt) (k * dc) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, Rules.runSchedule_append, hc,
      (runSchedule_shiftStamped (scheduleOKK_append (scheduleOKK_repeat hs k) ht) hl).1, ih,
      Level.shiftStamped_shiftStamped, Nat.succ_mul, Nat.succ_mul]

end Joint

/-- **A circuit of the class, read off its run.** If the certificate starts after game tick
`k` of a schedule that has no input in the period after it, the level `n` game ticks later is
the level after game tick `k + n % period` of the run, moved on in time by the whole
periods. -/
theorem Joint.steps_cycleStamped_take {K : Kinds} [Covered K] {s : Schedule} {c : Level}
    {k period dc : ℕ} (hc : rules.CycleStamped (rules.runSchedule (s.take k) c) period dc)
    (hl : Joint K (rules.runSchedule (s.take k) c)) (hp : 0 < period)
    (hidle : s.idleBetween k period = true) (n : ℕ) :
    rules.steps n (rules.runSchedule (s.take k) c) =
      (rules.runSchedule (s.take (k + n % period)) c).shiftStamped ((n / period) * period)
        ((n / period) * dc) := by
  rw [Joint.steps_cycleStamped_mod hc hl n, steps_take c hidle (Nat.le_of_lt (Nat.mod_lt n hp))]

/-! ### Deciding that a level is of the class -/

/-- The kinds of a level: its hoppers, chests, barrels, droppers and dispensers, where they
are; no pistons. -/
def Kinds.ofLevel (l : Level) : Kinds :=
  ⟨fun p => kindOf (l.world.blockAt p), false, fun h => nomatch h⟩

/-- What `joint` asks of a block of the level: an allowed block that is no piston, or a
hopper, a chest without water or a barrel, with its block entity. -/
def jointBlock (l : Level) (e : Pos × Block) : Bool :=
  match kindOf e.2 with
  | none => allowed (Kinds.ofLevel l) e.2
  | some k =>
    waterFree e.2 && k != .dropper && k != .dispenser &&
      decide ((l.blockEntities e.1).bind beKind = some k)

/-- What `joint` asks of a block entity of the level: that of a container of the kind of its
block, or else that of a comparator. -/
def jointBE (l : Level) (e : Pos × BlockEntity) : Bool :=
  match kindOf (l.world.blockAt e.1) with
  | none => beOK (Kinds.ofLevel l) e.2
  | some k => decide (beKind e.2 = some k)

/-- The decidable form of `Joint (Kinds.ofLevel l) l`, for a level between two game ticks. -/
def joint (l : Level) : Bool :=
  l.world.cells.toList.all (jointBlock l) && l.blockEntities.toList.all (jointBE l) &&
    l.entities.isEmpty && l.fluidTicks.isEmpty && l.fluidTicksToRun.isEmpty &&
    decide (l.randomTickSpeed = 0 ∧ l.blockDrops = false) && l.updateStack.isEmpty &&
    l.updatesAdded.isEmpty

theorem jointBlock_at {l : Level} (h : joint l = true) (p : Pos) :
    jointBlock l (p, l.world.blockAt p) = true := by
  simp only [joint, Bool.and_eq_true] at h
  cases hc : l.world.cells p with
  | none =>
    have e : l.world.blockAt p = .AIR :=
      (blockAt_eq_getD _ p).trans (congrArg (fun o => Option.getD o Block.AIR) hc)
    rw [e]
    rfl
  | some b =>
    have e : l.world.blockAt p = b :=
      (blockAt_eq_getD _ p).trans (congrArg (fun o => Option.getD o Block.AIR) hc)
    rw [e]
    exact List.all_eq_true.1 h.1.1.1.1.1.1.1 (p, b) ((PosMap.mem_toList_iff _ _ _).2 hc)

/-- A block that is no container of the five kinds holds no water in the sense of
`waterFree`. -/
theorem waterFree_of_kindOf {b : Block} (h : kindOf b = none) : waterFree b = true := by
  cases b <;> first
    | rfl
    | cases h

theorem Joint.of_joint {l : Level} (h : joint l = true) : Joint (Kinds.ofLevel l) l := by
  have hb := jointBlock_at h
  simp only [joint, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨-, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨fun p => ⟨rfl, ?_⟩, h3, fun p => ⟨fun hk => ?_, fun k hk => ?_⟩, h4, h5, h6, ?_, ?_⟩
  · have hp := hb p
    unfold jointBlock at hp
    dsimp only at hp
    cases hk : kindOf (l.world.blockAt p) with
    | none =>
      rw [hk] at hp
      exact ⟨fun _ => hp, waterFree_of_kindOf hk⟩
    | some k =>
      rw [hk] at hp
      simp only [Bool.and_eq_true] at hp
      exact ⟨fun h0 => absurd (hk.symm.trans h0) (by simp), hp.1.1.1⟩
  · cases hbe : l.blockEntities p with
    | none => rfl
    | some be =>
      have hm := List.all_eq_true.1 h2 (p, be) ((PosMap.mem_toList_iff _ _ _).2 hbe)
      unfold jointBE at hm
      dsimp only at hm
      have hk' : kindOf (l.world.blockAt p) = none := hk
      rw [hk'] at hm
      exact hm
  · have hp := hb p
    unfold jointBlock at hp
    dsimp only at hp
    have hk' : kindOf (l.world.blockAt p) = some k := hk
    rw [hk'] at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have h1 := hp.2
    cases hbe : l.blockEntities p with
    | none =>
      rw [hbe] at h1
      cases h1
    | some be =>
      rw [hbe] at h1
      exact ⟨be, rfl, h1⟩
  · rw [h7]
    exact updOK_nil
  · rw [h8]
    exact updOK_nil

/-- A level that `joint` accepts has no dropper and no dispenser. -/
theorem noDispensers_of_joint {l : Level} (h : joint l = true) :
    NoDispensers (Kinds.ofLevel l) := by
  have hb := jointBlock_at h
  have key : ∀ p k, kindOf (l.world.blockAt p) = some k → k ≠ .dropper ∧ k ≠ .dispenser := by
    intro p k hk
    have hp := hb p
    unfold jointBlock at hp
    dsimp only at hp
    rw [hk] at hp
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
    exact ⟨hp.1.1.2, hp.1.2⟩
  exact ⟨fun p hk => (key p _ hk).1 rfl, fun p hk => (key p _ hk).2 rfl⟩

/-- The kinds of a level that `joint` accepts are covered. -/
theorem covered_of_joint {l : Level} (h : joint l = true) : Covered (Kinds.ofLevel l) :=
  haveI := noDispensers_of_joint h
  Covered.joint

end ShiftInvariant

assert_standard_axioms ShiftInvariant.Mixed.pushItemsTick_inv
assert_standard_axioms ShiftInvariant.Mixed.tryMoveInItem_inv
assert_standard_axioms ShiftInvariant.Mixed.behOKAt_hopper
assert_standard_axioms ShiftInvariant.Mixed.behOKAt_chest
assert_standard_axioms ShiftInvariant.Mixed.behOKAt_barrel
assert_standard_axioms ShiftInvariant.Joint.step_shiftStamped
assert_standard_axioms ShiftInvariant.Joint.step_upToRandom
assert_standard_axioms ShiftInvariant.Joint.steps_cycleStamped
assert_standard_axioms ShiftInvariant.Joint.steps_cycleStamped_mod
assert_standard_axioms ShiftInvariant.Joint.steps_cycleStamped_take
assert_standard_axioms ShiftInvariant.Joint.blockAt_steps_cycleStamped
assert_standard_axioms ShiftInvariant.Joint.containerItems_steps_cycleStamped
assert_standard_axioms ShiftInvariant.Joint.itemCount_steps_cycleStamped
assert_standard_axioms ShiftInvariant.Joint.overflow_steps_cycleStamped
assert_standard_axioms ShiftInvariant.Joint.steps_cycleUpToRandom
assert_standard_axioms ShiftInvariant.Joint.runSchedule_shiftStamped
assert_standard_axioms ShiftInvariant.Joint.runSchedule_cycleStamped
assert_standard_axioms ShiftInvariant.Joint.of_joint
assert_standard_axioms ShiftInvariant.covered_of_joint

end Redstone
