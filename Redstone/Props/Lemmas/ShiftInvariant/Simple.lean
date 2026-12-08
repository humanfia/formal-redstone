import Redstone.Props.Lemmas.ShiftInvariant.Basic

/-!
# The time shift: lamp, copper bulb, lever, button, observer, note block

The reactions of the redstone lamp and the copper bulbs (`Component.Lamp`), the lever
(`Component.Lever`), the buttons (`Component.Button`), the observer (`Component.Observer`) and
the note block (`Component.NoteBlock`) commute with the time shift. None of them reads a clock.
What they do with time is schedule ticks and ask whether one is waiting, which the shift
respects; the note block draws a random number for the seed of its sound and drops it.

A game tick never uses a lever or a button: the reactions proved here are the ones a game tick
can reach (a button that is released by its scheduled tick, and what both do when the block
they are attached to goes away).
-/

namespace Redstone

namespace ShiftInvariant

open Level Component

shift_invariant_opaque

variable {K : Kinds} {m : Bool} {dt dc : ℕ}

/-! ### The redstone lamp -/

theorem allowed_lamp (s : Blocks.RedstoneLamp) : allowed K (.redstoneLamp s) = true := rfl

theorem behOK_lamp (s : Blocks.RedstoneLamp) : BehOK K m dt dc (Lamp.lamp s) :=
  { behOK_inert (allowed_lamp s) with
    neighborChanged := fun p _ _ _ => by
      change InvM K m dt dc T (do
        if (s.lit != (← Level.hasNeighborSignal p)) = true then
          if s.lit = true then Level.scheduleTick p .redstone_lamp 4
          else discard <| Level.setBlock p (.redstoneLamp { s with lit := true }) 2)
      inv [hasNeighborSignal_inv p, scheduleTick_inv _ _ _ _, setBlock_inv p (allowed_lamp _) _ _]
    tick := fun p => by
      intro _
      change InvM K m dt dc T (do
        if (s.lit && !(← Level.hasNeighborSignal p)) = true then
          discard <| Level.setBlock p (.redstoneLamp { s with lit := false }) 2)
      inv [hasNeighborSignal_inv p, setBlock_inv p (allowed_lamp _) _ _] }

/-! ### The copper bulbs -/

theorem bulb_checkAndFlip_inv {mk : Bool → Bool → Block} (hmk : ∀ a b, allowed K (mk a b) = true)
    (lit powered : Bool) (p : Pos) [At K none p] : InvM K m dt dc T (Lamp.checkAndFlip mk lit powered p) := by
  unfold Lamp.checkAndFlip
  inv [hasNeighborSignal_inv p, setBlock_inv p (hmk _ _) _ _]

theorem behOK_bulb {mk : Bool → Bool → Block} (hmk : ∀ a b, allowed K (mk a b) = true)
    (lit powered : Bool) : BehOK K m dt dc (Lamp.bulb mk lit powered) :=
  { behOK_inert (hmk lit powered) with
    analogSignal := fun _ _ _ _ => rfl
    onPlace := fun p _ _ _ =>
      InvM.ite (fun _ => bulb_checkAndFlip_inv hmk lit powered p) fun _ => InvM.pure trivial
    neighborChanged := fun p _ _ _ => bulb_checkAndFlip_inv hmk lit powered p }

/-! ### The lever -/

theorem allowed_lever (s : Blocks.Lever) : allowed K (.lever s) = true := rfl

theorem lever_updateNeighbours_inv (s : Blocks.Lever) (p : Pos) :
    InvM K m dt dc T (Lever.updateNeighbours s p) := by
  unfold Lever.updateNeighbours
  inv [updateNeighborsAt_inv _ _]

theorem lever_pull_inv (s : Blocks.Lever) (p : Pos) [At K none p] : InvM K m dt dc T (Lever.pull s p) := by
  unfold Lever.pull
  dsimp only
  inv [setBlock_inv p (allowed_lever _) _ _, lever_updateNeighbours_inv _ p, gameEvent_inv _ _ _]

theorem behOK_lever (s : Blocks.Lever) : BehOK K m dt dc (Lever.behaviour (.lever s)) :=
  { behOK_inert (allowed_lever s) with
    signal := fun _ _ _ _ => rfl
    directSignal := fun _ _ _ _ => rfl
    affectNeighborsAfterRemoval := fun p _ _ =>
      InvM.ite (fun _ => lever_updateNeighbours_inv s p) fun _ => InvM.pure trivial
    updateShape := fun _ _ _ _ _ _ => InvM.get_bind' fun _ _ _ =>
      ⟨by simp only [Lever.canSurvive, Level.supportAttrs_shiftR_apply]; rfl,
        InvM.ite (fun _ => InvM.pure rfl) fun _ => InvM.pure (allowed_lever s)⟩
    useWithoutItem := fun p _ _ => by
      change InvM K m dt dc T (do
        Lever.pull s p
        return true)
      inv [lever_pull_inv s p] }

/-! ### The buttons -/

theorem allowed_button (id : Blocks.Button.Id) (s : Blocks.Button) :
    allowed K (.button id s) = true := rfl

theorem button_updateNeighbours_inv (id : Blocks.Button.Id) (s : Blocks.Button) (p : Pos) :
    InvM K m dt dc T (Button.updateNeighbours id s p) := by
  unfold Button.updateNeighbours
  inv [updateNeighborsAt_inv _ _]

theorem button_checkPressed_inv (id : Blocks.Button.Id) (s : Blocks.Button) (p : Pos) [At K none p] :
    InvM K m dt dc T (Button.checkPressed id s p) := by
  unfold Button.checkPressed
  refine InvM.get_bind' fun l g hl => ⟨rfl, ?_⟩
  inv [setBlock_inv p (allowed_button _ _) _ _, button_updateNeighbours_inv id s p,
    gameEvent_inv _ _ _, scheduleTick_inv _ _ _ _]

theorem button_press_inv (id : Blocks.Button.Id) (s : Blocks.Button) (p : Pos) [At K none p]
    (byPlayer : Bool) : InvM K m dt dc T (Button.press id s p byPlayer) := by
  unfold Button.press
  inv [setBlock_inv p (allowed_button _ _) _ _, button_updateNeighbours_inv id s p,
    scheduleTick_inv _ _ _ _, gameEvent_inv _ _ _]

theorem behOK_button (id : Blocks.Button.Id) (s : Blocks.Button) :
    BehOK K m dt dc (Button.button id s) :=
  { behOK_inert (allowed_button id s) with
    signal := fun _ _ _ _ => rfl
    directSignal := fun _ _ _ _ => rfl
    affectNeighborsAfterRemoval := fun p _ _ =>
      InvM.ite (fun _ => button_updateNeighbours_inv id s p) fun _ => InvM.pure trivial
    tick := fun p => fun _ =>
      InvM.ite (fun _ => button_checkPressed_inv id s p) fun _ => InvM.pure trivial
    updateShape := fun _ _ _ _ _ _ => InvM.get_bind' fun _ _ _ =>
      ⟨by simp only [Button.canSurvive, Level.supportAttrs_shiftR_apply]; rfl,
        InvM.ite (fun _ => InvM.pure rfl) fun _ => InvM.pure (allowed_button id s)⟩
    useWithoutItem := fun p _ _ => by
      change InvM K m dt dc T (do
        if !s.powered then Button.press id s p (byPlayer := true)
        return true)
      dsimp only
      inv [button_press_inv id s p _] }

/-! ### The observer -/

theorem allowed_observer (s : Blocks.Observer) : allowed K (.observer s) = true := rfl

theorem observer_updateNeighborsInFront_inv (s : Blocks.Observer) (p : Pos) :
    InvM K m dt dc T (Observer.updateNeighborsInFront s p) := by
  unfold Observer.updateNeighborsInFront
  inv [neighborChanged_inv _ _, updateNeighborsAtExceptFromFacing_inv _ _ _]

theorem observer_startSignal_inv (p : Pos) : InvM K m dt dc T (Observer.startSignal p) := by
  unfold Observer.startSignal
  refine InvM.get_bind' fun l g hl =>
    ⟨by simp only [Level.hasScheduledTick_shiftR], ?_⟩
  inv [scheduleTick_inv _ _ _ _]

attribute [local irreducible] Observer.updateNeighborsInFront Observer.startSignal

theorem observer_tick_inv (s : Blocks.Observer) (p : Pos) [At K none p] :
    InvM K m dt dc T (Observer.tick s p) := by
  unfold Observer.tick
  inv [setBlock_inv p (allowed_observer _) _ _, scheduleTick_inv _ _ _ _,
    observer_updateNeighborsInFront_inv _ p]

theorem observer_onPlace_inv (s : Blocks.Observer) (p : Pos) [At K none p] (oldState : Block) :
    InvM K m dt dc T (Observer.onPlace s p oldState) := by
  unfold Observer.onPlace
  refine InvM.ite (fun _ => ?_) fun _ => InvM.pure trivial
  refine InvM.get_bind' fun l g hl =>
    ⟨by simp only [Level.hasScheduledTick_shiftR], ?_⟩
  inv [setBlock_inv p (allowed_observer _) _ _, observer_updateNeighborsInFront_inv _ p]

theorem observer_affectNeighborsAfterRemoval_inv (s : Blocks.Observer) (p : Pos) :
    InvM K m dt dc T (Observer.affectNeighborsAfterRemoval s p) := by
  unfold Observer.affectNeighborsAfterRemoval
  refine InvM.get_bind' fun l g hl =>
    ⟨by simp only [Level.hasScheduledTick_shiftR], ?_⟩
  inv [observer_updateNeighborsInFront_inv _ p]

theorem behOK_observer (s : Blocks.Observer) : BehOK K m dt dc (Observer.observer s) :=
  { behOK_inert (allowed_observer s) with
    signal := fun _ _ _ _ => rfl
    directSignal := fun _ _ _ _ => rfl
    tick := fun p => fun _ => observer_tick_inv s p
    updateShape := fun p d _ _ _ _ => by
      change InvM K m dt dc (fun b => allowed K b = true) (do
        if s.facing = d && !s.powered then Observer.startSignal p
        return Block.observer s)
      dsimp only
      inv [observer_startSignal_inv p]
    onPlace := fun p oldState _ _ => observer_onPlace_inv s p oldState
    affectNeighborsAfterRemoval := fun p _ _ => observer_affectNeighborsAfterRemoval_inv s p }

/-! ### The note block -/

theorem allowed_note (s : Blocks.Note) : allowed K (.note s) = true := rfl

theorem note_playNote_inv (s : Blocks.Note) (p : Pos) :
    InvM K m dt dc T (NoteBlock.playNote s p) := by
  unfold NoteBlock.playNote
  inv [getBlock_inv _, blockEvent_inv _ _ _ _, gameEvent_inv _ _ _]

theorem note_triggerEvent_inv (s : Blocks.Note) : InvM K m dt dc T (NoteBlock.triggerEvent s) := by
  unfold NoteBlock.triggerEvent NoteBlock.drawLong
  have hm := InvM.modify_random (K := K) (m := m) (dt := dt) (dc := dc)
    (fun r => ((r.next 32).2.next 32).2)
  inv [hm]

attribute [local irreducible] NoteBlock.playNote NoteBlock.triggerEvent

theorem behOK_note (s : Blocks.Note) : BehOK K m dt dc (NoteBlock.behaviour (.note s)) :=
  { behOK_inert (allowed_note s) with
    updateShape := fun p d _ _ _ _ =>
      InvM.ite
        (fun _ => InvM.get_bind' fun _ _ _ => ⟨rfl, InvM.pure (allowed_note _)⟩)
        fun _ => InvM.pure (allowed_note s)
    neighborChanged := fun p _ _ _ => by
      change InvM K m dt dc T (do
        let signal ← Level.hasNeighborSignal p
        if (signal != s.powered) = true then
          if signal = true then NoteBlock.playNote s p
          discard <| Level.setBlock p (.note { s with powered := signal }))
      inv [hasNeighborSignal_inv p, note_playNote_inv s p, setBlock_inv p (allowed_note _) _ _]
    triggerEvent := fun _ _ _ _ => note_triggerEvent_inv s
    useWithoutItem := fun p _ _ => by
      change InvM K m dt dc T (do
        NoteBlock.use s p
        return true)
      unfold NoteBlock.use
      dsimp only
      inv [setBlock_inv p (allowed_note _) _ _, note_playNote_inv _ p] }

end ShiftInvariant

end Redstone
