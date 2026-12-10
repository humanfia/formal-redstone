module

public import RedstoneCore.World.Level

/-!
# Block behaviours

In the game every block class overrides some of the methods of `BlockBehaviour`: what signal the
block emits, how it reacts when a neighbour changes, what it does on a scheduled tick, and so
on. `Behaviour` is the record of these methods for one block state. Each component of the model
defines the behaviour of its blocks, and `RedstoneCore.Mechanics.Dispatch` collects them into one
table.

The reactions run in the monad `M`: they read and change the `Level`, they can reach every
other block's behaviour through the environment `Env`, and they can fail. Failing means *out of
the subset* (`RedstoneCore.World.Level`, "Partiality"): a reaction fails exactly where the game would
do something the model does not reproduce exactly. The mutual recursion of the game (placing a
block calls the reactions of its neighbours, which may place blocks themselves) goes through
`Env`, whose behaviours are closed over a smaller environment, so the nesting depth is bounded;
reaching the bound fails too.

The `orientation` argument that the game passes with neighbour updates is omitted. It is only
used by the experimental redstone wire, which is not enabled.
-/

@[expose] public section

namespace Redstone

/-- The methods of `BlockBehaviour` (and of `Block` and `EntityBlock`) that the subset uses, for
one block state, with reactions running in the monad `m`. Positions are always the position of
the block itself. -/
structure BehaviourOf (m : Type → Type) where
  /-- `getSignal(state, level, pos, direction)`: the signal the block gives to its neighbour in
  direction `direction.opposite`; `direction` points from that neighbour to the block. -/
  signal : Level → Pos → Direction → Nat
  /-- The signal of the block as a source, whatever the direction (what
  `getBestOwnOrNeighbourSignal` adds for a signal source). -/
  ownSignal : Level → Pos → Nat
  /-- `getDirectSignal`: as `signal`, but only the strong power, which conductors pass on. -/
  directSignal : Level → Pos → Direction → Nat
  /-- `canSurvive`: the block can stay where it is. `none` when the answer depends on what the
  subset does not model (the faces of a moving block). -/
  canSurvive : Level → Pos → Option Bool
  /-- `newBlockEntity`: the block entity created with the block, if it has one. -/
  newBlockEntity : Option BlockEntity
  /-- `shouldChangedStateKeepBlockEntity(oldState)`. -/
  keepsBlockEntity : Block → Bool
  /-- `getTicker` is not null: the block's block entity is ticked every game tick. -/
  ticksBlockEntity : Bool
  /-- `neighborChanged(state, level, pos, block, orientation, movedByPiston)`. -/
  neighborChanged : Pos → BlockId → Bool → m Unit
  /-- `onPlace(state, level, pos, oldState, movedByPiston)`. -/
  onPlace : Pos → Block → Bool → m Unit
  /-- `affectNeighborsAfterRemoval(state, level, pos, movedByPiston)`. -/
  affectNeighborsAfterRemoval : Pos → Bool → m Unit
  /-- `updateShape(state, level, ticks, pos, direction, neighborPos, neighborState, random)`:
  returns the state the block should take. -/
  updateShape : Pos → Direction → Pos → Block → m Block
  /-- `updateIndirectNeighbourShapes(state, level, pos, flags, limit)`. -/
  updateIndirectNeighbourShapes : Pos → Nat → Nat → m Unit
  /-- `tick(state, level, pos, random)`: a scheduled tick. -/
  tick : Pos → m Unit
  /-- `triggerEvent(state, level, pos, a, b)`: a block event. -/
  triggerEvent : Pos → Int → Int → m Bool
  /-- `useWithoutItem(state, level, pos, player, hit)`: a player uses the block with an empty
  hand on the given face. Returns whether the block reacted. -/
  useWithoutItem : Pos → Direction → m Bool
  /-- `BlockEntity.preRemoveSideEffects(pos, state)`. -/
  preRemoveSideEffects : Pos → m Unit
  /-- The block entity's ticker (`BlockEntityTicker.tick`), run once per game tick when
  `ticksBlockEntity` holds. -/
  blockEntityTick : Pos → m Unit

/-- What a reaction can reach besides the level: the behaviour of every block, with the
reactions given as partial state transformers. -/
structure Env where
  block : Block → BehaviourOf (StateT Level Option)

/-- The monad of reactions: a reader of the environment over a state of the level that can
fail. Failure means out of the subset. -/
abbrev M := ReaderT Env (StateT Level Option)

/-- The behaviour of a block state, as components define it. -/
abbrev Behaviour := BehaviourOf M

/-- Leaves the subset: the game does something here that the model does not reproduce. -/
def outOfSubset {α : Type} : M α := failure

namespace Behaviour

/-- The behaviour of a block that does nothing: no signal, no reaction, and the block entity
the game creates for the block. It is the behaviour of `BlockBehaviour` itself, and the base
that components override. -/
def inert (self : Block) : Behaviour where
  signal _ _ _ := 0
  ownSignal _ _ := 0
  directSignal _ _ _ := 0
  canSurvive _ _ := some true
  newBlockEntity := BlockEntity.new? self.id
  keepsBlockEntity _ := false
  ticksBlockEntity := false
  neighborChanged _ _ _ := pure ()
  onPlace _ _ _ := pure ()
  affectNeighborsAfterRemoval _ _ := pure ()
  updateShape _ _ _ _ := pure self
  updateIndirectNeighbourShapes _ _ _ := pure ()
  tick _ := pure ()
  triggerEvent _ _ _ := pure false
  useWithoutItem _ _ := pure false
  preRemoveSideEffects _ := pure ()
  blockEntityTick _ := pure ()

/-- A behaviour that is not modelled yet: every reaction leaves the subset, and so does a
question about survival. Signals are those of `inert`. -/
def unmodelled (self : Block) : Behaviour :=
  { inert self with
    canSurvive := fun _ _ => none
    neighborChanged := fun _ _ _ => outOfSubset
    onPlace := fun _ _ _ => outOfSubset
    affectNeighborsAfterRemoval := fun _ _ => outOfSubset
    updateShape := fun _ _ _ _ => outOfSubset
    updateIndirectNeighbourShapes := fun _ _ _ => outOfSubset
    tick := fun _ => outOfSubset
    triggerEvent := fun _ _ _ => outOfSubset
    useWithoutItem := fun _ _ => outOfSubset
    preRemoveSideEffects := fun _ => outOfSubset
    blockEntityTick := fun _ => outOfSubset }

/-- Closes a behaviour over an environment. -/
def close (b : Behaviour) (env : Env) : BehaviourOf (StateT Level Option) where
  signal := b.signal
  ownSignal := b.ownSignal
  directSignal := b.directSignal
  canSurvive := b.canSurvive
  newBlockEntity := b.newBlockEntity
  keepsBlockEntity := b.keepsBlockEntity
  ticksBlockEntity := b.ticksBlockEntity
  neighborChanged p s m := (b.neighborChanged p s m).run env
  onPlace p o m := (b.onPlace p o m).run env
  affectNeighborsAfterRemoval p m := (b.affectNeighborsAfterRemoval p m).run env
  updateShape p d q s := (b.updateShape p d q s).run env
  updateIndirectNeighbourShapes p f n := (b.updateIndirectNeighbourShapes p f n).run env
  tick p := (b.tick p).run env
  triggerEvent p x y := (b.triggerEvent p x y).run env
  useWithoutItem p d := (b.useWithoutItem p d).run env
  preRemoveSideEffects p := (b.preRemoveSideEffects p).run env
  blockEntityTick p := (b.blockEntityTick p).run env

/-- A behaviour whose reactions fail: the nesting bound was reached. Its signals are those of
`b`, since reading a signal never nests. -/
def exhausted (b : Behaviour) : BehaviourOf (StateT Level Option) :=
  { signal := b.signal
    ownSignal := b.ownSignal
    directSignal := b.directSignal
    canSurvive := b.canSurvive
    newBlockEntity := b.newBlockEntity
    keepsBlockEntity := b.keepsBlockEntity
    ticksBlockEntity := b.ticksBlockEntity
    neighborChanged := fun _ _ _ => failure
    onPlace := fun _ _ _ => failure
    affectNeighborsAfterRemoval := fun _ _ => failure
    updateShape := fun _ _ _ _ => failure
    updateIndirectNeighbourShapes := fun _ _ _ => failure
    tick := fun _ => failure
    triggerEvent := fun _ _ _ => failure
    useWithoutItem := fun _ _ => failure
    preRemoveSideEffects := fun _ => failure
    blockEntityTick := fun _ => failure }

end Behaviour

/-- The table that components fill in: the behaviour of every block state. -/
structure Rules where
  block : Block → Behaviour

namespace Rules

/-- The environment in which reactions may nest `depth` deep. At depth zero every reaction
fails. The behaviour of a block is looked up through `Block.pinned` (see there). -/
def env (r : Rules) : Nat → Env
  | 0 => { block := fun b => (r.block b).exhausted }
  | depth + 1 => { block := fun b => b.pinned fun b => (r.block b).close (r.env depth) }

end Rules

end Redstone
