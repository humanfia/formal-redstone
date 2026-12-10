module

public import RedstoneCore.Mechanics.Tick

/-!
# The block of redstone, the target, the redstone lamp and the dropper

Java classes: `PoweredBlock`, `TargetBlock`, `RedstoneLampBlock`, `DispenserBlock` and
`DropperBlock`.

* The block of redstone gives a constant signal of 15 to every neighbour (weak power only).
* A target gives the signal stored in its property `power`, which a projectile sets. There are
  no projectiles in the subset, so a target only ever loses its power: on its scheduled tick, or
  when it is placed with power and no tick is waiting (`onPlace`).
* A redstone lamp lights up as soon as it receives a signal and goes out four game ticks after
  the signal is gone.
* A dropper is triggered by a signal at it or at the block above it (quasi-connectivity). When
  it becomes triggered it schedules a dispense four game ticks later; both switches of
  `triggered` set the block with flags 2, so they send shape updates (observers see them) but no
  neighbour updates. Only an empty dropper is in the subset, and it dispenses nothing.

## What is left out

* `TargetBlock.onProjectileHit`: there are no projectiles.
* Light: no block of the subset reads it. Sounds, and the game event of an empty dropper
  (`BLOCK_ACTIVATE` is not sent by `DropperBlock`; no block of the subset listens anyway).
* A dropper with items: its inventory is not modelled, and a trace that shows one is outside the
  subset.
-/

@[expose] public section

namespace Redstone.Component.Simple

/-- The behaviour of the block of redstone (`PoweredBlock`). -/
def poweredBlock (self : Block) : Behaviour :=
  { Behaviour.inert self with
    signal := fun _ _ _ => 15
    ownSignal := fun _ _ => 15 }

/-- The behaviour of a target (`TargetBlock`). -/
def target (s : Blocks.Target) : Behaviour :=
  let self : Block := .target s
  { Behaviour.inert self with
    signal := fun _ _ _ => s.power
    ownSignal := fun _ _ => s.power
    tick := fun p => do
      if s.power.val != 0 then discard <| Level.setBlock p (.target { s with power := 0 })
    onPlace := fun p old _ => do
      if !old.is .target then
        if s.power.val > 0 && !(← get).hasScheduledTick p .target then
          -- `UPDATE_CLIENTS | UPDATE_KNOWN_SHAPE`
          discard <| Level.setBlock p (.target { s with power := 0 }) 18 }

/-- The behaviour of a redstone lamp (`RedstoneLampBlock`). -/
def lamp (s : Blocks.RedstoneLamp) : Behaviour :=
  let self : Block := .redstoneLamp s
  { Behaviour.inert self with
    neighborChanged := fun p _ _ => do
      if s.lit != (← Level.hasNeighborSignal p) then
        if s.lit then Level.scheduleTick p .redstone_lamp 4
        else discard <| Level.setBlock p (.redstoneLamp { s with lit := true }) 2
    tick := fun p => do
      if s.lit && !(← Level.hasNeighborSignal p) then
        discard <| Level.setBlock p (.redstoneLamp { s with lit := false }) 2 }

/-- The behaviour of an empty dropper (`DispenserBlock`, `DropperBlock`). -/
def dropper (s : Blocks.Dropper) : Behaviour :=
  let self : Block := .dropper s
  { Behaviour.inert self with
    neighborChanged := fun p _ _ => do
      let shouldTrigger := (← Level.hasNeighborSignal p) || (← Level.hasNeighborSignal (p.step .up))
      if shouldTrigger && !s.triggered then
        Level.scheduleTick p .dropper 4
        discard <| Level.setBlock p (.dropper { s with triggered := true }) 2
      else if !shouldTrigger && s.triggered then
        discard <| Level.setBlock p (.dropper { s with triggered := false }) 2
    -- `dispenseFrom`: `getRandomSlot` is -1 for an empty dropper, which only plays a sound
    tick := fun _ => pure ()
    -- `Containers.updateNeighboursAfterDestroy`
    affectNeighborsAfterRemoval := fun p _ => Level.updateNeighbourForOutputSignal p .dropper }

/-- The behaviour of `redstone_block`, `target`, `redstone_lamp` and `dropper`. -/
def behaviour (self : Block) : Behaviour :=
  match self with
  | .plain .redstone_block => poweredBlock self
  | .target s => target s
  | .redstoneLamp s => lamp s
  | .dropper s => dropper s
  | _ => .inert self

end Redstone.Component.Simple
