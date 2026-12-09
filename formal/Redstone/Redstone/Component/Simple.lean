module

public import Redstone.Mechanics.Tick

/-!
# The block of redstone, the target and the redstone lamp

Java classes: `PoweredBlock`, `TargetBlock`, `RedstoneLampBlock`.

* The block of redstone gives a constant signal of 15 to every neighbour (weak power only).
* A target gives the signal stored in its property `power`, which a projectile sets. There are
  no projectiles in the subset, so a target only ever loses its power: on its scheduled tick, or
  when it is placed with power and no tick is waiting (`onPlace`).
* A redstone lamp lights up as soon as it receives a signal and goes out four game ticks after
  the signal is gone.

## What is left out

* `TargetBlock.onProjectileHit`: there are no projectiles.
* Light: no block of the subset reads it. Sounds.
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

/-- The behaviour of `redstone_block`, `target` and `redstone_lamp`. -/
def behaviour (self : Block) : Behaviour :=
  match self with
  | .plain .redstone_block => poweredBlock self
  | .target s => target s
  | .redstoneLamp s => lamp s
  | _ => .inert self

end Redstone.Component.Simple
