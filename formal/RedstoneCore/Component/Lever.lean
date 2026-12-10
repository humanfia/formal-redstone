module

public import RedstoneCore.Mechanics.Tick

/-!
# Levers

Java class: `LeverBlock` (with `FaceAttachedHorizontalDirectionalBlock`).

A lever is attached to a block and is switched by players. While it is on it gives a signal of
15 to all its neighbours, and strong power to the block it is attached to.

## What is left out

* `onExplosionHit` (the burst of a wind charge): there are no entities in the subset.
* Game events and sounds: no block of the subset hears them.
* Whether the lever survives on a moving block: the faces of a moving block are not modelled,
  so asking leaves the subset (`Level.getSupportAttrs`).
-/

@[expose] public section

namespace Redstone.Component.Lever

/-- `getConnectedDirection(state)`: the direction from the block the lever is attached to
towards the lever. -/
def connectedDirection (s : Blocks.Lever) : Direction := s.connectedDirection

/-- `canSurvive`: the face the lever is attached to is sturdy (`canAttach`). -/
def canSurvive (s : Blocks.Lever) (l : Level) (p : Pos) : Option Bool := do
  let d := (connectedDirection s).opposite
  return (← l.supportAttrs? (p.step d)).isFaceSturdy d.opposite

/-- `updateNeighbours`: neighbour updates around the lever and around the block it is attached
to. -/
def updateNeighbours (s : Blocks.Lever) (p : Pos) : M Unit := do
  Level.updateNeighborsAt p .lever
  Level.updateNeighborsAt (p.step (connectedDirection s).opposite) .lever

/-- `pull`: switches the lever. -/
def pull (s : Blocks.Lever) (p : Pos) : M Unit := do
  let s := { s with powered := !s.powered }
  discard <| Level.setBlock p (.lever s)
  updateNeighbours s p

/-- The behaviour of a lever. -/
def behaviour (s : Blocks.Lever) : Behaviour :=
  let self : Block := .lever s
  { Behaviour.inert self with
    signal := fun _ _ _ => if s.powered then 15 else 0
    ownSignal := fun _ _ => if s.powered then 15 else 0
    directSignal := fun _ _ d => if s.powered && connectedDirection s = d then 15 else 0
    canSurvive := canSurvive s
    useWithoutItem := fun p _ => do
      pull s p
      return true
    affectNeighborsAfterRemoval := fun p moved => do
      if !moved && s.powered then updateNeighbours s p
    updateShape := fun p d _ _ => do
      if (connectedDirection s).opposite = d then
        let some ok := canSurvive s (← get) p | outOfSubset
        if !ok then return .AIR
      return self }

end Redstone.Component.Lever
