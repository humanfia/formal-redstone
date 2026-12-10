module

public import RedstoneCore.Mechanics.Tick

/-!
# Buttons

Java classes: `ButtonBlock` (with `FaceAttachedHorizontalDirectionalBlock`), and the field
`ticksToStayPressed` of the button's type.

A button is attached to a block. A player presses it; it then gives a signal of 15 to all its
neighbours and strong power to the block it is attached to, and it is released by a scheduled
tick: 20 game ticks later for the stone button, 30 for the oak button.

## What is left out

* Arrows: an oak button is also held down by an arrow that touches it (`checkPressed`). There
  are no entities in the subset, so the release tick finds none and the button comes up.
* `onExplosionHit`, game events and sounds.
* Whether the button survives on a moving block: asking leaves the subset
  (`Level.getSupportAttrs`).
-/

@[expose] public section

namespace Redstone.Component.Button

/-- `ticksToStayPressed`: 20 for the stone button, 30 for the oak button. -/
def ticksToStayPressed : Blocks.Button.Id → Nat
  | .stone_button => 20
  | .oak_button => 30

/-- `getConnectedDirection(state)`: the direction from the block the button is attached to
towards the button. -/
def connectedDirection (s : Blocks.Button) : Direction := s.connectedDirection

/-- `canSurvive`, that is `canAttach`: the face the button is attached to is sturdy. -/
def canSurvive (s : Blocks.Button) (l : Level) (p : Pos) : Option Bool := do
  let d := (connectedDirection s).opposite
  return (← l.supportAttrs? (p.step d)).isFaceSturdy d.opposite

/-- `updateNeighbours`: neighbour updates around the button and around the block it is attached
to. -/
def updateNeighbours (id : Blocks.Button.Id) (s : Blocks.Button) (p : Pos) : M Unit := do
  Level.updateNeighborsAt p id.toBlockId
  Level.updateNeighborsAt (p.step (connectedDirection s).opposite) id.toBlockId

/-- `press(state, level, pos, player)`: the button goes down and its release is scheduled. -/
def press (id : Blocks.Button.Id) (s : Blocks.Button) (p : Pos) : M Unit := do
  discard <| Level.setBlock p (.button id { s with powered := true })
  updateNeighbours id s p
  Level.scheduleTick p id.toBlockId (ticksToStayPressed id)

/-- `checkPressed` without arrows: the button comes up. -/
def release (id : Blocks.Button.Id) (s : Blocks.Button) (p : Pos) : M Unit := do
  discard <| Level.setBlock p (.button id { s with powered := false })
  updateNeighbours id s p

/-- The behaviour of a button. -/
def behaviour (id : Blocks.Button.Id) (s : Blocks.Button) : Behaviour :=
  let self : Block := .button id s
  { Behaviour.inert self with
    ownSignal := fun _ _ => if s.powered then 15 else 0
    signal := fun _ _ _ => if s.powered then 15 else 0
    directSignal := fun _ _ d => if s.powered && connectedDirection s = d then 15 else 0
    canSurvive := canSurvive s
    useWithoutItem := fun p _ => do
      if !s.powered then press id s p
      return true
    affectNeighborsAfterRemoval := fun p moved => do
      if !moved && s.powered then updateNeighbours id s p
    tick := fun p => do
      if s.powered then release id s p
    updateShape := fun p d _ _ => do
      if (connectedDirection s).opposite = d then
        let some ok := canSurvive s (← get) p | outOfSubset
        if !ok then return .AIR
      return self }

end Redstone.Component.Button
