module

public import RedstoneCore.Component.Diode

/-!
# Repeaters

Java classes: `RepeaterBlock` (with `DiodeBlock`, see `RedstoneCore.Component.Diode`).

A repeater passes the signal at its input on to its output at full strength, after a delay of
two, four, six or eight game ticks (the property `delay`, one to four). A pulse that is shorter
than the delay is extended to the length of the delay. A powered repeater or comparator that
points into the side of a repeater locks it: a locked repeater keeps its state whatever its
input does. Other signal sources at the sides do not count (`sideInputDiodesOnly`). The
property `locked` follows the sides through shape updates (`updateShape`) and when the
repeater is placed (`getStateForPlacement`, see `isLocked`). Using a repeater moves it to the
next delay.

## What is left out (each of these leaves the subset)

* A repeater on a block that a piston is moving (`Diode.canSurviveOn`).

Not part of this file: `getStateForPlacement` and `setPlacedBy` (the model has no players:
a build is written directly, as `/setblock` does), `shouldRedstoneWireConnectTo` (it belongs to the redstone wire),
and `animateTick` (particles, client only). Sounds.
-/

@[expose] public section

namespace Redstone.Component.Repeater

/-- `RepeaterBlock.isLocked`: a diode at one of the two sides of the repeater `s` at `p` gives
it a direct signal (`getAlternateSignal` with `sideInputDiodesOnly`). -/
def isLocked (s : Blocks.Repeater) (p : Pos) : M Bool :=
  return (← Diode.getAlternateSignal s.facing.toDirection p true) > 0

/-- `RepeaterBlock.getDelay`: twice the property `delay`, in game ticks. -/
def getDelay (s : Blocks.Repeater) : Nat := s.delayValue * 2

/-- `state.cycle(DELAY)`: the next delay, from four back to one. -/
def cycleDelay (s : Blocks.Repeater) : Blocks.Repeater :=
  { s with delay := ⟨(s.delay.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ }

/-- The repeater state `s` as a diode: it turns on when its input is above zero and then gives
15. -/
def diode (s : Blocks.Repeater) : Diode where
  id := .repeater
  self := .repeater s
  facing := s.facing.toDirection
  powered := s.powered
  setPowered v := .repeater { s with powered := v }
  delay := getDelay s
  isLocked := isLocked s
  shouldTurnOn p := return (← Diode.getInputSignal s.facing.toDirection p) > 0
  outputSignal _ _ := 15

/-- `RepeaterBlock.updateShape`: the repeater breaks when the block below cannot carry it any
more; otherwise a change at a position off its axis (the sides, above and below) recomputes
`locked`. -/
def updateShape (s : Blocks.Repeater) (p : Pos) (directionToNeighbour : Direction)
    (neighbourState : Block) : M Block := do
  if ← Diode.breaksOnShape p directionToNeighbour neighbourState then return .AIR
  if directionToNeighbour.axis ≠ s.facing.toDirection.axis then
    return .repeater { s with locked := ← isLocked s p }
  return .repeater s

/-- `RepeaterBlock.useWithoutItem`: the player (who may build) moves the repeater to the next
delay (`setBlockAndUpdate`). -/
def useWithoutItem (s : Blocks.Repeater) (p : Pos) : M Bool := do
  discard <| Level.setBlock p (.repeater (cycleDelay s))
  return true

/-- The behaviour of a repeater (`RepeaterBlock`). -/
def behaviour (s : Blocks.Repeater) : Behaviour :=
  let d := diode s
  { d.behaviour d.checkTickOnNeighbor with
    updateShape := fun p dir _ neighbourState => updateShape s p dir neighbourState
    useWithoutItem := fun p _ => useWithoutItem s p }

end Redstone.Component.Repeater
