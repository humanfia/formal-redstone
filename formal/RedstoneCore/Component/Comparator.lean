module

public import RedstoneCore.Component.Diode

/-!
# Comparators

Java classes: `ComparatorBlock` (with `DiodeBlock`, see `RedstoneCore.Component.Diode`) and
`ComparatorBlockEntity`.

A comparator reads a signal at its back (the side its `facing` property names), compares it
with the signals at its two sides, and emits the result at its front. The result is kept in
the block entity (`BlockEntities.Comparator.output`); the block state only records whether the
comparator is on and its mode. A change of the inputs takes effect through a scheduled tick two
game ticks later, which recomputes the output (`refreshOutputState`).

## The input

`ComparatorBlock.getInputSignal` starts from the input of `DiodeBlock` (the signal of the block
behind, or the power of redstone wire there). If the block behind has an analog output
(`hasAnalogOutputSignal`), its measure replaces that input. Otherwise, if the input is below 15
and the block behind is a conductor, the game looks one block further: at the analog output of
the block there and at an item frame hanging in it that faces away from the comparator
(`getItemFrame`), and the larger of the two replaces the input if either exists. The only block
of the palette with an analog output is the dropper (`RedstoneCore.Block.Attrs`): a comparator that
would read one, directly or through a conductor, leaves the subset. The subset has no entities,
so otherwise the input is always the input of `DiodeBlock` (`getInputSignal`). The game
reads the block two steps behind regardless; reading a block changes nothing, so nothing is
lost.

## The block entity

`getOutputSignal` reads the block entity with `Level.getBlockEntity`, which creates it if the
comparator has none yet. That only happens while a comparator is being placed, between
`onPlace` and the creation of its block entity in `LevelChunk.setBlockState`, and the block
entity created then has output 0, as does the one `setBlockState` would create. So the
signals read a missing block entity as output 0 without creating it, which gives the same
level. (A level in which a comparator lacks its block entity at any other time is not a state
of the game: the subset assumes every comparator has one.) The stored output is never negative
in the subset (`BlockEntities.Comparator.output` is a natural number): only
`refreshOutputState` writes it. Saved data with a negative output is outside the subset.

## What is left out (each of these leaves the subset)

* A comparator on a block that a piston is moving (`Diode.canSurviveOn`).
* A comparator that reads a dropper, directly or through a conductor.

Not part of this file: `setPlacedBy` (placement by a player; the model has no players).
Sounds.
-/

@[expose] public section

namespace Redstone.Component.Comparator

/-- The value of `FACING`: the direction from the comparator to the block it reads. -/
def facing (s : Blocks.Comparator) : Direction := s.facing.toDirection

/-- `ComparatorBlock.getOutputSignal`: the output stored in the comparator block entity at `p`,
or 0 if there is none. -/
def outputSignal (l : Level) (p : Pos) : Nat :=
  match l.blockEntities p with
  | some (.comparator d) => d.output
  | _ => 0

/-- `ComparatorBlock.getInputSignal`, in the subset: the input of `DiodeBlock`. The branches for
blocks with an analog output and for item frames behind a conductor never apply (see the module
docstring). -/
def getInputSignal (s : Blocks.Comparator) (p : Pos) : M Nat := do
  -- the analog output of a dropper (`getRedstoneSignalFromBlockEntity`) is not modelled
  let behind := p.step (facing s)
  if (← Level.getBlock behind).is .dropper then outOfSubset
  if (← Level.getBlock behind).isConductor && (← Level.getBlock (behind.step (facing s))).is .dropper then
    outOfSubset
  Diode.getInputSignal (facing s) p

/-- `DiodeBlock.getAlternateSignal` with `sideInputDiodesOnly` false: the stronger of the two
side inputs, where a block of redstone, redstone wire and every signal source count. -/
def getAlternateSignal (s : Blocks.Comparator) (p : Pos) : M Nat :=
  Diode.getAlternateSignal (facing s) p false

/-- `ComparatorBlock.calculateOutputSignal`: nothing if there is no input or the side input is
stronger; otherwise the input, less the side input in subtract mode. -/
def calculateOutputSignal (s : Blocks.Comparator) (p : Pos) : M Nat := do
  let value ← getInputSignal s p
  if value = 0 then return 0
  let alternate ← getAlternateSignal s p
  if alternate > value then return 0
  return if s.mode = .subtract then value - alternate else value

/-- `ComparatorBlock.shouldTurnOn`: there is an input, and it is stronger than the side input,
or equal to it in compare mode. -/
def shouldTurnOn (s : Blocks.Comparator) (p : Pos) : M Bool := do
  let input ← getInputSignal s p
  if input = 0 then return false
  let alternate ← getAlternateSignal s p
  return if input > alternate then true else input = alternate && s.mode = .compare

/-- The output of the block entity at `p` as `level.getBlockEntity(pos)` gives it: the block
entity is created if the comparator has none yet; 0 if there is no comparator block entity. -/
def storedOutput (p : Pos) : M Nat := do
  match ← Level.getBlockEntity p with
  | some (.comparator d) => return d.output
  | _ => return 0

/-- `ComparatorBlock.checkTickOnNeighbor`: unless a tick of the comparator is still to run in
the current game tick, schedules one two game ticks ahead if the output or the powered state is
out of date; with priority `HIGH` if the comparator points into the side or back of another
diode (`shouldPrioritize`), else `NORMAL`. -/
def checkTickOnNeighbor (s : Blocks.Comparator) (p : Pos) : M Unit := do
  if !(← get).willTickThisTick p .comparator then
    let outputValue ← calculateOutputSignal s p
    let oldValue ← storedOutput p
    if outputValue != oldValue || s.powered != (← shouldTurnOn s p) then
      let priority : TickPriority :=
        if ← Diode.shouldPrioritize (facing s) p then .high else .normal
      Level.scheduleTick p .comparator 2 priority

/-- `ComparatorBlock.refreshOutputState`: stores the new output in the block entity, and if it
changed or the comparator is in compare mode, sets the powered state and updates the
neighbours in front. -/
def refreshOutputState (s : Blocks.Comparator) (p : Pos) : M Unit := do
  let outputValue ← calculateOutputSignal s p
  let oldValue ←
    match ← Level.getBlockEntity p with
    | some (.comparator d) => do
      -- `ComparatorBlockEntity.setOutputSignal`
      Level.setBlockEntity p (.comparator { d with output := outputValue })
      pure d.output
    | _ => pure 0
  if oldValue != outputValue || s.mode = .compare then
    let sourceOn ← shouldTurnOn s p
    let isOn := s.powered
    if isOn && !sourceOn then
      discard <| Level.setBlock p (.comparator { s with powered := false }) 2
    else if !isOn && sourceOn then
      discard <| Level.setBlock p (.comparator { s with powered := true }) 2
    Diode.updateNeighborsInFront .comparator (facing s) p

/-- `ComparatorBlock.useWithoutItem`: the player (who may build) switches between compare and
subtract mode, and the output is refreshed at once if the comparator is still there. -/
def useWithoutItem (s : Blocks.Comparator) (p : Pos) : M Bool := do
  let s := { s with mode := if s.mode = .compare then .subtract else .compare }
  discard <| Level.setBlock p (.comparator s) 2
  if (← Level.getBlock p).is .comparator then refreshOutputState s p
  return true

/-- The comparator state `s` as a diode: its delay is 2 (`getDelay`) and it is never locked
(`isLocked` of `DiodeBlock`). Its tick and `checkTickOnNeighbor` are its own. -/
def diode (s : Blocks.Comparator) : Diode where
  id := .comparator
  self := .comparator s
  facing := facing s
  powered := s.powered
  setPowered v := .comparator { s with powered := v }
  delay := 2
  isLocked _ := return false
  shouldTurnOn := shouldTurnOn s
  outputSignal := outputSignal

/-- The behaviour of a comparator (`ComparatorBlock`). Its block entity is that of
`Behaviour.inert`, a comparator block entity with output 0, without a ticker.
`ComparatorBlock.triggerEvent` asks the block entity, which reacts to no event. (Only pistons
send block events, and a block event runs only at a block of its kind, so none reaches a
comparator.) -/
def behaviour (s : Blocks.Comparator) : Behaviour :=
  let d := diode s
  { d.behaviour (checkTickOnNeighbor s) with
    tick := refreshOutputState s
    useWithoutItem := fun p _ => useWithoutItem s p
    triggerEvent := fun p _ _ => do
      discard <| Level.getBlockEntity p
      return false }

end Redstone.Component.Comparator
