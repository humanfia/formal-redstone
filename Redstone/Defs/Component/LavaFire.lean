module

public import Redstone.Defs.Component.Fire
public import Redstone.Defs.Block.Generated.LavaFire

/-!
# Lava sets fire to what is around it

Java class: `LavaFluid` (`randomTick`, `hasFlammableNeighbours`, `isFlammable`).

A random tick of lava draws a number of passes from the level's random number generator. With
one or two passes it climbs: each pass goes one block up and at most one block sideways, and
the first air block it finds that has a neighbour that lava ignites (`BlockState.ignitedByLava`,
`Redstone.LavaFire.ignitedByLava`) is set on fire; a block of the tag
`blocks_lava_fire_spread` ends the climb. With no pass it looks three times at a block of its
own layer, at most one block away, and sets fire to the air above one that lava ignites.

The fire is `BaseFireBlock.getState` (`Redstone.Component.Fire.getState`). In the second case
the game asks for the state at the block that burns and puts it into the block above; so does
the model.

The game gives lava this random tick twice: once as the block (`LiquidBlock.randomTick` passes
it on to its fluid) and once as the fluid (`ServerLevel.tickChunk`). Both come here, the first
through the behaviour of the block (`Redstone.Component.Fluid`), the second through
`Redstone.RandomTick.randomTickFluid`.

## What is left out

* `Level.isLoaded`: the model has no chunks, so every position inside the height of the world
  counts as loaded.
-/

@[expose] public section

namespace Redstone.Component.LavaFire

/-- `LavaFluid.isFlammable(level, pos)`: lava sets fire to the block at `p`. -/
def isFlammable (l : Level) (p : Pos) : Bool := Redstone.LavaFire.ignitedByLava (l.blockAt p).id

/-- `LavaFluid.hasFlammableNeighbours(level, pos)`. -/
def hasFlammableNeighbours (l : Level) (p : Pos) : Bool :=
  Direction.values.any fun d => isFlammable l (p.step d)

/-- `pos.offset(random.nextInt(3) - 1, dy, random.nextInt(3) - 1)`. -/
def randomOffset (p : Pos) (dy : Int) : M Pos := do
  let dx ← Fire.nextInt 3
  let dz ← Fire.nextInt 3
  return ⟨p.x + dx - 1, p.y + dy, p.z + dz - 1⟩

/-- The highest layer of the Overworld (`Level.getMaxY()`); a position above it is not loaded
(`Level.isLoaded`). -/
def maxY : Int := 319

/-- The passes of `LavaFluid.randomTick` that climb: `passes` more of them, from `testPos`. -/
def climb : Nat → Pos → M Unit
  | 0, _ => pure ()
  | passes + 1, testPos => do
    let testPos ← randomOffset testPos 1
    let l ← get
    let blockState := l.blockAt testPos
    -- `level.isLoaded(testPos)` is false above the world
    if testPos.y > maxY then pure ()
    else if blockState.isAir then
      if hasFlammableNeighbours l testPos then
        discard <| Level.setBlock testPos (Fire.getState l testPos) 3
      else climb passes testPos
    else if Redstone.LavaFire.blocksLavaFireSpread blockState.id then pure ()
    else climb passes testPos

/-- `LavaFluid.randomTick(level, pos, fluidState, random)` for the lava at `p`. -/
def randomTick (p : Pos) : M Unit := do
  if !Fire.canSpreadFireAround (← get) then return
  let passes ← Fire.nextInt 3
  if passes > 0 then climb passes p
  else
    for _ in [0:3] do
      let testPos ← randomOffset p 0
      let l ← get
      let above := testPos.step .up
      if (l.blockAt above).isAir && isFlammable l testPos then
        discard <| Level.setBlock above (Fire.getState l testPos) 3

end Redstone.Component.LavaFire
