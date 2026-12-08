module

public import Redstone.Entity.FallingBlock

/-!
# Blocks that fall

Java classes: `FallingBlock` with `ColoredFallingBlock` and `SandBlock` (sand, red sand,
gravel), `ConcretePowderBlock`, `AnvilBlock` and `DragonEggBlock`.

When such a block is placed, or a neighbour changes, it schedules a tick. On that tick it turns
into a falling block entity if the block below is free. Concrete powder turns to concrete when
a neighbour holds water.

A dragon egg that is used teleports (`teleport`), to a free place found with the level's random
number generator (`conformance/data/scenarios/entity-physics/fuzzents-entity-physics-harsh-s21-021`,
where a lever is used at tick 72 after an egg has fallen into its place).

Not modelled: the anvil's menu, and the world border (a dragon egg takes it to be the default
one, which is 29999984 blocks away). Hitting a dragon egg (`DragonEggBlock.attack`) is what a
player does, and no action of the tests does it. Suspicious sand and gravel (`BrushableBlock`),
which fall by a mechanism of their own, are in `Redstone.Component.FallingStructure`.
-/

@[expose] public section

namespace Redstone.Component.FallingBlock

open Entity.FallingBlock (isFree isAnvil isConcretePowder touchesLiquid concreteOf)

/-- `getDelayAfterPlace`: 2 game ticks, 5 for the dragon egg. -/
def delayAfterPlace (b : Block) : Nat := if b.is .dragon_egg then 5 else 2

/-- `FallingBlockEntity.fall(level, pos, state)` followed by `FallingBlock.falling(entity)`: the
block at `p` is replaced by a falling block entity. An anvil is set to hurt entities. The game
creates the entity before it removes the block and adds it afterwards; the model numbers
entities when they are added. -/
def fall (self : Block) (p : Pos) : M Unit := do
  let pos : Vec3 := ⟨Phys.ofInt p.x + 0.5, Phys.ofInt p.y, Phys.ofInt p.z + 0.5⟩
  discard <| Level.setBlock p self.fluidBlock
  let entry := ((← get).gameTime, 0)
  let data : Entities.FallingBlock :=
    if isAnvil self then
      { blockState := self, hurtEntities := true, fallDamagePerDistance := 0x40000000,
        fallDamageMax := 40, phys := { sectionEntry := entry } }
    else { blockState := self, phys := { sectionEntry := entry } }
  discard <| Level.addEntity ⟨pos, .zero, false⟩ (.fallingBlock data)

/-- `FallingBlock.tick`: the block falls if the block below is free. -/
def tick (self : Block) (p : Pos) : M Unit := do
  if isFree ((← get).blockAt (p.step .down)) && p.y ≥ -64 then fall self p

/-- `DragonEggBlock.teleport(state, level, pos)`: up to 1000 times a position is drawn from the
level's random number generator, up to 15 blocks away horizontally and 7 vertically; the first
one that is air above a block that is not air, inside the build height, receives the egg
(`setBlock` with the flag 2), and the egg is removed from where it was (`removeBlock`). The level
event that shows the particles is left out. -/
def teleport (self : Block) (p : Pos) : M Unit := do
  let draw (n : Nat) : M Int := modifyGet fun l =>
    let (k, r) := l.random.nextInt n
    ((k : Int), { l with random := r })
  for _ in List.range 1000 do
    let dx := (← draw 16) - (← draw 16)
    let dy := (← draw 8) - (← draw 8)
    let dz := (← draw 16) - (← draw 16)
    let q : Pos := ⟨p.x + dx, p.y + dy, p.z + dz⟩
    let l ← get
    if (l.blockAt q).isAir && !(l.blockAt (q.step .down)).isAir && -64 ≤ q.y && q.y < 320 then
      discard <| Level.setBlock q self 2
      discard <| Level.removeBlock p false
      return

/-- The behaviour of a block that falls. -/
def behaviour (self : Block) : Behaviour :=
  { Behaviour.inert self with
    onPlace := fun p _ _ => Level.scheduleTick p self.id (delayAfterPlace self)
    updateShape := fun p _ _ _ => do
      if isConcretePowder self && touchesLiquid (← get) p then
        return (concreteOf self).getD self
      Level.scheduleTick p self.id (delayAfterPlace self)
      return self
    tick := tick self
    useWithoutItem := fun p _ => do
      -- `DragonEggBlock.useWithoutItem`: the egg teleports, and the use succeeds
      if self.is .dragon_egg then
        teleport self p
        return true
      return false }

end Redstone.Component.FallingBlock
