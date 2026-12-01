# What the model covers, and what it leaves out

The reference is Minecraft: Java Edition 26.3, the overworld of a dedicated server with no
player in it. This file is the one list of what the model leaves out and why. Each module's
docstring has a section "What is left out" with the details of its own classes, and the
scenarios that wait for one of these items in `tests/pending` are named there.

## How the model treats what it leaves out

Where the game would do something the model does not represent, the model sets
`Level.overflow` (`Level.setOverflow` in `Redstone.Mechanics.Update`) and goes on. A level with
`overflow` set is no longer an image of the game. So:

* the test runner fails a scenario as soon as the model sets `Level.overflow` in it ("the model
  reached one of its bounds"), even when the blocks still agree; such scenarios wait in
  `tests/pending`;
* every theorem about a circuit states `overflow = false` for the levels it talks about, so a
  theorem never rests on a part of the game that is left out.

A few things are left out silently, because they cannot change anything the model shows:
sounds, particles, statistics, advancements, what only the client sees (the lid of a chest),
and the data of block entities that no block reads (the beacon's beam).

## Left out by decision

These are not gaps waiting for work: they were decided to be outside the scope of the
formalization, which is redstone and everything a redstone circuit can touch without a player
or a mob. Where one of them would happen, the model sets `Level.overflow`.

| What | Why | Where it is written down |
|---|---|---|
| **Mobs**: their AI, their health and damage, their motion, mobs as obstacles and as passengers, everything that makes a mob (golems, a hatching egg, a spawn egg, tadpoles, silverfish of infested blocks, bees leaving a hive) | A mob's behaviour is a program of its own (goals, pathfinding, brains) that has nothing to do with redstone. A mob that stands still (`NoAI`) is modelled as an entity at rest, so that it presses a plate. | `Redstone.Entity.Push`, `Redstone.Entity.Tnt.Explosion`, `Redstone.Component.SpecialBlock`, `Redstone.Component.Dispenser`, `Redstone.Entity.Still` |
| **The player as an entity**: its inventory, its menus beyond the container it opened, its movement, trampling, sleeping | The player is the one who acts. The model takes its actions as inputs (`use`, `use_item` with one item, `set`, `destroy`, `summon`, `kill`; `Redstone.Mechanics.Input`): a creative-mode player that is not in the world. | `Redstone.Mechanics.Input`, `Redstone.Component.AnalogSource`, `Redstone.Component.Container` |
| **Other dimensions** and travel through portals | The model is the overworld. Portals are built and break as blocks; an entity that enters one sets `Level.overflow`. | `Redstone.Component.SpecialBlock`, `Redstone.Component.Ground`, `Redstone.Component.Fire` |
| **`ItemStack.useOn`**: what an item in a player's hand does to a block after the block has had its say (placing a block, flint and steel, buckets, hoes, shovels, dyes on signs, bone meal on a block that does not take it) | Block placement from items is the player's building, not the circuit. `use_item` is modelled as far as the block reacts (`useItemOn`); a dispenser's behaviour for items is modelled where it is not a mob's or a projectile's. | `Redstone.Component.Growth`, `Attached`, `Door`, `Bell`, `NoteBlock`, `Fire` |
| **Command semantics** | A command block's reaction to redstone and its success count are modelled; what a command does is not. A command is given to an oracle, which knows a few harmless ones. | `Redstone.Component.CommandBlock`, `Redstone.Entity.Minecart.Container` |
| **Structure templates** | Structure blocks react to redstone; saving and loading a structure is not modelled. | `Redstone.Component.CommandBlock` |
| **Boats in motion** | A boat is an obstacle to a minecart and keeps a shulker box shut, but its own motion (and a boat that is pushed) is not modelled. | `Redstone.Entity.Push`, `Redstone.Entity.Still`, `Redstone.Component.Rail` |
| **Armour stands in motion** | An armour stand at rest is modelled (it breaks in an explosion, a marker is pushed); one that is pushed moves as a living entity does (`LivingEntity.travel`), which is not. | `Redstone.Entity.Push`, `Redstone.Entity.Tnt.Explosion` |
| **Lectern menus** | A lectern's page is read by a comparator; turning pages and taking the book through its menu is not modelled (`setPage`, `takeBook` are defined and not called). | `Redstone.Component.AnalogSource` |
| **`NewMinecartBehavior`** | The experimental minecart physics. The model is `OldMinecartBehavior`, the default of 26.3. | `Redstone.Entity.Minecart` |
| **The experimental redstone wire** | Off by default in 26.3; the model is the default wire. | `Redstone.Component.Dust` |
| **World-generation features**: trees from saplings and propagules, huge mushrooms, azalea trees, huge nether fungi, the vegetation bone meal scatters on grass, nylium and moss | Features are the world generator's (`ConfiguredFeature.place`), a program far larger than the rest of the model. All other growth (crops, stems, cactus, sugar cane, bamboo, kelp, vines, dripleaf, glow lichen with bone meal, dripstone, amethyst) is modelled. | `Redstone.Component.Supported`, `Redstone.Component.Ground` |
| **Fireworks, potions, tridents' loyalty and channeling, ender pearls**, bottles of enchanting whose orbs get stuck | Each has a life of its own (effects, owners, teleportation). Arrows, snowballs, eggs, fireballs and wind charges are modelled, and a trident flies as an arrow. | `Redstone.Entity.Projectile`, `Redstone.Component.Dispenser` |
| **Weather cycle, world border, raids, mob spawning** | The weather of a scenario is fixed (clear, rain or thunder, `Level.weather`); it does not change by itself. Spawning needs mobs. | `Redstone.Mechanics.Tick`, `Redstone.Mechanics.RandomTick` |

## Bounds of the engine

These are not features of the game but limits of the model, reached only by levels far from
what a circuit is. Each sets `Level.overflow` where it is reached.

* **Fuel.** Every loop of the game that is not bounded by its own data is run with a bound: the
  depth of nested neighbour updates (`Behaviour.exhausted`, `Rules.env`), the block events of
  one tick (`Tick.runBlockEventsLoop`), the lines and branches a piston resolves (`Redstone.Mechanics.PistonMotion`), and a few loops of
  the entity units. A level that reaches a bound sets `Level.overflow`.
* **Java hash orders.** Where the game's order depends on `System.identityHashCode` (two exploded
  positions in one tree bucket of a `HashSet`, `Redstone.Entity.Tnt.HashSet`; the recipes a
  removed furnace releases, `Redstone.Component.Container`) the model cannot know it and sets
  `Level.overflow`. Orders that depend only on the hash of a position are modelled
  (`Component.Dust.hashSetOrder`, the explosion's `JHashSet`, the chunk table of the random ticks).
* **The loaded world.** The model has no chunks. It takes the loaded chunks to be those of the
  test world (x and z from -8 to 15, `Redstone.Mechanics.Tick`): an entity outside them is not
  ticked, random ticks go through these chunks in the server's order, and a random tick drawn
  outside the box of the scenario on a block that would take it sets `Level.overflow`
  (`Redstone.Mechanics.RandomTick`).
* **Light** is computed where it is asked for, from the blocks, not stored
  (`Redstone.World.Light`); the engine's storage of sections next to blocks never shows in what
  the model asks.
* **Long tails of item data.** Loot tables of unopened containers (a chest minecart or shulker
  box with a loot table), fuels and records given by an item's data components instead of its
  type, potions written in a non-standard form, items with data components where they could
  resist damage: `Level.overflow` (`Redstone.Entity.Minecart.Slots`, `Redstone.Component.Container`,
  `Redstone.Entity.Tnt.Explosion`).

## What the test world fixes

The scenarios run on a void world with the game rules of `tests/FORMAT.md` ("Conventions"):
random ticks, drops and fire spread are off unless a scenario turns them on, the day time is
fixed, the difficulty is easy, and there is no player. The model's `Level` carries the same
settings (`randomTickSpeed`, `blockDrops`, `fireSpreadRadiusAroundPlayer`, `dayTime`,
`advanceTime`, `weather`), so a theorem says under which of them it holds.

## The scenarios that wait

`tests/pending/scenarios` holds the recorded scenarios the model does not reproduce, each named
with its reason in the docstring of the module that owns it. Every one of them waits for an
item of the lists above: a mob (golems, a hatching egg, a pig from a spawn egg, the silverfish of
an infested block, a squid out of water, a mob as passenger or obstacle), the player's
inventory or menu, `ItemStack.useOn`, a boat or an armour stand in motion, a portal, or a loot
table.
