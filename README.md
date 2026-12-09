# redstone-formalization

> A formalization of Minecraft: Java Edition redstone in Lean 4.

This project formalizes Minecraft redstone in [Lean 4](https://lean-lang.org). It is one
repository with two parts:

* `formal/`: pure Lean. `formal/Redstone` is the model, a Lake project that depends on Lean
  alone; `formal/RedstoneProps` holds propositions about it, a Lake project that requires the
  model and [Mathlib](https://github.com/leanprover-community/mathlib4).
* `conformance/`: everything that relates the model to the real server: the server environment,
  the recorder, the extraction of the game's data, the runner, the driver, the fuzzers, and the recorded scenarios and traces.

The work has three parts:

1. **The model.** Every block of the game with its block states, the redstone components and
   the blocks around them, the entities a circuit can touch (items, falling blocks, primed TNT,
   minecarts, projectiles, lightning, experience orbs, item frames), and the engine that runs
   them: power, neighbour and shape updates, scheduled block and fluid ticks, block events,
   random ticks, light, drops, and the phases of a game tick in the game's order.
2. **The conformance tests.** The model is executable and is compared with the real server,
   game tick by game tick, on 13933 recorded scenarios.
3. **The propositions.** Today two open problems: a regular semi-seamless 3×3 piston door
   without entities smaller, and one faster, than the records, stated as theorems whose proofs are missing
   (`sorry`).

The reference is **Minecraft: Java Edition 26.3**. Definitions follow the game's code and carry
its names, so that they can be read side by side with it.

## Install

Install [elan](https://github.com/leanprover/elan), then clone the repository and build the
model:

```sh
git clone https://github.com/humanfia/formal-redstone.git
cd formal-redstone/formal/Redstone
lake build
```

That builds the model and nothing else, and downloads nothing; it is what CI runs.

The propositions are a second Lake project, which downloads Mathlib on first use. It has no
default target, so a bare `lake build` there builds nothing: name what to build.

```sh
cd formal/RedstoneProps
lake exe cache get                               # a prebuilt Mathlib, instead of compiling it
lake build RedstoneProps                         # every module
```

To compare the model with the recorded server traces, build the runner and run the driver from
the root of the repository; neither needs Minecraft:

```sh
(cd conformance/runner && lake build)
python3 conformance/driver/driver.py             # every scenario under conformance/data/scenarios
```

Its last line is `13933 of 13933 scenarios agree with the server` on `main` today.

## Usage

Import the model, or only the modules you need (there is no single root module):

```lean
import Redstone.Mechanics.Dispatch
```

To use it from another Lake project, add it to that project's `lakefile.toml`:

```toml
[[require]]
name = "Redstone"
git = "https://github.com/humanfia/formal-redstone.git"
rev = "main"
subDir = "formal/Redstone"
```

## Layout

```
formal/Redstone/          the model: the game (Basic, Block, Component, Entity, World,
                          Mechanics), modules `Redstone.*`; Lean alone
formal/RedstoneProps/     the propositions: one file each directly under RedstoneProps/,
                          the definitions they use under RedstoneProps/Spec/
conformance/data/         scenarios, traces, pending scenarios, palettes (FORMAT.md)
conformance/runner/       the Lean runner: runs scenarios through the model (Lake package)
conformance/driver/       driver.py: runs the runner over many scenarios and sums up
conformance/recorder/     records traces on the real server
conformance/extract/      generates the model's tables from the server's data
conformance/minecraft/    the reference environment of the server
conformance/fuzz/         random scenarios
```

Namespaces do not follow the directories: a model declaration is in `Redstone`, a definition
of a specification in `Redstone.Spec.…`, an open problem in `Redstone.Problems.…`.

## What is modelled

Every row is a group of modules; the module docstrings say which Java classes each one
follows, what it does, and what it leaves out. The behaviour of the model is checked by the
recorded scenarios that the conformance driver replays, one directory of
`conformance/data/scenarios` per unit of
work ("Testing against the server" below).

### Foundations and blocks

| Module | Contents |
|---|---|
| `Redstone.Basic.*` | directions, positions, signals, boxes, NBT, the game's two random generators (`Random`, `Xoroshiro`), single-precision arithmetic on rationals (`Float32`), loot that depends on chance (`Loot`), item lookup without strings (`ItemKey`) |
| `Redstone.Basic.PosMap` | finite maps on positions as a canonical trie that the kernel evaluates cheaply; the representation of worlds and of block entities |
| `Redstone.Block.Generated.*` | all 1286 blocks of 26.3 with their properties, attributes, shapes, items, tags, fluid states and what lava ignites, generated from the server (`conformance/README.md`) |
| `Redstone.Block.Basic`, `Support`, `FaceShape`, `Fluid`, `Weathering` | block states, the faces of shapes in exact arithmetic (`getFaceShape`, `isFaceFull`), fluid states, the stages of copper |
| `Redstone.Block.Entity.*` | the saved data of every block entity type the model reads |
| `Redstone.World.Level` | blocks, block entities, scheduled block and fluid ticks, block events, entities, clock, weather, and the game rules for random ticks, drops and fire spread |
| `Redstone.World.Light` | block light, sky light and raw brightness of a cell, with the dampening and face occlusion of every block state, computed where it is asked for |

### Engine

| Module | Contents |
|---|---|
| `Redstone.Mechanics.Behaviour` | the reactions of a block (`BlockBehaviour`) and the monad they run in |
| `Redstone.Mechanics.Update` | `setBlock`, neighbour and shape updates, the neighbour updater, destroying blocks and their drops (`dropResources`, `popResource`, `getDrops`) |
| `Redstone.Mechanics.Power` | strong and weak power, conductors |
| `Redstone.Mechanics.Tick` | the phases of a game tick: scheduled block ticks, fluid ticks, random ticks, block events, entities, block entities |
| `Redstone.Mechanics.Fluid` | the flow of water and lava |
| `Redstone.Mechanics.RandomTick` | random ticks, in the game's order over the chunks of the test world; the compiled and the kernel versions of its draws are proved equal |
| `Redstone.Mechanics.PistonMotion` | which blocks a piston moves, and in which order |
| `Redstone.Mechanics.Input` | the actions of a scenario (`use`, `use_item`, `set`, `destroy`, `summon`, `kill`) and schedules of them |
| `Redstone.Mechanics.Dispatch` | which component gives each block its behaviour (generated from `conformance/extract/components.json`) |

### Components

| Module | Contents |
|---|---|
| `Redstone.Component.Dust`, `Torch`, `Repeater`, `Diode`, `Comparator`, `Observer` | wire, torches and the block of redstone, repeater, comparator, observer |
| `Lever`, `Button`, `PressurePlate`, `Tripwire`, `Sensor` (with `Sensor.Light`, `Sensor.Sky`), `Sculk` | inputs: lever, buttons, plates, tripwire, target, lightning rod, daylight detector, sculk sensors, shriekers and catalysts |
| `Piston`, `Door`, `Lamp`, `NoteBlock` (with `NoteBlockInstrument`), `Bell`, `Dripleaf`, `Rail`, `Tnt`, `CommandBlock` | outputs: pistons, doors, trapdoors and gates, lamp and copper bulb, note block, bell, dripleaf, rails, TNT, command, test and structure blocks (commands through an oracle) |
| `Hopper`, `Container`, `ShulkerBox` (with `ShulkerBox.Lid`), `CookingTable`, `Dispenser` (with `Dispenser.Behaviours`, `Dispenser.Items`), `Crafter`, `AnalogSource` | hoppers and every container, the lid of a shulker box and the entities it pushes, ender chests, furnaces and the brewing stand, the behaviours of the dispenser for items (not those for mobs, boats, armour stands, potions and fireworks), dropper, crafter with the recipes of the data pack, and the other blocks a comparator reads (lectern, jukebox, composter, cauldrons, cake, chiseled bookshelf, shelf, creaking heart, ...) |
| `FallingBlock`, `FallingStructure`, `Extra` | falling blocks; scaffolding, pointed dripstone, sulfur spikes, suspicious sand and gravel; skulls, sponge, frosted ice, potent sulfur, slime |
| `Supported`, `Connecting`, `Attached` | blocks that break without support (carpets, snow, plants, beds, crops), blocks that join their neighbours (fences, panes, walls, stairs), and blocks that hang on a block (ladders, lanterns, signs, banners, pots, candles) |
| `Fluid`, `LavaFire` | water, lava, bubble columns, coral and the blocks that hold water; lava setting fire around it on random ticks |
| `Fire` | fire and soul fire: ageing, burning blocks away, spreading, priming TNT, lighting a portal frame |
| `SpecialBlock` | campfire, cobweb, powder snow, nether portal frames, carved pumpkin, dried ghast, turtle eggs, frogspawn, sniffer egg |
| `Vine`, `Growth`, `BoneMeal`, `RandomTicked`, `Weathering` | cactus, sugar cane, bamboo, chorus, kelp, vines, glow lichen; growth on random ticks and with bone meal; ice melting, amethyst; copper weathering |
| `Ground`, `Loot` | farmland and paths, leaves, snowy grass, mushroom blocks, the tickers of beacons, end gateways, trial spawners and vaults; ores, infested blocks and spawners; the list of the block classes that stay inert, with the reason for each |

### Entities

| Module | Contents |
|---|---|
| `Redstone.Entity.Basic`, `Data.*`, `Geometry`, `Touch`, `Still` | the entities of a level, their saved data, their boxes, how an entity tells the blocks it touches (`applyEffectsFromBlocks`), and entities at rest (pressure plates, tripwire) |
| `Redstone.Entity.Physics`, `Fluid` | `Entity.move` with collisions, gravity, friction, bounce, cobwebs and powder snow; entities in water and lava |
| `Redstone.Entity.Item`, `ItemDrop`, `FallingBlock`, `ExperienceOrb` | dropped items (merging, despawning, cactus, fire), items that leave a block, falling blocks, experience orbs |
| `Redstone.Entity.PrimedTnt`, `Tnt.*` | primed TNT and explosions: rays, block resistance, the game's hash-set order, drops that decay, entities hurt and pushed away |
| `Redstone.Entity.Minecart` (with `Minecart.Container`, `Slots`, `Tables`) | minecarts on every rail (`OldMinecartBehavior`), with chests, hoppers, furnaces, TNT and command blocks; detector rails; comparators reading a minecart |
| `Redstone.Entity.Push`, `PistonPush` | minecarts that stop at and push each other, boxes that are obstacles; entities moved by pistons and slime |
| `Redstone.Entity.Projectile`, `Clip` | arrows, snowballs, eggs, fireballs and wind charges: flight through air, water, lava and fire, hits on blocks and minecarts, arrows in the ground, the burst of a wind charge |
| `Redstone.Entity.Lightning`, `Hanging` | lightning bolts (rods, copper, fire); item frames (what a comparator reads, falling off) |

### Propositions

The modules of `formal/RedstoneProps`; [formal/RedstoneProps/README.md](formal/RedstoneProps/README.md)
says more.

| Module | Contents |
|---|---|
| `RedstoneProps.Spec.*` | what a regular semi-seamless 3×3 piston door is, after the community rules for piston doors, and its volume and speed records; `vanilla`, the interpretation of the real game, not constructed yet |
| `RedstoneProps.SmallestSemiSeamless3x3Door` | open problem: such a door without entities fits in fewer than 56 blocks, the record |
| `RedstoneProps.FastestSemiSeamless3x3Door` | open problem: such a door without entities opens in fewer than 6 game ticks, faster than the record |

## What is left out

The model leaves out, by decision: **mobs** (their AI, health, motion, and everything that
makes one), **the player as an entity** (inventory, menus beyond the container it opened,
movement), **other dimensions** and portal travel, **`ItemStack.useOn`** (placing blocks and
what items do to a block from a player's hand), **command semantics**, **structure templates**,
**boats and armour stands in motion**, **lectern menus**, **`NewMinecartBehavior`** and the
experimental redstone wire, **world-generation features** (trees, huge mushrooms, azalea trees,
huge fungi, bone-meal vegetation on grass, nylium and moss), **fireworks, potions, tridents'
enchantments and ender pearls**, and **the weather cycle, world-border changes (pistons check the default border), raids and mob
spawning**. Beyond these the engine has bounds: fuel for loops the game leaves unbounded
(nested updates, block events, piston resolution), orders that depend on Java identity hash
codes, the chunks of the test world, and item data whose effect is given by components rather
than by the item.

Where the model meets any of this it sets `Level.overflow` instead of going on with a wrong
state, and the runner fails the scenario. Each
module lists what it leaves out, and why, in its docstring.

## Testing against the server

The model is tested against the official 26.3 server: a *scenario* (a small world and the
actions applied to it) is run on the server, which records a *trace* of every game tick, and
the model must reproduce the trace exactly.

* `conformance/data/scenarios/<unit>/*.json` and `conformance/data/traces/<unit>/*.trace.json`:
  13933 scenarios in 53 units, all replayed by `conformance/driver/driver.py`.
* `conformance/data/pending`: 26 recorded scenarios the model does not reproduce. Every one of
  them waits for something left out by decision (a mob, the player's inventory or menu,
  `ItemStack.useOn`, a boat or armour stand in motion, a portal, a loot table), and each is
  named with its reason in the docstring of the module that owns it. `driver.py --pending`
  runs them and lists those that agree now.
* Traces come from the server only and are never edited. When the model disagrees with a
  trace, the model is wrong.

The runner (`conformance/runner`, executable `runner`) runs scenarios through the model and
prints one JSON line per scenario: its status (`pass`, `diverged`, `overflow`, `error`), the
first game tick that differs and the differences. `driver.py` runs it on batches of scenarios
in parallel, prints `FAIL` lines for the scenarios that differ, the self-check of the container
signal and the summary, and with `--json FILE` writes every result.

The formats and exactly what is compared are in
[conformance/data/FORMAT.md](conformance/data/FORMAT.md); every script of `conformance/` in
[conformance/README.md](conformance/README.md).

To record new scenarios, install the reference environment outside the repository
(`conformance/minecraft/setup.sh`: a JDK, the server, its reports and decompiled sources for
reading), then:

```sh
source conformance/minecraft/env.sh
conformance/fuzz/fuzz.py --palette conformance/data/palettes/lever.json --count 60 --size 5x3x5 \
  --ticks 30 --seed 1 --out conformance/data/scenarios/lever
conformance/recorder/record.sh conformance/data/scenarios/lever   # runs the real server
python3 conformance/driver/driver.py conformance/data/scenarios/lever
python3 conformance/driver/driver.py --pending conformance/data/pending/scenarios/<unit>
```

### On a cluster

Recording needs more than a login node. With Slurm:

```sh
export SLURM_PARTITION=<partition>     # conformance/recorder/record.sh submits its own jobs
```

## Contributing

Questions and bug reports go to
[GitHub issues](https://github.com/humanfia/formal-redstone/issues). Pull requests are
welcome. Please follow the project conventions:

* Coordinates follow the game: east is `+x`, up is `+y`, south is `+z`.
* Definitions follow the game's code and carry its names, so that they can be read side by
  side with it.
* A component defines `behaviour : Block → Behaviour` as `{ Behaviour.inert self with ... }`,
  overriding the methods its Java class overrides; `Redstone.Component.Lever` and
  `Redstone.Component.Lamp` are the models. The Java classes each component owns are listed in
  `conformance/extract/components.json`; `formal/Redstone/Redstone/Mechanics/Dispatch.lean` and
  `formal/Redstone/Redstone/Block/Generated/*` are generated and never edited by hand.
* What the model cannot represent calls `Level.setOverflow` and is listed in the module
  docstring under what is left out.
* Traces come from the server only (`conformance/recorder/record.sh`).
* A proved theorem depends on Lean's three standard axioms only. A statement that is not
  proved yet may be written as a theorem whose proof is missing (`sorry`). No `admit`,
  `native_decide` or new axiom.
* In a `.lean` file the word `sorry` stands only where a proof is missing, never in a comment
  or a docstring (write `sorryAx` or "a missing proof" there), so that a search for it finds
  real gaps only. The tactic `stop` and `sorryAx` used by name leave a proof out as well.
* Nothing makes Lean skip its kernel or leave proofs out wholesale: no option
  `debug.skipKernelTC` (with it Lean accepts a false theorem that depends on no axiom),
  `debug.byAsSorry`, `debug.proofAsSorry` or `debug.terminalTacticsAsSorry` (they put a
  missing proof in the place of proofs without the word), and no call of the functions
  `addDeclWithoutChecking` or `addDeclCore`.

## License

[MIT](LICENSE) © 2026 Humanfia
