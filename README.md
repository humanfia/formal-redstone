# redstone-formalization

> A formalization of Minecraft: Java Edition redstone in Lean 4.

This project formalizes Minecraft redstone in [Lean 4](https://lean-lang.org). The model
(`Redstone.lean` and what it imports) depends on Lean alone; the propositions and their proofs
use [Mathlib](https://github.com/leanprover-community/mathlib4). The Lean library is called
`Redstone`.

It has three parts:

1. **The model.** Every block of the game with its block states, the redstone components and
   the blocks around them, the entities a circuit can touch (items, falling blocks, primed TNT,
   minecarts, projectiles, lightning, experience orbs, item frames), and the engine that runs
   them: power, neighbour and shape updates, scheduled block and fluid ticks, block events,
   random ticks, light, drops, and the phases of a game tick in the game's order.
2. **The tests.** The model is executable and is compared with the real server, game tick by
   game tick, on 15282 recorded scenarios.
3. **The theorems.** Statements about concrete circuits (gates, latches, clocks, adders,
   piston doors, item sorters, ...) proved against the model by letting the Lean kernel
   evaluate it, with no axiom beyond Lean's standard three. A statement that is not proved
   yet may be written as a theorem whose proof is missing (`sorry`); the CI lists these.

The reference is **Minecraft: Java Edition 26.3**. Definitions follow the game's code and carry
its names, so that they can be read side by side with it.

## Install

Install [elan](https://github.com/leanprover/elan), then clone the repository and build it:

```sh
git clone https://github.com/humanfia/redstone-formalization.git
cd redstone-formalization
lake exe cache get
lake build
lake test
```

`lake exe cache get` downloads a prebuilt Mathlib, which saves compiling it yourself.
`lake build` builds the model and checks every proof file; `lake test` replays the recorded
scenarios through the model and needs no Minecraft. The last line of `lake test` is
`15282 of 15282 scenarios agree with the server` on `main` today.

## Usage

Import the whole model, or only the modules you need:

```lean
import Redstone
```

To use it from another Lake project, add it to that project's `lakefile.toml`:

```toml
[[require]]
name = "Redstone"
git = "https://github.com/humanfia/redstone-formalization.git"
rev = "main"
```

To prove something about a circuit, `import Redstone.Props.Proof.Circuit` and follow
[Redstone/Props/Proof/README.md](Redstone/Props/Proof/README.md).

### Verify a 3×3 piston door

With Python 3.11+ and JDK 25 on the path, run a Redstone Bench block list in a fresh
Java 26.3 overworld. The judge checks quartz panel and hallway geometry, piston transport,
repeated single-input cycles and a solid surround. The report gives the tested contained
volume and the result of driving the same port with dust and a repeater.

```sh
python tools/door/verify.py tools/door/examples/quartz-3x3.json
```

The [rules, submission format and evidence replay guide](tools/door/README.md) explains the
smallest semi seamless category and how to reproduce the positive and negative controls.

## Layout

The library has two parts, and the definitions never import the propositions (CI checks it).

```
Redstone/Defs/    definitions: the game (Basic, Block, Component, Entity, World, Mechanics),
                  what a property means (Spec), what is observed of a level (Observations),
                  and the axioms guard
Redstone/Props/   propositions: proof tools (Proof), lemmas (Lemmas, with the facts about
                  the specifications in Lemmas/Spec), proved circuits (Theorems), open
                  problems (Problems, the only place for a missing proof), and the theorems
                  that take hours of kernel time (Exhaustive, not built by CI)
```

Namespaces do not follow the directories: a model declaration is in `Redstone`, a theorem in
`Redstone.Theorems.…`, as before.

## What is modelled

Every row is a group of modules; the module docstrings say which Java classes each one
follows, what it does, and what it leaves out. The behaviour of the model is checked by the
recorded scenarios that `lake test` replays, one directory of `tests/scenarios` per unit of
work ("Testing against the server" below).

### Foundations and blocks

| Module | Contents |
|---|---|
| `Redstone.Defs.Basic.*` | directions, positions, signals, boxes, NBT, the game's two random generators (`Random`, `Xoroshiro`), single-precision arithmetic on rationals (`Float32`), loot that depends on chance (`Loot`), item lookup without strings (`ItemKey`) |
| `Redstone.Defs.Basic.PosMap` | finite maps on positions as a canonical trie that the kernel evaluates cheaply; the representation of worlds and of block entities |
| `Redstone.Defs.Block.Generated.*` | all 1286 blocks of 26.3 with their properties, attributes, shapes, items, tags, fluid states and what lava ignites, generated from the server (`tools/README.md`) |
| `Redstone.Defs.Block.Basic`, `Support`, `FaceShape`, `Fluid`, `Weathering` | block states, the faces of shapes in exact arithmetic (`getFaceShape`, `isFaceFull`), fluid states, the stages of copper |
| `Redstone.Defs.Block.Entity.*` | the saved data of every block entity type the model reads |
| `Redstone.Defs.World.Level` | blocks, block entities, scheduled block and fluid ticks, block events, entities, clock, weather, and the game rules for random ticks, drops and fire spread |
| `Redstone.Defs.World.Light` | block light, sky light and raw brightness of a cell, with the dampening and face occlusion of every block state, computed where it is asked for |

### Engine

| Module | Contents |
|---|---|
| `Redstone.Defs.Mechanics.Behaviour` | the reactions of a block (`BlockBehaviour`) and the monad they run in |
| `Redstone.Defs.Mechanics.Update` | `setBlock`, neighbour and shape updates, the neighbour updater, destroying blocks and their drops (`dropResources`, `popResource`, `getDrops`) |
| `Redstone.Defs.Mechanics.Power` | strong and weak power, conductors |
| `Redstone.Defs.Mechanics.Tick` | the phases of a game tick: scheduled block ticks, fluid ticks, random ticks, block events, entities, block entities |
| `Redstone.Defs.Mechanics.Fluid` | the flow of water and lava |
| `Redstone.Defs.Mechanics.RandomTick` | random ticks, in the game's order over the chunks of the test world; the compiled and the kernel versions of its draws are proved equal |
| `Redstone.Defs.Mechanics.PistonMotion` | which blocks a piston moves, and in which order |
| `Redstone.Defs.Mechanics.Input` | the actions of a scenario (`use`, `use_item`, `set`, `destroy`, `summon`, `kill`) and schedules of them |
| `Redstone.Defs.Mechanics.Dispatch` | which component gives each block its behaviour (generated from `tools/gen/components.json`) |

### Components

| Module | Contents |
|---|---|
| `Redstone.Defs.Component.Dust`, `Torch`, `Repeater`, `Diode`, `Comparator`, `Observer` | wire, torches and the block of redstone, repeater, comparator, observer |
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
| `Redstone.Defs.Entity.Basic`, `Data.*`, `Geometry`, `Touch`, `Still` | the entities of a level, their saved data, their boxes, how an entity tells the blocks it touches (`applyEffectsFromBlocks`), and entities at rest (pressure plates, tripwire) |
| `Redstone.Defs.Entity.Physics`, `Fluid` | `Entity.move` with collisions, gravity, friction, bounce, cobwebs and powder snow; entities in water and lava |
| `Redstone.Defs.Entity.Item`, `ItemDrop`, `FallingBlock`, `ExperienceOrb` | dropped items (merging, despawning, cactus, fire), items that leave a block, falling blocks, experience orbs |
| `Redstone.Defs.Entity.PrimedTnt`, `Tnt.*` | primed TNT and explosions: rays, block resistance, the game's hash-set order, drops that decay, entities hurt and pushed away |
| `Redstone.Defs.Entity.Minecart` (with `Minecart.Container`, `Slots`, `Tables`) | minecarts on every rail (`OldMinecartBehavior`), with chests, hoppers, furnaces, TNT and command blocks; detector rails; comparators reading a minecart |
| `Redstone.Defs.Entity.Push`, `PistonPush` | minecarts that stop at and push each other, boxes that are obstacles; entities moved by pistons and slime |
| `Redstone.Defs.Entity.Projectile`, `Clip` | arrows, snowballs, eggs, fireballs and wind charges: flight through air, water, lava and fire, hits on blocks and minecarts, arrows in the ground, the burst of a wind charge |
| `Redstone.Defs.Entity.Lightning`, `Hanging` | lightning bolts (rods, copper, fire); item frames (what a comparator reads, falling off) |

### Proofs

| Module | Contents |
|---|---|
| `Redstone.Props.Proof.*` | the proof foundation: levels from lists of blocks, checkpoints and the command `checkpoints`, `circuit_decide`, rest for ever (`Quiescent`, `QuiescentBE`), cycle certificates, the frame rule stated and refuted at distance 2 (`Frame`), `assert_standard_axioms`; `Smoke.lean` is the regression guard of the model |
| `Redstone.Props.Lemmas.*` | generic lemmas about single components and parts of the engine (43 files), among them time-shift invariance of a tick for three classes of levels (`ShiftInvariant/*`) and the rest states of a dust line and a repeater chain of any length (`DustWhole`, `RepeaterWhole`) |
| `Redstone.Defs.Spec.*` | specifications: what it means for a contraption to be a working piston door (`PistonDoor`), a regular semi-seamless 3×3 door and its volume and speed categories (`SemiSeamless3x3`, `SemiSeamless3x3Speed`). Definitions only; the lemmas about them are in `Redstone.Props.Lemmas.Spec.*` |
| `Redstone.Props.Theorems.*` | concrete circuits: 266 files, in the 17 directories of `Redstone/Props/Theorems` ([Redstone/Props/Proof/README.md](Redstone/Props/Proof/README.md), "The theorems"). Every proof is complete |
| `Redstone.Props.Problems.*` | open problems: statements about the specifications whose proofs are missing, the only place where a missing proof is allowed (`tools/check_words.py`). Today the three piston door records and `vanilla`, the interpretation of the real game they are about ([docs/semi-seamless-3x3.md](docs/semi-seamless-3x3.md)). A statement moves to `Redstone/Props/Theorems` when it is proved |
| `Redstone.Props.Exhaustive.*` | theorems that take hours of kernel time: the 4-bit adder for all 512 inputs, the item sorter, the dropper T flip-flop, Etho's hopper clock. Not a default target. |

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
state, the test runner fails the scenario, and every theorem states `overflow = false`. The
whole list, with the reason for each item and the modules that document it, is
[docs/scope.md](docs/scope.md).

## Testing against the server

The model is tested against the official 26.3 server: a *scenario* (a small world and the
actions applied to it) is run on the server, which records a *trace* of every game tick, and
the model must reproduce the trace exactly.

* `tests/scenarios/<unit>/*.json` and `tests/traces/<unit>/*.trace.json`: 15282 scenarios in
  55 units, all replayed by `lake test` and by CI. They include
  `tests/scenarios/theorems`, a scenario for every run a theorem talks about, so that the
  circuits that are proved are also checked on the real server
  ([tests/scenarios/theorems/README.md](tests/scenarios/theorems/README.md)).
* `tests/pending`: 26 recorded scenarios the model does not reproduce. Every one of them
  waits for something left out by decision (a mob, the player's inventory or menu,
  `ItemStack.useOn`, a boat or armour stand in motion, a portal, a loot table), and each is
  named with its reason in the docstring of the module that owns it.
* Traces come from the server only and are never edited. When the model disagrees with a
  trace, the model is wrong.

The formats and exactly what is compared are in [tests/FORMAT.md](tests/FORMAT.md); the
harness that drives the server in [tools/harness/README.md](tools/harness/README.md); every
script in [tools/README.md](tools/README.md).

To record new scenarios, install the reference environment outside the repository
(`tools/mc/setup.sh`: a JDK, the server, its reports and decompiled sources for reading), then:

```sh
source tools/env.sh
tools/fuzz.py --palette tests/palettes/lever.json --count 60 --size 5x3x5 --ticks 30 --seed 1 --out tests/scenarios/lever
tools/record.sh tests/scenarios/lever        # runs the real server, writes tests/traces/lever
lake exe difftest tests/scenarios/lever      # runs the model and compares
lake exe difftest tests/pending/scenarios/<unit>
```

### On a cluster

Building the proofs and recording need more than a login node. With Slurm:

```sh
export SLURM_PARTITION=<partition>           # tools/record.sh submits its own jobs with srun
source tools/env.sh && tools/setup-worktree.sh && mkdir -p .lake/logs
printf 'source tools/env.sh\nlake build\nlake test\n' > .lake/logs/job.sh
srun -c 16 --mem 48G bash .lake/logs/job.sh > .lake/logs/job.log 2>&1
```

A full `lake build` checks about 320 proof files; give it 48 GB (the heavy files are chained so
that no two are checked at once, `Redstone/Props/Proof/README.md`). `RedstoneExhaustive` needs a node
of its own (`lake build RedstoneExhaustive`; the costs are in `Redstone/Props/Proof/README.md`).

## What is proved

A theorem here is about a **concrete circuit**: a fixed level, written down block by block, and
a fixed schedule of inputs. It states what the circuit shows after given game ticks (a lamp, a
piston, the items in a chest, a signal strength), and that the model never reached one of its
bounds (`overflow = false`), under the real rules of the game (`rules`). The kernel checks it by
evaluating the model one game tick at a time between written-out checkpoints; nothing is
trusted but the kernel. `assert_standard_axioms` after a theorem fails the build unless it
depends on nothing but `propext`, `Classical.choice` and `Quot.sound`. 1701 of the 1725
theorems under `Redstone/Props/Theorems`, `Redstone/Defs/Spec` and `Redstone/Props/Problems` are followed by one. Of
the other 24, 21 are helpers stated next to them (for instance the sixteen cases of
`Analog/Encoder.lean`), and 3 are the piston door records of `Redstone/Props/Problems`, whose
proofs are missing ([docs/semi-seamless-3x3.md](docs/semi-seamless-3x3.md)). A missing proof
anywhere else fails the word check of the CI. Most generic lemmas of
`Redstone/Props/Lemmas` have none of their own. After the proofs are built, the CI also runs
`lake env lean --run tools/AxiomAudit.lean` over every declaration of the library, helpers,
lemmas and the model included. It fails on any axiom beyond these three, with one exception:
a declaration that lacks a proof, or uses one that does, depends on `sorryAx`, and the audit
lists it without failing. The method,
its cost and its limits are in [Redstone/Props/Proof/README.md](Redstone/Props/Proof/README.md) and
[docs/proof-feasibility.md](docs/proof-feasibility.md); what every proof file costs to check is
in [docs/theorem-build-times.md](docs/theorem-build-times.md).

| Directory of `Redstone/Props/Theorems` | What is proved there |
|---|---|
| `Basics` | the eight worked examples: lever and lamp, torch inverter, repeater delay, dust decay, RS latch, sticky piston, hopper pair, repeater clock |
| `Wire` | signal transport: dust range, redirection, diagonal cuts, repeater chains, slab staircase, torch ladder and tower, dot and cross, two-way repeater |
| `Logic` | every two-input gate, three-input gates, majority, multiplexer, comparator XOR, piston gates; full truth tables |
| `Pulse` | pulse generators, limiters, extenders, edge detectors |
| `Clock` | repeater, torch, comparator and rapid clocks, burnout; all but the rapid clock proved to run for ever |
| `Memory` | latches, D, JK and T flip-flops (also of torches and dust only), piston memory, analog memory, ripple counter, shift register, a 2×2 RAM |
| `Analog` | comparator modes, subtraction, maxima, the signal ladder and thermometer over all sixteen strengths, a strength-to-binary encoder, analog sources |
| `Arithmetic` | half, full, 2-bit and 4-bit adders, a comparator full adder, the analog adder, a line decoder, 7-segment decoders for two bits and for the digits 0 to 9 |
| `PistonBasic`, `PistonStructure` | single pistons (push limit, quasi-connectivity, BUD, block dropping, clocks, instant wire); slime and honey structures, zero-tick pulses, the flying machine (one stroke, with a certificate) |
| `PistonDoor` (with `Redstone/Defs/Spec/PistonDoor.lean`) | doors that satisfy `Spec.PistonDoor.Works`: 2×2, flush 2×2, hidden 1×2 and 2×1, two 3×3 doors; iron doors, trapdoors, gates, double door, airlock |
| `Observer` | pulses, chains, clocks, update detection, observers and pistons, doorbell, pulse multiplier |
| `Hopper`, `ContainerSignal`, `Dropper` | item transfer, hopper clocks and rings (for ever), comparators on containers, item counter, item sorter, Etho's hopper clock, dropper elevator and T flip-flop, randomizer |
| `RailMisc`, `Misc` | powered and activator rails, the remaining components; ABBA circuit, sequencer, combination lock, delay line |

For each directory, the table in [Redstone/Props/Proof/README.md](Redstone/Props/Proof/README.md) names the
file that lists what is proved there and what is not.

**For ever.** Where a circuit comes to rest, the statement holds for every later game tick
(`Quiescent`, `QuiescentBE`). Clocks have a cycle certificate (after one period the level is
itself shifted in time), and for levels of plain blocks, redstone components and pistons, of
hoppers and containers among inert blocks, and of hoppers, chests and barrels beside reacting
redstone components, a game tick is proved to commute with the time shift
(`Redstone/Props/Lemmas/ShiftInvariant`), so those clocks are proved periodic for ever.

**Exhaustive.** `RedstoneExhaustive` proves the 4-bit ripple-carry adder correct for all 512
inputs (and every single lever flip between them), the item sorter for every item until its
chest is full, the dropper T flip-flop for its first 2048 pulses and Etho's hopper clock for
hundreds of periods with one, two and three items.

**What is not proved**, and why:

* **No frame rule.** "Blocks far away do not matter" is stated (`Redstone/Props/Proof/Frame.lean`),
  proved **false at distance 2** (dust sends neighbour updates two blocks away) and open beyond.
  So every theorem is about a complete level, and a circuit built of proved parts is evaluated
  as a whole: there are no statements "for every length n" about a run, and the 4-bit adder is
  not composed from full adders.
* **Whole-delay lemmas** about a component over an arbitrary level exist only as
  characterisations of rest states (`DustWhole`, `RepeaterWhole`); the delay of a chain as a
  statement about a run is proved for concrete chains.
* **Bounded runs where "for ever" is not reached**: Etho's hopper clock, which has a piston next
  to a container, and the dropper T flip-flop are proved for the runs above, not for ever; the
  item sorter is proved up to a full chest; the flying machine has a one-period certificate,
  and its flight for ever is conditional on translation invariance, which is not proved.
* **Not built**: the letters A to F of a hexadecimal 7-segment display.
* **Circuits whose evaluation moves an entity** (dropped items, minecarts, primed TNT,
  projectiles) are out of reach of the kernel: entity motion is computed in `Float`, which the
  kernel cannot evaluate. They are modelled and tested against the server, not proved.

## Contributing

Questions and bug reports go to
[GitHub issues](https://github.com/humanfia/redstone-formalization/issues). Pull requests are
welcome. Please follow the project conventions:

* Coordinates follow the game: east is `+x`, up is `+y`, south is `+z`.
* Definitions follow the game's code and carry its names, so that they can be read side by
  side with it.
* A component defines `behaviour : Block → Behaviour` as `{ Behaviour.inert self with ... }`,
  overriding the methods its Java class overrides; `Redstone.Component.Lever` and
  `Redstone.Component.Lamp` are the models. The Java classes each component owns are listed in
  `tools/gen/components.json`; `Redstone/Defs/Mechanics/Dispatch.lean` and
  `Redstone/Defs/Block/Generated/*` are generated and never edited by hand.
* What the model cannot represent calls `Level.setOverflow` and is listed in the module
  docstring under what is left out (and, if it is a new kind of exclusion, in
  [docs/scope.md](docs/scope.md)).
* Traces come from the server only (`tools/record.sh`).
* A proved theorem depends on Lean's three standard axioms only: `assert_standard_axioms`
  after it fails the build otherwise, and the CI audits every declaration
  (`tools/AxiomAudit.lean`). A statement that is not proved yet may be written as a theorem
  whose proof is missing (`sorry`), without `assert_standard_axioms`. The CI does not fail on
  it: the word check over every `.lean` file, comments included (`tools/check_words.py`),
  lists the lines with a missing proof, and the audit lists the declarations of the library
  that lack a proof or depend on one that does. The word check still rejects `admit`,
  `native_decide` and new axioms (the keyword `axiom` anywhere in code), and the audit every
  axiom but `sorryAx` and the standard three.
* In a `.lean` file the word `sorry` stands only where a proof is missing, never in a comment
  or a docstring (write `sorryAx` or "a missing proof" there), so that the list of the CI has
  real gaps only. The tactic `stop` and `sorryAx` used by name leave a proof out as well and
  are listed with them.
* Nothing makes Lean skip its kernel or leave proofs out wholesale. With the option
  `debug.skipKernelTC` Lean accepts a false theorem that depends on no axiom, so the audit
  cannot see it; the options `debug.byAsSorry`, `debug.proofAsSorry` and
  `debug.terminalTacticsAsSorry` put a missing proof in the place of proofs without the
  word. The word check rejects these options, and the functions `addDeclWithoutChecking` and
  `addDeclCore`, in every tracked file that can configure or call Lean (Lean files,
  `lakefile.toml`, the workflows, scripts), comments included. The documentation is the
  only place to write their names.

## License

[MIT](LICENSE) © 2026 Humanfia
