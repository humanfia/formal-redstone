# redstone-formalization

> A formalization of Minecraft: Java Edition redstone in Lean 4.

This project formalizes Minecraft redstone in [Lean 4](https://lean-lang.org). It is one
repository with three parts:

* `model/`: the model, a Lake project in pure Lean that depends on Lean alone (`Redstone.*`).
* `props/`: propositions about it, a Lake project that requires the model and
  [Mathlib](https://github.com/leanprover-community/mathlib4) (`RedstoneProps.*`).
* `conformance/`: everything that relates the model to the real server: the server environment,
  the recorder, the runner, the driver, and the recorded scenarios and traces.

The reference is **Minecraft: Java Edition 26.3**. Definitions follow the game's code and carry
its names, so that they can be read side by side with it.

## A sound subset of the game

The propositions are about piston doors: a regular semi-seamless 3×3 piston door without
entities, smaller or faster than the records. They used to be stated about `vanilla`, an
interpretation of the real game that was never constructed (`vanilla := sorry`), so they could
not be proved: Lean knows nothing about an undefined term.

The model is therefore a *vanilla redstone subset*, built to be **sound, not complete**:

* **A palette.** It covers 26 blocks, the ones entity-free piston doors are made of (below), and
  no entities. A state outside the palette cannot be written.
* **Partial semantics.** Every reaction runs in a monad that can fail,
  `M := ReaderT Env (StateT Level Option)`; a game tick is `Level.step : Level → Option Level`,
  an action from outside `Level.input`. Failing means *out of the subset*: the game would do
  something here that the model does not reproduce exactly (drop an item, touch a block outside
  the palette, burn out a torch, ...), so the model says nothing. When the model answers, its
  answer is the game's.
* **Time-invariant state.** A level has no clock: scheduled ticks store how long remains until
  they are due. A circuit at rest is literally a fixed point of `Level.step`, so statements about
  concrete doors can be decided by evaluation.

A design that leaves the subset is rejected by the specification rather than simulated wrongly.
In return, only some statements carry over to the real game: those that say a door *exists*
transfer, lower bounds ("no door is smaller") hold within the subset only. What is assumed, and
why, is in [model/TRUST.md](model/TRUST.md); the design and the decisions
behind it are in [model/DESIGN.md](model/DESIGN.md).

The previous model covered the whole game (every block, the entities a circuit can touch, about
92k lines, checked on 13933 recorded scenarios). It, its extraction scripts and its fuzzers are
deleted; git history keeps them.

The work has three parts:

1. **The model.** The blocks of the palette with their states, the redstone components, and the
   engine that runs them: power, neighbour and shape updates, scheduled ticks, block events, the
   moving blocks of pistons, and the phases of a game tick in the game's order. There are no
   players in the world: a build is written directly, as `/setblock` writes it, and its input
   device (a lever or a button, as the community rules allow) is used between game ticks, with
   player input and with repeater input.
2. **The conformance tests.** The model is executable and is compared with the real server,
   game tick by game tick, on 1738 small recorded scenarios, each testing one mechanism.
3. **The propositions.** Two open problems: a regular semi-seamless 3×3 piston door without
   entities smaller, and one faster, than the records, stated as theorems whose proofs are
   missing (`sorry`). The interpretation they are about is `core`, computed from the model;
   `vanilla := sorry` is gone, and nothing but these two proofs depends on `sorryAx`.

## The palette

| Kind | Blocks |
|---|---|
| Background | `air`, `stone`, `quartz_block` |
| Structure | `glass`, `obsidian`, `stone_slab`, `white_glazed_terracotta` |
| Wiring | `redstone_wire`, `redstone_block`, `target` |
| Components | `redstone_torch`, `redstone_wall_torch`, `repeater`, `comparator`, `observer`, `dropper` (empty) |
| Pistons | `piston`, `sticky_piston`, `piston_head`, `moving_piston`, `slime_block`, `honey_block` |
| Inputs | `lever`, `stone_button`, `oak_button` |
| Probe | `redstone_lamp` |

Each is there for a reason (DESIGN.md, §2). Blocks that react to entities (pressure plates,
tripwire, sculk sensors), containers other than an empty dropper, fluids, fire and falling blocks
are left out on purpose.

## Install

Install [elan](https://github.com/leanprover/elan), then clone the repository and build the
model:

```sh
git clone https://github.com/humanfia/formal-redstone.git
cd formal-redstone/model
lake build
```

That builds the model and nothing else, and downloads nothing.

To compare the model with the recorded server traces, build the runner and run the driver from
the root of the repository; neither needs Minecraft:

```sh
(cd conformance/runner && lake build)
python3 -I conformance/driver/driver.py          # every scenario under conformance/data/scenarios
```

Its last line has the form

```
K of N scenarios agree with the server (M of them leave the subset, as expected)
```

A scenario agrees when the model reproduces every frame of its trace, or, for a scenario marked
`"expect": "outOfSubset"`, when the model refuses to answer. On this branch the last line is
`1738 of 1738 scenarios agree with the server (102 of them leave the subset, as expected)`, and
CI runs the driver as it is. `--allow-out-of-subset` also accepts a scenario that leaves the
subset without expecting to, for work in progress on a component.

The propositions are a second Lake project, which downloads Mathlib on first use. It has no
default target, so a bare `lake build` there builds nothing: name what to build.

```sh
cd props
lake exe cache get                               # a prebuilt Mathlib, instead of compiling it
lake build RedstoneProps                         # every module
lake test                                        # the checks: axioms, facts about `core`
```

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
subDir = "model"
```

## Layout

```
model/                    the model: Basic, Block, World, Mechanics, Component, modules
                          `Redstone.*`; Lean alone. DESIGN.md, TRUST.md
props/                    the propositions, by subject: RedstoneProps/Game.lean and Core.lean
                          (what they are stated about), RedstoneProps/PistonDoor/… (definitions
                          and statements of each kind of door); the checks under Checks/
conformance/data/         scenarios and traces (FORMAT.md)
conformance/runner/       the Lean runner: runs scenarios through the model (Lake package)
conformance/driver/       driver.py: runs the runner over many scenarios and sums up
conformance/recorder/     records traces on the real server
conformance/minecraft/    the reference environment of the server
```

Namespaces do not follow the directories: a model declaration is in `Redstone`, a definition
of a specification in `Redstone.Spec.…`, an open problem in `Redstone.Problems.…`.

## What is modelled

Every row is a group of modules; the module docstrings say which Java classes each one
follows, what it does, and what leaves the subset.

### Foundations, blocks and the world

| Module | Contents |
|---|---|
| `Redstone.Basic.*` | directions (`Direction`), positions (`Pos`), signal strength (`Signal`), boxes and their volume (`Box`), iteration (`Iterate`) |
| `Redstone.Basic.PosMap` | finite maps on positions as a canonical trie that the kernel evaluates cheaply; the representation of worlds and of block entities |
| `Redstone.Block.Props` | the values of the block state properties of the palette, with their names |
| `Redstone.Block.State` | the 26 blocks of the palette (`BlockId`) and their states (`Block`), written and parsed as the game writes them |
| `Redstone.Block.Attrs` | what does not depend on the surroundings: air, conductor, push reaction, sturdy faces; read off the server's data for every state of the palette |
| `Redstone.Block.Entity` | the block entities of the subset: moving pistons, comparators and empty droppers |
| `Redstone.World.Basic` | worlds: finitely many blocks that are not air, compared as terms |
| `Redstone.World.Level` | the level: blocks inside a region and a fixed background outside it, block entities, scheduled ticks with their remaining delay, block events, recent torch toggles, the drop mode; no clock |

### Engine

| Module | Contents |
|---|---|
| `Redstone.Mechanics.Behaviour` | the reactions of a block (`BlockBehaviour`), the monad `M` they run in, and failing out of the subset |
| `Redstone.Mechanics.Update` | `setBlock` with its flags, neighbour and shape updates, the neighbour updater, scheduling ticks and block events, drops (`DropMode`) |
| `Redstone.Mechanics.Power` | strong and weak power, conductors |
| `Redstone.Mechanics.Tick` | the phases of a game tick that act in the subset: scheduled ticks, block events, block entities |
| `Redstone.Mechanics.Dispatch` | which component gives each block its behaviour; `Level.step` |
| `Redstone.Mechanics.Input` | the actions from outside (`use`, `set`, `destroy`), schedules of them, `Level.input` |
| `Redstone.Mechanics.PistonMotion` | which blocks a piston moves, and in which order (`PistonStructureResolver`) |

### Components

| Module | Contents |
|---|---|
| `Redstone.Component.Dust` | redstone wire |
| `Redstone.Component.Torch` | redstone torches and wall torches |
| `Redstone.Component.Simple` | the block of redstone, the target, the redstone lamp, the dropper |
| `Redstone.Component.Diode`, `Repeater`, `Comparator` | what repeaters and comparators share; repeaters; comparators |
| `Redstone.Component.Observer` | observers |
| `Redstone.Component.Lever`, `Button` | levers; stone and oak buttons |
| `Redstone.Component.Piston` | pistons, sticky pistons, piston heads, moving blocks |

Every component of the palette is modelled. What each leaves out, and so refuses to answer,
is listed in the docstring of its module ("What is left out").

### Propositions

The modules of `props`; [props/README.md](props/README.md)
says more.

| Module | Contents |
|---|---|
| `RedstoneProps.Game`, `RedstoneProps.Core` | what an interpretation of the game is, with the input devices the community rules allow; `core`, the one built from the model |
| `RedstoneProps.PistonDoor.SemiSeamless3x3.Basic`, `.Speed` | what a regular semi-seamless 3×3 piston door is, after the community rules for piston doors, and its volume and speed records |
| `RedstoneProps.PistonDoor.SemiSeamless3x3.Smallest` | open problem: such a door without entities fits in fewer than 56 blocks, the record |
| `RedstoneProps.PistonDoor.SemiSeamless3x3.Fastest` | open problem: such a door without entities opens in fewer than 9 game ticks, faster than the record |

## Testing against the server

The model is tested against the official 26.3 server: a *scenario* (a small world and the
actions applied to it) is run on the server, which records a *trace* of every game tick, and
the model must reproduce the trace exactly wherever it answers.

* `conformance/data/scenarios/<unit>/*.json` and `conformance/data/traces/<unit>/*.trace.json`:
  1738 scenarios in 10 units (`button`, `comparator`, `dropper`, `dust`, `lever`, `observer`,
  `piston`, `repeater`, `torch`, and `oob` for the refusals of the model), each testing one mechanism. How they were chosen is in
  [conformance/README.md](conformance/README.md).
* Traces come from the server only and are never edited. When the model disagrees with a
  trace, the model is wrong.

The runner (`conformance/runner`, executable `runner`) runs scenarios through the model and
prints one JSON line per scenario: its status (`pass`, `diverged`, `outOfSubset`, `error`), the
first game tick that differs or leaves the subset, and the differences. `driver.py` runs it on
batches of scenarios in parallel, prints `FAIL` lines for the scenarios whose outcome is not the
expected one and the summary, and with `--json FILE` writes every result.

The formats and exactly what is compared are in
[conformance/data/FORMAT.md](conformance/data/FORMAT.md); the scripts of `conformance/` in
[conformance/README.md](conformance/README.md).

To record new scenarios, install the reference environment outside the repository
(`conformance/minecraft/setup.sh`: a JDK, the server, its reports and decompiled sources for
reading), write the scenarios by hand (the format is in FORMAT.md), then:

```sh
source conformance/minecraft/env.sh
conformance/recorder/record.sh conformance/data/scenarios/lever   # runs the real server
python3 -I conformance/driver/driver.py conformance/data/scenarios/lever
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
* A component defines `behaviour` as `{ Behaviour.inert self with ... }`, overriding the methods
  its Java class overrides; `Redstone.Component.Lever` is the model.
* Where the game does something the model does not reproduce exactly, the model leaves the
  subset (`outOfSubset`), never approximates; the module docstring lists it under what is left
  out. A block added to the palette comes with its reason in DESIGN.md.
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
