# The redstone subset: design

Status: implemented (waves 0 and 1). Every scenario of the suite agrees with the server
(`1738 of 1738`, 102 of them refusals that are expected). The next milestone is P4: proving
`Achievable core 56`. The trust assumptions are stated precisely in
[TRUST.md](TRUST.md).

> **Decisions (2026-12-09; they override anything below that disagrees)**
> - `Choice := Unit` (§5.3). The palette serves 3×3 piston doors only (§2). Module docstrings and
>   documentation are in English and follow the game's class names.
> - **No players** (2026-12-10). Nothing in the model or the specification is about players.
>   A build is any world written directly, as `/setblock` writes it; how it could be placed by
>   hand is not asked. **Input (revised 2026-12-10):** whatever the community rules allow (§5.5): a
>   lever or a button on any face of an input block in the box, used between game ticks, and the
>   door must work with player input and with repeater input (`Core.activate`). There is no reach, no
>   repeater harness, and no entity policy (the subset has no entities). The model has no
>   placing or breaking by players; the `use` action that remains only serves the test harness,
>   which pulls levers and presses buttons on the server.
> - Drops: the levels of a door forbid them (`DropMode.forbid`): an item in the hallway would be
>   an entity the model does not have. The recorded scenarios run with the game rule
>   `block_drops` off, so the runner tracks none (`DropMode.ignore`).
> - The full model and the full conformance suite are deleted (git history keeps them);
>   the model itself (now `RedstoneCore`) is the subset model. There is therefore no bridge to a full model,
>   and the minimal suite of §7 is the content of `conformance/data/scenarios`.
> - The region of a level is a predicate `Pos → Bool`, not a box, so that the filled exterior of
>   a door can leave it (§3.3).
> - Signals (`Behaviour.signal`, `directSignal`) stay plain numbers that cannot fail. The one
>   signal that depends on something the subset otherwise refuses to look at, the climb of
>   redstone dust onto a moving block, computes that block's top face exactly from its block
>   entity (`Component.Dust.movingTopSturdy`, the port of the full model's `supportMasks`); every
>   other question about the faces of a moving block leaves the subset.

The goal: replace `vanilla := sorry` by a *sound but incomplete* "vanilla redstone subset", so
that the propositions of `RedstoneTheorems` become provable mathematical statements; and
shrink conformance to what the subset needs.

---

## 0. Summary

| Decision | Content |
|---|---|
| D1 Package | The subset model is the library `RedstoneCore` of the Lake package `formal` (since 2026-12-10; before, the package `model`); it imports Lean alone, no Mathlib (`RedstoneTest.Axioms` checks it) |
| D2 Semantics | Partial: every reaction runs in `M := ReaderT Env (StateT Level Option)`; `Level.step : Level → Option Level`. `some` = guaranteed to agree with the game; `none` = out of the subset, no guess |
| D3 Palette | 26 blocks (§2), for entity-free piston doors only; every addition needs a reason |
| D4 State | Time-invariant: scheduled ticks store their remaining delay, not an absolute time; a door at rest is a fixed point of `Level.step` |
| D5 World | A finite map of blocks inside a region (a predicate), a read-only background outside; a write outside the region is `none` |
| D6 Specification | `Java26_3` generalised to `Game`; `vanilla` deleted; a computable `core : Game` built from the model |
| D7 Environment | `Choice := Unit`, justified by the palette (§5.3) |
| D8 Construction | Any world written directly (`/setblock`); the input is a lever or button the rules allow, with player and repeater input (§5.5); drops forbidden (§5.4) |
| D9 Conformance | A minimal suite of small single-mechanism scenarios (§7); complex contraptions are not in CI |
| D10 First milestone | Prove, without `sorry`, `Achievable core 56` (the record door) |

---

## 1. The soundness contract (the foundation of the design)

For every level `l` of the subset:

> **(S)** `Level.step l = some l'` ⇒ in vanilla Java 26.3, one game tick from the world
> that `l` stands for yields exactly the world that `l'` stands for (compared on the part the
> palette can observe: block states, the block entities of moving pistons, comparators and
> droppers,
> scheduled ticks, block events). The same holds for `Level.input`.

(S) is not a Lean theorem (the game is not in Lean). It is the central trust assumption, written
in [TRUST.md](TRUST.md) together with the others, and supported by the minimal conformance suite
of §7. Every Lean theorem is about `core`; "it also holds in the real game" is a consequence
under (S).

### 1.1 Which statements transfer from `core` to the game

| Shape in the specification | Holds in `core` ⇒ holds in the game? |
|---|---|
| `∃ door / box / construction` (`Achievable`, `Attains`, the two open problems) | yes |
| `∀ l, ready s l → …` (`ready` chosen by the prover) | yes |
| `∀ cs : List Choice` | yes, given the argument of §5.3 |
| Lower bounds: the `∀ u, …` of `ExactMinimum`, `ExactFastest` | no: they are extrema within the subset only |

Both open problems are existence statements ("a door beats the record"), so they go in the right
direction. The specification states that lower bounds are meaningful within the subset only.

### 1.2 When the model answers `none` (the out-of-subset list)

Whatever the game does that the model does not reproduce exactly answers `none`, never an
approximation:

1. reading or writing a block state outside the palette;
2. any path that creates an entity while drops are forbidden: a block broken with drops, a
   piston pushing a block whose push reaction is `destroy`, and so on;
3. writing outside the region of the level (§3.3), or outside the build height y ∈ [-64, 319];
4. resource bounds: nesting depth 512, 1,000,000 chained neighbour updates, 65,536 scheduled
   ticks per game tick, 1,000,000 block events per game tick;
5. redstone torch burnout: a torch toggled too often within 60 game ticks answers `none`; burnout
   itself is not modelled;
6. asking for the support shape of a `moving_piston` (a lever, torch or dust on a moving block
   checking `canSurvive`). It could later be refined by progress ∈ {0, ½, 1};
7. a moved block meeting an entity: there are no entities in the subset, so this does not arise.

The role of `none`: the states of `core` are `Option Level`, and `none` makes `Fits`
and `Appears` false. A design that leaves the subset is therefore **rejected automatically**,
never simulated wrongly.

---

## 2. The palette

`Redstone.BlockId` lists the 26 blocks; `Redstone.Block` is a state of one of them.

| Kind | Blocks | Reason |
|---|---|---|
| Background | `air`, `stone`, `quartz_block` | Door panels and walls must be quartz; stone fills the exterior (`Exterior`) |
| Structure | `glass`, `obsidian`, `stone_slab` (top, bottom, double), `white_glazed_terracotta` | Transparent non-conductor, immovable, a slab that dust can sit on, a pushable block that does not stick |
| Wiring | `redstone_wire`, `redstone_block`, `target` | `target` forces wire to connect |
| Components | `redstone_torch`, `redstone_wall_torch`, `repeater`, `comparator`, `observer` | All the logic of door circuits; comparators only read other components (no containers) |
| Pistons | `piston`, `sticky_piston`, `piston_head`, `moving_piston`, `slime_block`, `honey_block` | Including B36, sticking, slime and honey not sticking to each other |
| Inputs | `lever`, `stone_button`, `oak_button` | The input devices; without entities an oak button is a 30-tick button |
| Probe | `redstone_lamp` | Used as an output probe by many scenarios; no random ticks, light affects nothing in the subset |
| Container | `dropper`, empty only | The 56-block record door (§8, P4) uses one: an observer watches its `triggered` state, and it is immovable and a conductor. Its inventory is not modelled; a trace with items in it, and a comparator that reads it, are outside the subset |

**Excluded** (and why):

- pressure plates, tripwire, detector rails, sculk sensors: they react to entities and would break
  the argument of §5.3;
- containers, hoppers, dispensers, and droppers that hold items: items and block entities;
- fluids, fire, gravity blocks;
- blocks that pistons destroy.

**Kept, and exact** (door records depend on these quirks):

- quasi-connectivity and BUDs;
- the order of neighbour updates, shape updates;
- the order of block events, 0-tick pulses, sticky pistons spitting blocks on short pulses;
- the priority of scheduled ticks;
- the 2-tick delay of observers and observer chains;
- repeater locking.

Deciding which quirks are "strange but unneeded" and which are "strange and needed" is part of
every extension of the palette.

The facts about the palette that the engine relies on are stated in `RedstoneCore.Block.Attrs`,
whose table was read off the generated tables of the full model for every one of the 1563 states
of the palette: no state ticks randomly, none has an analog output, and the push reaction,
conductivity and sturdy faces of each.

---

## 3. State and world

### 3.1 Blocks

`Redstone.BlockId` is an inductive type of the 25 blocks; `Redstone.Block` (in
`RedstoneCore.Block.State`) is a block state: an inductive type whose constructors carry the
properties of each block (`RedstoneCore.Block.Props`), keeping the names of the full model this one
replaced. A state the palette does not contain (a waterlogged slab, say) cannot be written.
Attributes (conductor, push reaction, sturdy faces) are functions on `Block`
(`RedstoneCore.Block.Attrs`), defined by `match` so that the kernel evaluates them cheaply.

### 3.2 `Level` (time-invariant)

`Redstone.Level` (`RedstoneCore.World.Level`) holds the blocks inside the region, the background, the
block entities (moving pistons and comparators), the scheduled ticks with their remaining delay,
the block events, the recent torch toggles with their age, the drop mode, and the working state
of the neighbour updater and of the game tick (empty between ticks), plus the observations the
specification needs: `observed` (the blocks after every block event) and `pistonLoads` (the moving
blocks registered this game tick).

- **No** game time, random number generator, entities, light, weather, daylight or fluid ticks.
- Pistons draw from the random number generator for the pitch of their sound; nothing in the
  subset reads it, so it is left out ([TRUST.md](TRUST.md), (R)).
- The ordering counter of scheduled ticks (`subTickCount`) is renumbered at the end of every game
  tick. So **a level at rest is literally a fixed point**: `Level.step l = some l`. This is what
  makes D10 provable by evaluation.
- The progress of a moving block is counted in halves (0, ½, 1), not as a float.

### 3.3 World and region

- `world : World` is a finite map of the blocks inside the region; `region : Pos → Bool` is a
  decidable predicate (by default `inBuildRegion`); `background : Pos → Block` gives the blocks
  outside it, which no reaction changes.
- Reading outside the region reads `background`; writing there answers `none`.
- Lemma (structurally obvious): `Level.step l = some l'` ⇒ the blocks outside the region do not
  change.
- With it, the contained mode of `Fits` (`∀ p, Exterior … p = some block → …`) splits in two: a
  finite check inside the region (by `decide`), and the lemma outside. For the filled-cavity
  experiment the cells of the filled exterior leave the region and become background, while the
  cavity and the input device stay in it; this is why the region is a predicate, not a box.

---

## 4. The engine

Pared down from the full model, keeping the game's class and method names so that it can be read
side by side with the Java sources.

| Module | Contents |
|---|---|
| `RedstoneCore.Mechanics.Behaviour` | the monad `M`, `Behaviour` (signal, direct signal, analog signal, `canSurvive`, `neighborChanged`, `onPlace`, `affectNeighborsAfterRemoval`, `updateShape`, `tick`, `triggerEvent`, `useWithoutItem`), `Rules` |
| `RedstoneCore.Mechanics.Update` | `setBlock` and its flags, the neighbour updater (stack and `multi`), shape updates, `updateNeighbourForOutputSignal`, scheduling ticks and block events, drops (`DropMode`) |
| `RedstoneCore.Mechanics.Power` | strong and weak power, conductors |
| `RedstoneCore.Mechanics.Tick` | the phases of a game tick: scheduled ticks, block events, block entities (moving pistons) |
| `RedstoneCore.Mechanics.PistonMotion` | `PistonStructureResolver` |
| `RedstoneCore.Mechanics.Dispatch` | the behaviour of every block state; `Level.step`, `Level.steps` |
| `RedstoneCore.Mechanics.Input` | the actions from outside (`use`, `set`, `destroy`); `Level.input`, `Level.runSchedule` |
| `RedstoneCore.Component.*` | `Dust`, `Torch`, `Simple` (block of redstone, target, lamp), `Diode`, `Repeater`, `Comparator`, `Observer`, `Lever`, `Button`, `Piston` |

---

## 5. The specification (`RedstoneCore.Game`, `RedstoneSpecs`, `RedstoneTheorems`)

Files (since 2026-12-10, all under `formal/`): `RedstoneCore/Game/Basic.lean` (`Game`, the input
device), `RedstoneCore/Game/Core.lean` (`core`), `RedstoneSpecs/PistonDoor/SemiSeamless3x3/` (the
door and its speed), `RedstoneTheorems/` (the two open problems, one module each); checks in
`RedstoneTest/`, run by `lake test`.

### 5.1 Generalisation

- `Java26_3` becomes `Game`, with the same fields, documented as "an interpretation".
- `Spec/Vanilla.lean` (`vanilla := sorry`) is deleted.
- `def core : Game := …` is a fully computable definition built from the model.
- The two open problems are about `core`:

  ```lean
  theorem smallest_noEntities : ∃ n < 56, Achievable core n := sorry
  ```

  The remaining missing proof is the open problem itself, not a missing definition. `#print
  axioms` of `core` and of everything it depends on shows no `sorryAx`.

### 5.2 The fields of `core`

| Field | Definition |
|---|---|
| `State` | `Option Redstone.Level` |
| `Choice` | `Unit` |
| `buildable` | any world written directly (§5.4) |
| `enclose s ext` | the cells of `ext` leave the region and become background; the region keeps the rest |
| `view` | the blocks from the world; as circuitry, every cell of the region that is not air |
| `attach i m s` | the input device `i` written directly, for player or repeater input (§5.5) |
| `tick i m act () s` | if `act`, first the input device is used (§5.5), then one `Level.step` |

### 5.3 Why `Choice := Unit` is acceptable

The original specification requires a door to work for every admissible choice of the
environment, including a player walking through the hallway or external activation. In the
subset:

1. no block of the palette is sensitive to entities, so the position of a player does not affect
   the evolution of any block;
2. in Java, a piston pushing a player does not change the outcome for blocks;
3. environmental events such as lightning starting a fire or a mob breaking a block must be
   excluded by the original specification too, or no door would qualify (a fire in the hallway
   breaks `Clear`).

So `Unit` is not an extra weakening: it writes down what the original specification left
implicit. See [TRUST.md](TRUST.md), (C).

### 5.4 Construction

A build is any world written directly, as `/setblock` writes it (`Core.build`): the blocks of a
`World` in the build space, air around them, nothing pending. How a player could have placed it
is not asked, and nothing about players is modelled. The rules of the community forbid a build
that needs cheats (§3.5); this specification deliberately does not follow them there, in
exchange for a model and a specification without players. A door of `core` is a door of the
real game in the sense of (S): built with commands, it then works by itself.

While a door works, drops run with `DropMode.forbid`: an item in the hallway would be an entity
the model does not have.

### 5.5 Input

Whatever the community rules allow as a valid input (§3): a door has one input device,
`Layout.input` (`InputDevice`): a lever, a stone button or a wooden button, attached to any face
of an input block that lies in the box (`Admissible`), which supports it. The rules also ask that
the door function with direct input and with repeater input (MC-172213: the two arrive at
different points of a game tick), so `Built` asks both (`InputMode`):

* *player input*: the device, used between two game ticks (`Input.use`), as the game handles a
  click;
* *repeater input*: the input block powered from the face the device is attached to. A device on
  a side of the input block is replaced by a repeater (one redstone tick) pointing into it, fed
  by the same device one cell further out on a block of stone; a device on top by redstone dust,
  fed by the same device beside it (`InputDevice.feed`, the builder's choice). A device under the
  input block has no repeater input (nothing that is not inverted or a pulse powers a block from
  below), so it leaves the subset.

The cells that the experiment uses with the input mode at hand (the device's with player
input, those of the repeater input with repeater input: `InputDevice.UsedCell`) are not
circuitry (`Fits`), and the filled exterior leaves them open. The delay of the repeater input is
not counted in the times (`InputDevice.lag`). Speed is measured with repeater
input, as the rules say (§4.3). Until 2026-12-10 the input was a block of redstone appearing in
an input cell; it gives no strong power, and could not operate the record door (§9).

---

## 6. Conformance: the minimal suite

### 6.1 Principles

1. **The subset first, then the checks.** What is checked is the contract (S) of §1, not "as much
   of the game as possible".
2. **One mechanism per scenario**, as small as possible. Complex contraptions (whole doors,
   computing circuits) are not in CI: when a door disagrees, nothing tells which mechanism is
   wrong, and each of its mechanisms already has its own scenarios.
3. **Compare only where the model answers.** A scenario on which the model answers `none` is
   counted as out of the subset, separately. It is not a failure in itself, but dedicated
   scenarios (`"expect": "outOfSubset"`) check that the model does leave the subset where it
   should.
4. **Scenarios come from the list of mechanisms, not from history.** Every mechanism is a row of
   the list below, naming the scenarios that cover it; the list documents what the subset covers.

### 6.2 Mechanisms

| # | Mechanism | Typical scenario |
|---|---|---|
| M1 | Dust: signal decay, connection shape, up and down steps, cut by blocks | dust × conductor / glass / slab |
| M2 | Strong and weak power, conductors | lever → block → dust / lamp |
| M3 | Torches: 2-tick delay, update order | torch + block + dust |
| M4 | Repeaters: delays 1–4, locking, pulse extension | |
| M5 | Comparators: compare and subtract, side inputs, 1-tick delay | |
| M6 | Observers: shape and state changes, 2-tick pulse, chains | |
| M7 | Pistons: extending, retracting, QC, BUDs | |
| M8 | Sticky pistons: 0-tick pulses, spitting blocks, short pulses | |
| M9 | Push structure: 12-block limit, slime and honey, obsidian, glazed terracotta | |
| M10 | B36: when moving blocks land, `finalTick` | |
| M11 | Scheduled tick priority and order, block event order | |
| M12 | Buttons (stone 20 ticks, oak 30 ticks), levers | |
| M14 | Out of the subset: drops, torch burnout, writes outside the region | `"expect": "outOfSubset"` |

### 6.3 Source

The initial suite was selected in wave 0 from the 13933 recorded scenarios of the full model:
palette-only, no entities, default settings, actions `use` / `set` / `destroy` without drops, at
most 40 blocks, at most 100 game ticks, in the single-mechanism units `dust`, `torch`, `repeater`,
`comparator`, `observer`, `lever`, `button` and `piston`. That left 1782 scenarios with their
traces, in `conformance/data/scenarios` and `conformance/data/traces`. After the components were
modelled, 70 comparator scenarios whose initial frame holds a comparator output outside 0..15
(written by hand; the game cannot produce one) were dropped, and the 99 piston scenarios on
which the model refuses to answer were marked `"expect": "outOfSubset"`. `destroy` there is a
harness action without drops. M14 comes with the scenarios of `oob/`. Wave 1 also recorded
survival placing and breaking scenarios (unit 7); they were removed with the players
(2026-12-10).

---

## 7. Units of wave 1

The components are completed in parallel; until a component is done, its blocks answer `none`
(`Behaviour.unmodelled`), and the signatures other modules use are fixed.

| Unit | Scope |
|---|---|
| 1 | Dust (`RedstoneCore.Component.Dust`) |
| 2 | Torches (`RedstoneCore.Component.Torch`) |
| 3 | Diodes: repeaters and comparators (`Diode`, `Repeater`, `Comparator`) |
| 4 | Observers (`RedstoneCore.Component.Observer`) |
| 5 | Pistons (`RedstoneCore.Component.Piston`, `RedstoneCore.Mechanics.PistonMotion`) |
| 6 | Survival placing and breaking (removed with the players, 2026-12-10) |
| 7 | Recorder actions `place` and `break` (removed with the players), the `oob/` scenarios |
| 8 | `core : Game` (now in `RedstoneCore.Game.Core`), replacing `vanilla` |
| 9 | Documentation and CI |

---

## 8. Milestones

| Stage | Output | Acceptance |
|---|---|---|
| P0 | Skeleton: blocks, `Level`, world, `M`, update, power, tick, levers, buttons, block of redstone, target, lamp (wave 0, done) | `lake build` passes; lever and button scenarios agree |
| P1 | Components M1–M12 | the scenarios of §6.3 agree or leave the subset only where they should |
| P2 | M14, the refusals of the model | the `oob/` scenarios agree |
| P3 | The specification: `Game`, `core`, `vanilla` deleted, the open problems about `core` | `#print axioms` of `core` shows no `sorryAx` |
| P4 | **D10**: encode the 56-block record door and prove `Achievable core 56` | no `sorry`; the proof is mostly `decide` / `rfl` |

P4 tests the specification itself: if the record door cannot be shown to qualify in `core`, the
specification (or the out-of-subset list) is too strict and must be fixed first.

---

## 9. Open questions

- Whether the support shape of a moving block should be refined by progress (§1.2, item 6), if
  a door needs a component attached to a moving block.
- Which further quirks a record door needs that the palette does not yet cover (§2): each answer
  extends the palette with a reason.
  The record door needed one: an empty `dropper` (2026-12-10, §2).
- **The input of the record door (P4, 2026-12-10).** The record door, as built (a slice of
  7×8×1; the schematic of the Minecraft Wiki, "Tutorial:Piston door", corrected below), runs in
  the model with the empty dropper and agrees with the server on every tick of several opening
  and closing cycles. Its input is a lever *on top of* an ordinary block in the top row of the
  slice, outside the box: the lever strongly powers that block, which powers its neighbours. The
  wiki's schematic puts the lever in that cell instead; built that way the door closes once and
  then fails to open, in the model and on the server alike. The input of the specification
  (then a block of redstone appearing in an input cell) could not operate the corrected door: a
  block of redstone gives no strong power. Decided the same day: the input is whatever the
  community rules allow (§5.5). With it the door works in `core` with player and with repeater
  input, as built and enclosed (`formal/RedstoneTest/Door56.lean`, by evaluation); what remains
  of P4 is the proof of `Admissible core` for it (an invariant `ready` and `bound`).
