# The Lean package `formal`

One Lake package (`redstone`) with three libraries, whose imports go one way only,
`RedstoneTheorems → RedstoneSpecs → RedstoneCore`, and a fourth one of checks:

| Library | Contents | Depends on |
|---|---|---|
| `RedstoneCore` | the minimal complete definition of the redstone system: the model of the game (`Basic`, `Block`, `World`, `Mechanics`, `Component`) and `core`, the interpretation of the game built from it (`Game`) | Lean alone |
| `RedstoneSpecs` | designs built on the redstone system, stated for any interpretation of the game: today the regular semi-seamless 3×3 piston door and its volume and speed records | `RedstoneCore`, Mathlib |
| `RedstoneTheorems` | the propositions: one module each, with the modules that only it needs in the directory of the same name | `RedstoneSpecs` |
| `RedstoneTest` | the checks, run by `lake test`; not part of the three above | all three |

Each library has a root module (`RedstoneCore.lean`, ...) that imports every one of its modules.

## The propositions

Two open problems, both about the **regular semi-seamless 3×3 piston door without entities** of
the community rules for piston doors (§§2.1, 3, 4.2 and 4.3), both stated with their proofs
missing:

| Module | Statement |
|---|---|
| `RedstoneTheorems.SemiSeamlessPistonDoor3x3InLessThan56BlocksExists` | `smallest_noEntities`: in `core` such a door fits in a box of fewer than 56 blocks, the record (§4.2, "SMALLEST") |
| `RedstoneTheorems.SemiSeamlessPistonDoor3x3FasterThanRecordExists` | `fastest_noEntities`: in `core` such a door is lexicographically faster than the record on ranks 1 to 4 (opening 3, seamless 9, closing 0, seamless 2 game ticks: "3gt + 6gt" and "0gt + 2gt"), so it beats it (§4.3, "FASTEST") |

Each says that a door beats the known record (the record itself is in `<Name>/Record.lean`).
`core` is the sound but incomplete subset of Java Edition 26.3 that the model covers. Under the
trust assumption of the subset ([TRUST.md](TRUST.md)) a door of `core` is a door of the real
game, so a proof of either statement shows a door of the real game that beats the record. Lower
bounds proved in `core` (`ExactMinimum`, `ExactFastest`) are about the subset only.

A new proposition is a new module `RedstoneTheorems/<Name>.lean`, named after what it states, with
its own lemmas under `RedstoneTheorems/<Name>/`, as Mathlib does. What it is about (a new kind of
build, a new record) goes in `RedstoneSpecs`.

## Layout

| File | Contents |
|---|---|
| `RedstoneCore/Basic`, `Block`, `World`, `Mechanics`, `Component` | the model (the root [README](../README.md) lists the modules) |
| `RedstoneCore/Game/Basic.lean` | what an interpretation of the game is (`Game`): the input devices the community rules allow (`InputDevice`) and the two input modes, views, ticks, runs (`operate`) |
| `RedstoneCore/Game/Core.lean` | `core : Game`, the interpretation built from the model: computable, without `sorry` |
| `RedstoneSpecs/Mathlib.lean` | Mathlib for the specifications and the propositions |
| `RedstoneSpecs/PistonDoor/SemiSeamless3x3/Basic.lean` | the hallway, the box and its volume, what a working door is (`Works`, `Built`, `Admissible`) and the volume record (`ExactMinimum`) |
| `RedstoneSpecs/PistonDoor/SemiSeamless3x3/Speed.lean` | the six ranks of the speed rule (`Times`, `Timed`) and the speed record (`ExactFastest`) |
| `RedstoneTheorems/<Name>.lean`, `RedstoneTheorems/<Name>/Record.lean` | the two open problems, and the records they beat |
| [DESIGN.md](DESIGN.md), [TRUST.md](TRUST.md) | the design of the model and what it is trusted for |

The definitions say what they leave out of the rules in their docstrings. Namespaces do not
follow the directories: a declaration of the model is in `Redstone`, a definition of a
specification in `Redstone.Spec.…`, an open problem in `Redstone.Problems.…`.

## Checks

The library `RedstoneTest` is not part of the three above; `lake test` builds it, and a failed
check fails it.

| Module | Check |
|---|---|
| `RedstoneTest.Axioms` | every file of the three libraries is imported by its root module; the imports go one way (`RedstoneCore` imports Lean alone, `RedstoneSpecs` no module of `RedstoneTheorems`, none of them `RedstoneTest`); every declaration uses only `propext`, `Classical.choice` and `Quot.sound`, except the two open problems, which also use `sorryAx`. Lean only warns about a `sorry` written in a declaration itself, and Lake has neither an axiom policy nor a rule on imports between libraries, so this is checked here |
| `RedstoneTest.Core` | small facts about `core`, by evaluation: the view outside the subset, a build written directly, the enclosure, the input device with player and repeater input |
| `RedstoneTest.Door56` | the 56-block record door in `core`, by evaluation: with its lever on top of a block it works with player and repeater input, as built and enclosed; as the wiki draws it, it fails |

## Building

```sh
cd formal
lake build RedstoneCore                          # the model alone: Lean only, Mathlib is not built
lake exe cache get                               # a prebuilt Mathlib, instead of compiling it
lake build                                       # RedstoneTheorems, and everything it imports
lake test                                        # the checks
```

Lake resolves Mathlib on every build of the package (it clones it on first use), but
`lake build RedstoneCore` builds none of it. Lean reports the two missing proofs as warnings
(`declaration uses 'sorry'`).
