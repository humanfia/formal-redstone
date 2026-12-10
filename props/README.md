# The propositions

This Lake project states propositions about Minecraft redstone. It requires the model
(`model/`) and [Mathlib](https://github.com/leanprover-community/mathlib4). Today it holds two
open problems, both about the **regular semi-seamless 3×3 piston door without entities** of the
community rules for piston doors (§§2.1, 3, 4.2 and 4.3), and both stated with their proofs
missing:

| Module | Statement |
|---|---|
| `RedstoneProps.PistonDoor.SemiSeamless3x3.Smallest` | `smallest_noEntities`: in `core` such a door fits in a box of fewer than 56 blocks, the record (§4.2, "SMALLEST") |
| `RedstoneProps.PistonDoor.SemiSeamless3x3.Fastest` | `fastest_noEntities`: in `core` such a door opens in fewer than 9 game ticks, so it beats the record (9 game ticks opening, 2 closing) on rank 1 (§4.3, "FASTEST") |

Each says that a door beats the known record. `core` is the sound but incomplete subset of Java
Edition 26.3 that the model covers. Under the trust assumption of the subset
(`model/TRUST.md`) a door of `core` is a door of the real game, so a proof of either
statement shows a door of the real game that beats the record. Lower bounds proved in `core`
(`ExactMinimum`, `ExactFastest`) are about the subset only.

## Layout

Modules are grouped by subject: the definitions of a kind of circuit and the statements and
proofs about it live together, in its own directory. `RedstoneProps.lean` imports every module.

| File | Contents |
|---|---|
| `RedstoneProps/Game.lean` | what an interpretation of the game is (`Game`): the input devices the community rules allow (`InputDevice`) and the two input modes, views, ticks, runs (`operate`) |
| `RedstoneProps/Core.lean` | `core : Game`, the interpretation built from the model: computable, without `sorry` |
| `RedstoneProps/Mathlib.lean` | Mathlib for the propositions |
| `RedstoneProps/PistonDoor/SemiSeamless3x3/Basic.lean` | the hallway, the box and its volume, what a working door is (`Works`, `Built`, `Admissible`) and the volume record (`ExactMinimum`) |
| `RedstoneProps/PistonDoor/SemiSeamless3x3/Speed.lean` | the six ranks of the speed rule (`Times`, `Timed`) and the speed record (`ExactFastest`) |
| `RedstoneProps/PistonDoor/SemiSeamless3x3/Smallest.lean`, `Fastest.lean` | the two open problems |

The definitions say what they leave out of the rules in their docstrings.

## Checks

The library `Checks` (`Checks/`) is not part of the propositions; `lake test` builds it, and a
failed check fails it.

| Module | Check |
|---|---|
| `Checks.Axioms` | every file of `RedstoneProps/` is imported by `RedstoneProps.lean`, and every declaration uses only `propext`, `Classical.choice` and `Quot.sound`, except the two open problems, which also use `sorryAx`. Lean only warns about a `sorry` written in a declaration itself, and Lake has no axiom policy, so this is checked here |
| `Checks.Core` | small facts about `core`, by evaluation: the view outside the subset, a build written directly, the enclosure, the input device with player and repeater input |
| `Checks.Door56` | the 56-block record door in `core`, by evaluation: with its lever on top of a block it works with player and repeater input, as built and enclosed; as the wiki draws it, it fails |

## Building

There is no default target, so a bare `lake build` builds nothing: name what to build.

```sh
cd props
lake exe cache get                               # a prebuilt Mathlib, instead of compiling it
lake build RedstoneProps                         # every module
lake test                                        # the checks
```

Lean reports the two missing proofs as warnings (`declaration uses 'sorry'`).
