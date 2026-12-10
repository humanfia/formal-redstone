# The propositions

This Lake project states propositions about Minecraft redstone. It requires the model
(`formal/Redstone`) and [Mathlib](https://github.com/leanprover-community/mathlib4). Today it
holds two open problems, both about the **regular semi-seamless 3×3 piston door without
entities** of the community rules for piston doors (§§2.1, 3, 4.2 and 4.3), and both stated
with their proofs missing:

| Module | Statement |
|---|---|
| `RedstoneProps.SmallestSemiSeamless3x3Door` | `smallest_noEntities`: in `core` such a door fits in a box of fewer than 56 blocks, the record (§4.2, "SMALLEST") |
| `RedstoneProps.FastestSemiSeamless3x3Door` | `fastest_noEntities`: in `core` such a door opens in fewer than 9 game ticks, so it beats the record (9 game ticks opening, 2 closing) on rank 1 (§4.3, "FASTEST") |

Each says that a door beats the known record. `core` is the sound but incomplete subset of Java
Edition 26.3 that the model covers. Under the trust assumption of the subset
(`formal/Redstone/TRUST.md`) a door of `core` is a door of the real game, so a proof of either
statement shows a door of the real game that beats the record. Lower bounds proved in `core`
(`ExactMinimum`, `ExactFastest`) are about the subset only.

The definitions they are written in are in `RedstoneProps/Spec/`:

| File | Contents |
|---|---|
| `Spec/SemiSeamless3x3.lean` | the hallway, the box and its volume, the input device and the two input modes, what an interpretation of the game is (`Game`), what a working door is (`Works`, `Built`, `Admissible`) and the volume record (`ExactMinimum`) |
| `Spec/SemiSeamless3x3Speed.lean` | the six ranks of the speed rule (`Times`, `Timed`) and the speed record (`ExactFastest`) |
| `Spec/Core.lean` | `core : Game`, the interpretation built from the model: computable, without `sorry` |
| `Spec/Mathlib.lean` | Mathlib for the specifications |

The definitions say what they leave out of the rules in their docstrings.

Two more modules check the definitions:

| Module | Check |
|---|---|
| `RedstoneProps.AxiomCheck` | no declaration but the two open problems depends on `sorryAx` (`#check_sorry_free`); the build fails otherwise |
| `RedstoneProps.Test.Core` | small facts about `core`, by evaluation: the view outside the subset, a build written directly, the enclosure, the activation of the input |
| `RedstoneProps.Test.Door56` | the 56-block record door in `core`, by evaluation: with its lever on top of a block it works with player and repeater input, as built and enclosed; as the wiki draws it, it fails |

## Building

There is no default target, so a bare `lake build` builds nothing: name what to build.

```sh
cd formal/RedstoneProps
lake exe cache get                               # a prebuilt Mathlib, instead of compiling it
lake build RedstoneProps                         # every module, with the axiom check
```

Lean reports the two missing proofs as warnings (`declaration uses 'sorry'`).
