# The propositions

This Lake project states propositions about Minecraft redstone. It requires the model
(`formal/Redstone`) and [Mathlib](https://github.com/leanprover-community/mathlib4). Today it
holds two open problems, both about the **regular semi-seamless 3×3 piston door without
entities** of the community rules for piston doors (§§2.1, 3, 4.2 and 4.3), and both stated
with their proofs missing:

| Module | Statement |
|---|---|
| `RedstoneProps.SmallestSemiSeamless3x3Door` | `smallest_noEntities`: in the real game such a door fits in a box of fewer than 56 blocks, the record (§4.2, "SMALLEST") |
| `RedstoneProps.FastestSemiSeamless3x3Door` | `fastest_noEntities`: in the real game such a door opens in fewer than 6 game ticks, so it beats the record (0 ticks closing, 3 redstone ticks opening) on rank 1 (§4.3, "FASTEST") |

Each says that a door beats the known record.

The definitions they are written in are in `RedstoneProps/Spec/`:

| File | Contents |
|---|---|
| `Spec/SemiSeamless3x3.lean` | the hallway, the box and its volume, the interpretation of the game (`Java26_3`), what a working door is (`Works`, `Built`, `Admissible`) and the volume record (`ExactMinimum`) |
| `Spec/SemiSeamless3x3Speed.lean` | the six ranks of the speed rule (`Times`, `Timed`) and the speed record (`ExactFastest`) |
| `Spec/Vanilla.lean` | `vanilla`, the interpretation of unmodified Java Edition 26.3 that the records are about. It is not constructed: it stands on `sorryAx` |
| `Spec/Mathlib.lean` | Mathlib for the specifications |

The definitions say what they leave out of the rules in their docstrings.

## Building

There is no default target, so a bare `lake build` builds nothing: name what to build.

```sh
cd formal/RedstoneProps
lake exe cache get                               # a prebuilt Mathlib, instead of compiling it
lake build RedstoneProps                         # every module
```

Lean reports the missing proofs as warnings (`declaration uses 'sorry'`).
