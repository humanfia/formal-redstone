import Redstone.Defs.Axioms
import Redstone.Props.Proof.Build
import Redstone.Props.Proof.Checkpoint
import Redstone.Props.Proof.Quiescent
import Redstone.Props.Proof.Tactic
import Redstone.Props.Proof.Translate

/-!
# Everything a theorem about a circuit needs

A file that proves a circuit starts with

```lean
import Redstone.Props.Proof.Circuit

set_option Elab.async false
```

and has the builder (`Level.ofCells`, `blk%`), the observations, the checkpoint command
(`checkpoints`), the tactic (`circuit_decide`), the theorems about levels at rest and about
cycles, the translation of a level, and the axioms guard (`assert_standard_axioms`). The how-to
is `Redstone/Props/Proof/README.md`.

A circuit with hoppers that come to rest also imports `Redstone.Proof.QuiescentBE`. It is not
part of this file because it rests on the lemmas about the hopper
(`Redstone/Props/Lemmas/Hopper.lean`), which the other circuits do not need.
-/
