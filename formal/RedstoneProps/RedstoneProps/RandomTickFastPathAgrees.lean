import Redstone.Mechanics.RandomTick
import RedstoneProps.QuiescentLevelStaysForever.Axioms
import RedstoneProps.QuiescentLevelStaysForever.Base

/-!
# The fast path of the random ticks

`Redstone.RandomTick.iceAndSnow_eq_fast` is the `csimp` lemma through which compiled code (and
so the conformance driver) computes the draws of the precipitation on 64-bit words, while proofs see
them on natural numbers. The model file cannot use `assert_standard_axioms` (it is a module), so the
check that the equation rests on nothing but the standard axioms is made here: had it a gap,
the tested model and the proved model could differ.
-/

set_option Elab.async false

namespace Redstone.Lemmas.RandomTick

open Redstone.RandomTick

assert_standard_axioms nextInt48Seed_spec
assert_standard_axioms drawRef_eq
assert_standard_axioms iterate_stepWith_eq_start
assert_standard_axioms iceAndSnow_eq_fast

/-- The fast path and the definition on one state with a seed beyond 64 bits, evaluated by the
kernel: a check of the statement of `iceAndSnow_eq_fast`, not needed by its proof. -/
theorem iceAndSnowFast_sample :
    iceAndSnowFast 8 (⟨2 ^ 70 + 5⟩, 2 ^ 40) = iceAndSnowRef 8 (⟨2 ^ 70 + 5⟩, 2 ^ 40) := by
  decide +kernel

assert_standard_axioms iceAndSnowFast_sample

end Redstone.Lemmas.RandomTick
