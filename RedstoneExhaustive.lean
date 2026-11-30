import RedstoneExhaustive.FourBitAdder.Flips

/-!
# Exhaustive theorems

Theorems about the circuits of `Redstone/Theorems` that are proved by evaluating every case,
and that take hours of kernel time. They are a library of their own, which `lake build` and CI
do not build:

    lake build RedstoneExhaustive

`Redstone/Proof/README.md` ("Exhaustive theorems") says what it costs and how to run it. The
method is that of `Redstone/Theorems`: every run is followed game tick by game tick with
`checkpoints`, and nothing is trusted but the kernel.

* `RedstoneExhaustive/FourBitAdder`: the 4-bit ripple-carry adder for all 512 inputs
  (`Table.lean`), the level it comes to rest in written down from the input (`Settled.lean`),
  and every single lever used on every such level (`Flips.lean`).
-/
