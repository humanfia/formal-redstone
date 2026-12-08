import Redstone.Props.Exhaustive.FourBitAdder.Flips
import Redstone.Props.Exhaustive.ItemSorter.Sorts
import Redstone.Props.Exhaustive.DropperTFF.Toggles
import Redstone.Props.Exhaustive.HopperClock.Runs

/-!
# Exhaustive theorems

Theorems about the circuits of `Redstone/Props/Theorems` that are proved by evaluating every case,
and that take hours of kernel time. They are a library of their own, which `lake build` and CI
do not build:

    lake build RedstoneExhaustive

`Redstone/Props/Proof/README.md` ("Exhaustive theorems") says what it costs and how to run it. The
method is that of `Redstone/Props/Theorems`: every run is followed game tick by game tick with
`checkpoints`, and nothing is trusted but the kernel.

* `Redstone/Props/Exhaustive/FourBitAdder`: the 4-bit ripple-carry adder for all 512 inputs
  (`Table.lean`), the level it comes to rest in written down from the input (`Settled.lean`),
  and every single lever used on every such level (`Flips.lean`).
* `Redstone/Props/Exhaustive/ItemSorter`: the hopper item sorter of
  `Redstone/Props/Theorems/ContainerSignal/ItemSorter.lean`, fed one item per round, after each of
  the 1729 items until its chest is full (`Sorts.lean`).
* `Redstone/Props/Exhaustive/DropperTFF`: the dropper T flip-flop of
  `Redstone/Props/Theorems/ContainerSignal/DropperTFF.lean`, toggling on each of its first 2048
  pulses (`Toggles.lean`).
* `Redstone/Props/Exhaustive/HopperClock`: Etho's hopper clock of
  `Redstone/Props/Theorems/ContainerSignal/HopperClock.lean` with one, two and three items, keeping
  its period for some 10 000 game ticks each (`Runs.lean`).
-/
