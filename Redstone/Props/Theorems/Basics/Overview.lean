import Redstone.Props.Proof.Circuit

/-!
# The basic components, one at a time: overview

The theorems of this directory are the first examples of `Redstone/Props/Proof/README.md`: each file
is one small layout around one component, and states what the component does, game tick by
game tick. Every theorem is about the real `rules` and depends on the standard axioms only,
and every theorem about a run states `overflow = false` for it. One redstone tick is two game
ticks; all times below are game ticks.

* `LeverLamp`: lever, lamp. Proved: the lamp lights in the game tick of the lever and goes
  dark four game ticks after it is switched off; for ever in between.
* `TorchInverter`: lever on a block, torch on its side. Proved: the NOT gate, two game ticks on
  both edges.
* `RepeaterDelay`: lever, repeater, lamp, for the four delays. Proved: the repeater and the lamp
  switch on in game tick `2 * delay` and not before.
* `DustDecay`: lever, fifteen pieces of dust. Proved: powers 15 down to 1, on and off in the
  game tick of the lever (the line switched off is the most expensive game tick checked here).
* `StickyPiston`: sticky piston, block, lever. Proved: the block is one cell further after
  three game ticks, and back three game ticks after the lever is switched off; the moving
  blocks in between.
* `HopperPair`: two hoppers, two items. Proved: one item in game tick 1, the second in game
  tick 8, by the transfer cooldowns.
* `RSLatch`: two torches cross-coupled through dust, two levers. Proved: both states at rest for
  ever; set and reset pulses switch it in four game ticks, back to the very blocks of the
  start.
* `RepeaterClock`: four repeaters in a ring. Proved: the pulse goes round, a cycle certificate
  of 8 game ticks; that it runs for ever is
  `Redstone/Props/Theorems/Clock/ForeverRepeaterClock.lean`.

The other directories build on these: `Wire` (transmission), `Logic` (gates), `Clock`,
`Memory`, `Pulse`, `PistonBasic`, and the generic lemmas over an arbitrary level are in
`Redstone/Props/Lemmas`.

## Not yet proved

* **The components in every orientation and with every neighbour.** Each file is one layout;
  the generic lemmas of `Redstone/Props/Lemmas` (`Repeater`, `Torch`, `Dust`, `Lever`, `Lamp`,
  `Piston`, `Hopper`) say what one game tick does to a component on an arbitrary level, but
  the delays over a whole run (a repeater's `2 * delay`, a torch's two game ticks, a piston's
  three) are proved only for the layouts here, not as lemmas about every level (the lemmas
  name what they leave out).
* **A torch that burns out** is `Redstone/Props/Theorems/Clock/TorchBurnout.lean` and
  `Clock/RapidClock.lean`, not here.
* **A hopper pair for ever**: a level with a hopper is never at rest (its block entity records
  the game time), so `HopperPair` is a bounded run; the hopper circuits that are proved for
  ever are in `Redstone/Props/Theorems/Hopper` (`ForeverBounce`, `ForeverRing`).
* **The latch with the levers used at the same time, or a pulse shorter than four game
  ticks.** `RSLatch` proves pulses of four game ticks, one input at a time.
-/
