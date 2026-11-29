/-!
# Clocks

The circuits of `Redstone/Theorems/Clock`: redstone clocks, each in its own file, with the
level written out, the state after every game tick of a bounded run, and a cycle certificate
(`Rules.Cycle`): one period takes the level to itself, moved on in time. One redstone tick is
two game ticks.

* `RepeaterRing`: four repeaters and four stone blocks in a ring, without dust, for the
  delays 1-1-1-1, 1-2-3-4 and 4-4-4-4. The period is the sum of the delays: 8, 20 and 32 game
  ticks. **Proved to run for ever.**
* `TorchRepeater`: a torch and five repeaters that lead its signal back into its block,
  without dust. The period is twice the delay round the loop: 24 game ticks. **Proved to run
  for ever**, so the torch never burns out.
* `RepeaterLoop`: two repeaters side by side with two pieces of dust at each end, for the
  delays 1-1 and 4-4. The period is 4 and 16 game ticks. Cycle certificate; **proved to run
  for ever** in `ForeverRepeaterLoop`.
* `TorchRing5`: five torch inverters joined by dust. The period is 20 game ticks. Cycle
  certificate; **proved to run for ever** in `ForeverTorchRing5`.
* `TorchRing3`: three torch inverters joined by dust. The period is 12 game ticks. Cycle
  certificate; **proved to run for ever** in `ForeverTorchRing3`.
* `ComparatorSubtraction`: a comparator in subtraction mode, fed back into its side by three
  pieces of dust. The output alternates between 15 and 2 with a period of 4 game ticks.
  Cycle certificate; **proved to run for ever** in `ForeverComparatorSubtraction`.
* `ForeverRepeaterClock`: the four-repeater clock of `Redstone/Theorems/Basics`, whose file has
  the certificate, **proved to run for ever**.
* `RapidClock`: one torch that powers its own block through one piece of dust. It flashes
  eight times with a period of 4 game ticks and burns out. Proved: it then stays out for
  ever; a neighbour update 60 game ticks after the first switch-off leaves it out; one a
  game tick later starts eight more flashes.

* `TorchBurnout`: a torch whose signal comes back to its block through one repeater and two
  pieces of dust. It flashes eight times with a period of 8 game ticks, burns out, restarts 160
  game ticks later when its restart tick fires, and begins again: the whole burn-out cycle,
  with a period of 220 game ticks. Cycle certificate; **proved to run for ever** in
  `ForeverTorchBurnout`.

* `ComparatorFader`: the comparator fader clock. A loop of two comparators and five pieces of
  dust in which a signal fades by two with every lap, and a torch behind a repeater that
  charges the loop again when the signal has faded out. The output shows 14, 12, 10, 8, 6, 4,
  2 and nothing; the period is 36 game ticks. Cycle certificate; **proved to run for ever** in
  `ForeverComparatorFader`.

"Proved to run for ever" is a theorem for every number of game ticks: the observed blocks `n`
game ticks after the start of the certificate are those of game tick `n` modulo the period of
the run, and the model reaches no bound. It follows from the certificate, which says that the
level repeats once, and from `Redstone/Lemmas/ShiftInvariant.lean`: a game tick commutes with
the time shift on the levels of these clocks (stone, blocks of redstone, repeaters, torches,
redstone dust, the comparator with its block entity).

The generic lemmas about the burn-out of a torch are in `Redstone/Lemmas/TorchBurnout.lean`.

## What is not yet proved

* **The two-repeater loop started by a pulse of one game tick.** The kernel needs more than
  64 GB for the game tick in which the block of redstone is taken away while the first
  repeater is still off: two pieces of dust go down in thirteen steps next to a repeater that
  asks for its tick at every step. The likely reason is that `Level.scheduleTick` uses the
  level twice. See `RepeaterLoop`, where the block stays until the repeater is on. The same
  cost limits every circuit in which a line of several pieces of dust loses its source next
  to a component that keeps asking for a tick.
* **The comparator fader clock without its repeater, and with other loops.**
  `ComparatorFader` has a repeater between the loop and the block of the torch. With the torch
  on the block under the dust of the loop, the torch is lit for two game ticks only, the first
  comparator finds its input gone when its tick comes, and the torch flickers and burns out;
  that was seen with compiled code and is not a theorem. Loops that lose more or less than two
  per lap were not built as clocks (`Redstone/Theorems/Pulse/FadeOutLonger.lean` has them as
  pulse extenders). The file takes 3.8 GB, just under what makes a file heavy.
* The observer clock, the piston clock and the hopper clock belong to the directories of the
  observer, the piston and the hopper. Despawn, minecart and daylight clocks need entity
  motion or the daylight curve, which are floating-point numbers the kernel does not
  evaluate.
-/
