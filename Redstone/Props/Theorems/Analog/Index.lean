import Redstone.Props.Lemmas.AnalogSource
import Redstone.Props.Lemmas.Comparator
import Redstone.Props.Theorems.Analog.Cake
import Redstone.Props.Theorems.Analog.CompareSubtract
import Redstone.Props.Theorems.Analog.Composter
import Redstone.Props.Theorems.Analog.CopperBulb
import Redstone.Props.Theorems.Analog.Delay
import Redstone.Props.Theorems.Analog.Encoder
import Redstone.Props.Theorems.Analog.FadingLoop
import Redstone.Props.Theorems.Analog.Inverter
import Redstone.Props.Theorems.Analog.Ladder
import Redstone.Props.Theorems.Analog.Max
import Redstone.Props.Theorems.Analog.MaxLines
import Redstone.Props.Theorems.Analog.MemoryCell
import Redstone.Props.Theorems.Analog.SideInput
import Redstone.Props.Theorems.Analog.Sources
import Redstone.Props.Theorems.Analog.Stored
import Redstone.Props.Theorems.Analog.SubtractionChain
import Redstone.Props.Theorems.Analog.Thermometer
import Redstone.Props.Theorems.Analog.ThroughBlock

/-!
# Analog redstone: the comparator and the blocks it measures

The theorems of this directory are about signal *strength*: what a comparator emits, and what
it reads from the blocks that are not containers. This file only gathers them; it states
nothing itself.

## For every strength: the lemmas

* `Redstone/Props/Lemmas/Comparator.lean`: on any level, a comparator computes
  `Comparator.output mode input side` (`calculateOutputSignal_eq`), which is the input if the
  side is not stronger and nothing otherwise in compare mode, and `input - side` cut off at
  zero in subtract mode: for all natural numbers, so for all 16 × 16 × 2 cases. It is on
  exactly when that is positive (`shouldTurnOn_eq`), it schedules its tick two game ticks
  ahead (`checkTickOnNeighbor_schedules`), and the side input and the rear input are what the
  game's rules say (`controlInput_*`, `input_*`).
* `Redstone/Props/Lemmas/AnalogSource.lean`: the signal of a cake, a composter, a cauldron, an end
  portal frame, a respawn anchor, a beehive, a copper golem statue, a chiseled bookshelf, a
  jukebox and a lectern, as a formula; for the lectern, that the single precision arithmetic
  of the game gives `14 * page / (pages - 1) + 1` exactly.

## On concrete levels: the circuits

Each file is one circuit with its layout in the module docstring (`Sources.lean` and
`Stored.lean` each hold four small levels of one layout: a source, a comparator and a piece
of dust), proved for the real rules game tick by game tick, with `overflow = false`, and "for
ever" where the level comes to rest.

* `CompareSubtract.lean`: a comparator with a rear and a side line of dust. The truth tables
  of both modes for rear 14 and side 13; a stronger side; equal inputs; the delay of two game
  ticks.
* `Delay.lean`: lever, two comparators, lamp. Two game ticks per comparator, on and off, and
  the scheduled ticks.
* `Cake.lean`: 14, 12, ..., 2, 0 over seven bites.
* `Composter.lean`: levels 1 to 7 by composting, and ripening to 8 after twenty game ticks.
* `Sources.lean`: cauldron, end portal frame, respawn anchor, copper golem statue.
* `Stored.lean`: chiseled bookshelf (slot used last), jukebox (number of the record), lectern
  (a book without pages; page 7 of 15).
* `CopperBulb.lean`: 15 while the bulb is lit, over four changes of a lever.
* `ThroughBlock.lean`: a composter read through a stone block, unless the stone gives 15.
* `SideInput.lean`: a powered block and a torch are no side inputs; a block of redstone and a
  repeater are.
* `MemoryCell.lean`: a ring of four comparators: write, hold for ever, only a stronger signal
  overwrites, reset; for 3, 14 and 15.
* `FadingLoop.lean`: two comparators joined by two pieces of dust each way lose one per
  comparator, and are dark thirty game ticks after the input has gone.
* `Inverter.lean`: a subtract comparator behind a block of redstone gives `15 - s`, for eight
  values of `s`.
* `SubtractionChain.lean`: two subtract comparators in a row give `(14 - a) - b`, cut off at
  zero; the delays add up.

* `Thermometer.lean`: four comparators read one cake, three of them with the constants 3, 7
  and 11 at the side (respawn anchors): each is on exactly when the strength is at least its
  constant, for the strengths 14, 12, ..., 0.
* `Max.lean`: two comparators point at one piece of dust from opposite sides; its power is the
  maximum of the two strengths, for fifteen pairs.
* `MaxLines.lean`: two *lines* of dust of different length that meet, and a third that leads
  away: where they meet the power is `max (a - 2) (b - 1)`, for nine pairs of strengths, with
  now the one and now the other line the stronger.
* `Encoder.lean`: a strength as four binary bits. A dropper read by a comparator gives `s`;
  three stages of subtracting comparators take off 8, 4 and 2 where they fit, each with a
  composter as its constant, and what is left is the last bit. For all sixteen strengths
  (sixteen levels, one dropper filling each), the bits after the gate opens, for ever.
* `Ladder.lean`: the signal-strength ladder. A comparator, fifteen pieces of dust and fifteen
  lamps under them: for every strength `s` from 0 to 15 exactly the first `s` lamps are lit,
  for ever. The strength is set by one of fifteen levers along an input line.

## What is not yet proved

* **Containers** (fullness of chests, hoppers, droppers, furnaces; item-count thresholds):
  they belong to the hopper and container theorems, with
  `Redstone/Props/Lemmas/ContainerSignal.lean`.
* **The signal-strength ladder made of comparators, and the conversion of a strength to four
  binary bits.** `Ladder.lean` is the ladder made of a line of dust over lamps, for all sixteen
  strengths. The ladder of fifteen comparators, each with a constant at its side, the `k`-th
  on exactly when the input is at least `k`, is not written: `Thermometer.lean` has four such
  detectors, for the thresholds 1, 3, 7 and 11 and the even strengths; each stage is an
  instance of `Comparator.output_compare`, and the constants there are respawn anchors, which
  give 3, 7, 11 and 15 only. The encoder that turns the thermometer code into four bits
  (each bit an OR of differences of neighbouring stages) is not built; it would be about
  thirty torches behind the ladder. `Encoder.lean` converts a strength to four bits by
  subtraction instead, without the ladder.
* **The analog maximum of two dust lines for other lengths and strengths**: `MaxLines.lean` has
  lines of two pieces and of one piece and nine pairs of even strengths. The statement for
  every length is a statement about dust (`Redstone/Props/Lemmas/Dust.lean`,
  `Redstone/Props/Theorems/Basics/DustDecay.lean`), not about these levels.
* **Compare and subtract for all 256 pairs of inputs on a level**: the formula is proved for
  all inputs as a lemma; on levels it is checked for the pairs in `CompareSubtract.lean`,
  `Inverter.lean` and `SubtractionChain.lean`. A dust line that brings a low strength is long,
  and switching a long line off is the expensive tick of the kernel
  (`Redstone/Props/Proof/README.md`).
* **The scheduled tick of the comparator over an arbitrary level**
  (`Comparator.refreshOutputState`): it ends in neighbour updates over the whole level; see
  `Redstone/Props/Lemmas/Comparator.lean`.
* **Sources whose reaction makes an entity or leaves the model**: taking bone meal out of a
  composter (an item drops), a record thrown out of a jukebox, a beehive with bees, a decorated
  pot hit by a projectile. A level with an entity has no checkpoint.
* **Turning the page of a lectern**: done through its menu, which no input of the model
  reaches; `Stored.lean` starts from a book that is already open.
* **Item frames** behind a comparator: the model does not keep the content of an item frame
  (`Redstone/Defs/Component/Comparator.lean`, "What is left out").
* **Daylight detector and sculk sensor**: their signal depends on `Float` arithmetic of the
  light and vibration code, which the kernel cannot evaluate.
-/
