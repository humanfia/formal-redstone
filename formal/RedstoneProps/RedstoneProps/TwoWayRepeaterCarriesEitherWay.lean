import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# The two-way repeater: a signal in either direction, without feedback

A two-way repeater has two ends, each an input and an output: a signal that comes in at one
end is repeated to the other, in either direction. What makes it a circuit and not two
repeaters back to back is that the repeated signal must not come back to the end it came
from, which would latch the line on for ever.

This is the **"Comparison Two-Way Repeater"** of the Minecraft Wiki
(`Redstone circuits/Transmission`, schematic gallery "Two-Way Repeater"), 2×7 on a stone floor,
with a lever at each end standing for the two lines it joins:

```
y = 1, seen from above (x to the east, z to the south), on a stone floor at y = 0:

          x = -1  0    1    2    3    4    5    6    7
z = 0:        L   d    d    C>   R>   d    d                  L, M levers (the two ends)
z = 1:                 d    d    <R   <C   d    d    M        d dust   R> repeater east
                                                              <R repeater west (delay 1)
                                                              C> comparator east, <C west
```

A signal from the west goes through the comparator `C>` and the repeater `R>` to the dust on
the east side, which also runs into the **side** of the other comparator `<C`: its rear input
(the same dust, one block further) is weaker than its side, so `<C` stays off and the signal
does not come back. The same holds the other way round.

What is proved (`both_ways`), with the west lever on before game tick 1, off before game tick
13, the east lever on before game tick 25 and off before game tick 37:

* west to east: the east end (the dust next to `M`) has power 12 after game tick 4, through
  `C>` (on after game tick 2) and `R>` (on after game tick 4); `<C` and `<R` stay off;
* when the west lever goes off, the east end loses its power after game tick 16, and the
  whole line is dark: no latch;
* east to west: the same, mirrored, with the west end at power 12 after game tick 28 and dark
  after game tick 40; `C>` and `R>` stay off;
* at the end the level has its initial blocks and is at rest.

The level is loaded raw and is at rest. **Not proved:** what the wiki calls the two-way reset
time (both ends driven at once, then one released); the circuit is only claimed for one input
at a time.
-/

set_option Elab.async false

namespace Redstone.Theorems.Wire.TwoWayRepeater

open Redstone.Theorems.Pulse

/-- The lever at the west end. -/
def west : Pos := ⟨-1, 1, 0⟩

/-- The lever at the east end. -/
def east : Pos := ⟨7, 1, 1⟩

/-- The dust at the west end. -/
def westEnd : Pos := ⟨0, 1, 0⟩

/-- The dust at the east end. -/
def eastEnd : Pos := ⟨6, 1, 1⟩

/-- The comparator that passes signals going east. -/
def cmpEast : Pos := ⟨2, 1, 0⟩

/-- The repeater that passes signals going east. -/
def repEast : Pos := ⟨3, 1, 0⟩

/-- The repeater that passes signals going west. -/
def repWest : Pos := ⟨3, 1, 1⟩

/-- The comparator that passes signals going west. -/
def cmpWest : Pos := ⟨4, 1, 1⟩

/-- The stone floor. -/
def floor : List (Pos × Block) :=
  [-1, 0, 1, 2, 3, 4, 5, 6, 7].flatMap fun x =>
    [0, 1].map fun z => ((⟨x, 0, z⟩ : Pos), Block.plain .stone)

/-- A repeater with delay 1 whose input is on the side `facing`. -/
def rep (facing : HorizontalDirection) : Block :=
  .repeater { delay := ⟨1, by decide, by decide⟩, facing, locked := false, powered := false }

/-- The circuit, everything off. -/
def circuit : Level :=
  .ofCells (floor ++ [
    (west, .lever ⟨.floor, .north, false⟩), (east, .lever ⟨.floor, .north, false⟩),
    (westEnd, .redstoneWire ⟨.side, .none, 0, .none, .side⟩),
    (⟨1, 1, 0⟩, .redstoneWire ⟨.side, .none, 0, .side, .side⟩),
    (cmpEast, .comparator ⟨.west, .compare, false⟩),
    (repEast, rep .west),
    (⟨4, 1, 0⟩, .redstoneWire ⟨.side, .none, 0, .side, .side⟩),
    (⟨5, 1, 0⟩, .redstoneWire ⟨.none, .none, 0, .side, .side⟩),
    (⟨1, 1, 1⟩, .redstoneWire ⟨.side, .side, 0, .none, .none⟩),
    (⟨2, 1, 1⟩, .redstoneWire ⟨.side, .side, 0, .none, .side⟩),
    (repWest, rep .east),
    (cmpWest, .comparator ⟨.east, .compare, false⟩),
    (⟨5, 1, 1⟩, .redstoneWire ⟨.side, .side, 0, .none, .side⟩),
    (eastEnd, .redstoneWire ⟨.side, .none, 0, .none, .side⟩)])

/-- The west lever on before game tick 1 and off before game tick 13, the east lever on before
game tick 25 and off before game tick 37; 48 game ticks. -/
def schedule : Schedule :=
  .first [.use west .up] 12 ++ Schedule.first [.use west .up] 12 ++
    Schedule.first [.use east .up] 12 ++ Schedule.first [.use east .up] 12

/-- What is observed: the power of the dust at the west and at the east end, and whether the
comparator and the repeater of each direction are on (east-going first); `none` unless the two
end dusts, the two comparators and the two repeaters are in their places, so that an end with
power 0 or a comparator or repeater that is off is the block itself, not a missing one. -/
def observe (l : Level) : Option (ℕ × ℕ × Bool × Bool × Bool × Bool) :=
  match l.blockAt westEnd, l.blockAt eastEnd, l.blockAt cmpEast, l.blockAt repEast,
      l.blockAt cmpWest, l.blockAt repWest with
  | .redstoneWire w, .redstoneWire e, .comparator ce, .repeater re, .comparator cw,
      .repeater rw =>
    some (w.power.val, e.power.val, ce.powered, re.powered, cw.powered, rw.powered)
  | _, _, _, _, _, _ => none

/-- Everything is off. -/
abbrev off : ℕ × ℕ × Bool × Bool × Bool × Bool := (0, 0, false, false, false, false)

checkpoints state := schedule from circuit

/-- The circuit as built is at rest, with everything off. -/
theorem circuit_quiescent : circuit.Quiescent ∧ observe circuit = some off := by
  circuit_decide

assert_standard_axioms circuit_quiescent

set_option synthInstance.maxSize 4096 in
/-- **West to east, and back, without feedback.** The state after each of the 48 game ticks.
West lever on (game ticks 1 to 12): the east end has power 12 from game tick 4 on, and the
west-going comparator and repeater stay off. West lever off: everything is dark after game
tick 16. East lever on (game ticks 25 to 36): the west end has power 12 from game tick 28 on,
and the east-going comparator and repeater stay off. East lever off: everything is dark after
game tick 40, and the level has its initial blocks and is at rest. -/
theorem both_ways :
    after observe schedule circuit (List.range' 1 48) = List.map some (
        [(15, 0, false, false, false, false)] ++
        List.replicate 2 (15, 0, true, false, false, false) ++
        List.replicate 9 (15, 12, true, true, false, false) ++
        [(0, 12, true, true, false, false)] ++
        List.replicate 2 (0, 12, false, true, false, false) ++
        List.replicate 9 off ++
        [(0, 15, false, false, false, false)] ++
        List.replicate 2 (0, 15, false, false, true, false) ++
        List.replicate 9 (12, 15, false, false, true, true) ++
        [(12, 0, false, false, true, true)] ++
        List.replicate 2 (12, 0, false, false, false, true) ++
        List.replicate 9 off) ∧
      (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [show List.range' 1 48 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
    42, 43, 44, 45, 46, 47, 48] from by decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 48
  rw [state_run]
  circuit_decide

assert_standard_axioms both_ways

end Redstone.Theorems.Wire.TwoWayRepeater
