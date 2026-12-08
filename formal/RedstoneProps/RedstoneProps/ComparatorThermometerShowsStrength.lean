import RedstoneProps.ComparatorDelayIsTwoTicks.Common
import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# Signal-strength detectors: a thermometer of comparators

Four comparators read the same source, and each has a constant at its side. A comparator in
compare mode passes its input on while the input is at least as strong as the side, so the
comparator with the constant `c` is on exactly when the strength is positive and at least `c`:
together they show the strength as a thermometer does.

The source is a cake, which a comparator reads as `14 - 2 * bites`; the constants are respawn
anchors with one, two and three charges, read by comparators as 3, 7 and 11
(`formal/RedstoneProps/RedstoneProps/ComparatorReadsBlockStateSources.lean`).

```
y = 1, seen from above, x to the right, on a stone floor
z = -2:  .   .   .   a2  .       K: the cake
z = -1:  a1  >   N   v   .       W, N, E, S: the four detectors, each reading the cake
z =  0:  .   W   K   E   .       a1, a2, a3: respawn anchors with 1, 2 and 3 charges
z =  1:  .   .   S   <   a3      >, v, <: the comparator that reads an anchor and points into
     x = -2 … 2                        the side of N, of E and of S
```

`W` has nothing at its side. The detectors are `W`: strength at least 1, `N`: at least 3,
`E`: at least 7, `S`: at least 11. A comparator that points past another one, as the one north
of `E` does, is no side input of it: only what points into the side counts.

The cake is eaten bite by bite (a player uses it; the player can always eat), which takes the
strength from 14 down to 0 in steps of 2. What is proved, about the real rules of the model:

* `circuit_quiescent`: the level as built is at rest; the three constants are 3, 7 and 11 and
  all four detectors emit 14.
* `table`: after each of the seven bites, four game ticks later, the four detectors emit
  `thermometer s` for `s = 12, 10, 8, 6, 4, 2, 0`: each emits `s` if `s` is at least its
  constant and nothing otherwise. So `S` goes off at 10, `E` at 6, `N` at 2 and `W` at 0. The
  level is at rest each time.
* `lights_trace`: which detectors are on after every game tick of the run. A detector goes off in
  the second game tick after the bite.

The whole table for a detector, all sixteen strengths against all sixteen constants, is the
lemma `Comparator.output_compare` in
`formal/RedstoneProps/RedstoneProps/ComparatorOutputIsClosedForm.lean`; here eight strengths are
checked against four constants on a level.

Not proved: the odd strengths and the strengths above 14 (the source is a cake), the full
ladder of fifteen detectors, and the conversion to binary.

The level is loaded raw, with the block entities of the comparators as the model leaves them
when the circuit is built block by block.
-/

set_option Elab.async false

namespace Redstone.Theorems.Analog.Thermometer

open Redstone.Theorems.Pulse

/-- The cake: the source. -/
def cake : Pos := ⟨0, 1, 0⟩

/-- The four detectors, in the order of their constants: none, 3, 7, 11. -/
def detectorPositions : List Pos := [⟨-1, 1, 0⟩, ⟨0, 1, -1⟩, ⟨1, 1, 0⟩, ⟨0, 1, 1⟩]

/-- The three comparators that read the respawn anchors: the constants 3, 7 and 11. -/
def constantPositions : List Pos := [⟨-1, 1, -1⟩, ⟨1, 1, -1⟩, ⟨1, 1, 1⟩]

/-- The thermometer with a whole cake. -/
def circuit : Level :=
  .ofCells [
    (⟨-1, 0, -1⟩, .plain .stone),
    (⟨0, 0, -1⟩, .plain .stone),
    (⟨1, 0, -1⟩, .plain .stone),
    (⟨-1, 0, 0⟩, .plain .stone),
    (⟨0, 0, 0⟩, .plain .stone),
    (⟨1, 0, 0⟩, .plain .stone),
    (⟨0, 0, 1⟩, .plain .stone),
    (⟨1, 0, 1⟩, .plain .stone),
    (⟨1, 1, -2⟩, blk% "minecraft:respawn_anchor[charges=2]"),
    (⟨-2, 1, -1⟩, blk% "minecraft:respawn_anchor[charges=1]"),
    (⟨-1, 1, -1⟩, blk% "minecraft:comparator[facing=west,mode=compare,powered=true]"),
    (⟨0, 1, -1⟩, blk% "minecraft:comparator[facing=south,mode=compare,powered=true]"),
    (⟨1, 1, -1⟩, blk% "minecraft:comparator[facing=north,mode=compare,powered=true]"),
    (⟨-1, 1, 0⟩, blk% "minecraft:comparator[facing=east,mode=compare,powered=true]"),
    (⟨0, 1, 0⟩, blk% "minecraft:cake[bites=0]"),
    (⟨1, 1, 0⟩, blk% "minecraft:comparator[facing=west,mode=compare,powered=true]"),
    (⟨0, 1, 1⟩, blk% "minecraft:comparator[facing=north,mode=compare,powered=true]"),
    (⟨1, 1, 1⟩, blk% "minecraft:comparator[facing=east,mode=compare,powered=true]"),
    (⟨2, 1, 1⟩, blk% "minecraft:respawn_anchor[charges=3]")]
  [
    (⟨1, 1, -1⟩, .comparator { output := 7 }),
    (⟨0, 1, -1⟩, .comparator { output := 14 }),
    (⟨-1, 1, 0⟩, .comparator { output := 14 }),
    (⟨0, 1, 1⟩, .comparator { output := 14 }),
    (⟨1, 1, 1⟩, .comparator { output := 11 }),
    (⟨-1, 1, -1⟩, .comparator { output := 3 }),
    (⟨1, 1, 0⟩, .comparator { output := 14 })]

/-- What the four detectors emit. -/
def detectors (l : Level) : Option (List ℕ) := detectorPositions.mapM (emitted l)

/-- Which of the four detectors are on. -/
def lights (l : Level) : Option (List Bool) := detectorPositions.mapM (comparatorOn l)

/-- What the three constant comparators emit. -/
def constants (l : Level) : Option (List ℕ) := constantPositions.mapM (emitted l)

/-- What the detectors emit for the strength `s`: each passes `s` on if `s` is at least its
constant. -/
def thermometer (s : ℕ) : List ℕ :=
  [s, if 3 ≤ s then s else 0, if 7 ≤ s then s else 0, if 11 ≤ s then s else 0]

/-- Is the level at rest? -/
def atRest (l : Level) : Bool := decide l.Quiescent

/-- One bite of the cake and four game ticks. -/
def bite : Schedule := .first [.use cake .up] 4

/-- Seven bites, four game ticks apart; 28 game ticks. -/
def schedule : Schedule := bite ++ bite ++ bite ++ bite ++ bite ++ bite ++ bite

checkpoints state := schedule from circuit

/-- The level as built is at rest, with the constants 3, 7 and 11 and all detectors at 14. -/
theorem circuit_quiescent :
    circuit.Quiescent ∧ constants circuit = some [3, 7, 11] ∧
      detectors circuit = some (thermometer 14) := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **The thermometer.** Four game ticks after the `b`-th bite the detectors emit
`thermometer (14 - 2 * b)`, for `b` from 1 to 7; the level is at rest each time, the constants
are unchanged, and after the seventh bite the cake is gone. -/
theorem table :
    after detectors schedule circuit [4, 8, 12, 16, 20, 24, 28] =
        [1, 2, 3, 4, 5, 6, 7].map (fun b => some (thermometer (14 - 2 * b))) ∧
      after atRest schedule circuit [4, 8, 12, 16, 20, 24, 28] = List.replicate 7 true ∧
      after constants schedule circuit [4, 8, 12, 16, 20, 24, 28] =
        List.replicate 7 (some [3, 7, 11]) ∧
      (rules.runSchedule schedule circuit).blockAt cake = .AIR ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw [state_run_4, state_run_8, state_run_12, state_run_16, state_run_20, state_run_24,
    state_run_28, state_run]
  circuit_decide

assert_standard_axioms table

/-- **Which detectors are on, game tick by game tick.** The bites are taken before the game
ticks 1, 5, 9, 13, 17, 21 and 25. -/
theorem lights_trace :
    after lights schedule circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
      19, 20, 21, 22, 23, 24, 25, 26, 27, 28] =
        List.replicate 5 (some [true, true, true, true]) ++
          List.replicate 8 (some [true, true, true, false]) ++
          List.replicate 8 (some [true, true, false, false]) ++
          List.replicate 4 (some [true, false, false, false]) ++
          List.replicate 3 (some [false, false, false, false]) := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 28
  circuit_decide

assert_standard_axioms lights_trace

end Redstone.Theorems.Analog.Thermometer
