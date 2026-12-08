import RedstoneProps.ButtonGivesFixedLengthPulse.TraceTicks

/-!
# An observer that watches a copper bulb

```
y = 1:   L  B  <O  M      L lever (on stone), B waxed copper bulb,
x =      0  1   2  3      O observer with its face towards the bulb, M redstone lamp
```

A copper bulb toggles its light on every rising edge of its input and keeps in `powered`
whether it has a signal (`CopperBulbBlock.checkAndFlip`; `RailMisc/LampAndBulb.lean`). An
observer in front of it sees every change of the bulb's block state, and both properties are
part of the block state.

The lever is used four times, 8 game ticks apart. What is proved:

* `one_pulse_per_edge`: for each of the 32 game ticks, the bulb, whether the observer is on,
  and whether the lamp is lit. **The observer fires on every edge of the lever, rising and
  falling**, although the light of the bulb changes only on the rising ones: on a falling edge
  the bulb changes `powered` and nothing else, and that is a change of block state like any
  other. Each pulse is the observer's usual one: on in the game ticks 2 and 3 after the lever,
  and the lamp is lit from game tick 2 to game tick 7.

  | lever | bulb `lit` | bulb `powered` | observer |
  |---|---|---|---|
  | on | on | true | pulse |
  | off | on | false | pulse |
  | on | off | true | pulse |
  | off | off | false | pulse |

  So an observer on a copper bulb gives the *input* of the bulb as pulses (one per edge, a
  dual edge detector), not the T flip-flop's output. To see only the toggles of the light one
  reads the bulb with a comparator (`RailMisc/LampAndBulb.lean`).
* `back_to_rest`: after the fourth use and its pulse the level has the blocks it started with
  and is at rest, for ever.

The level is loaded raw with the bulb dark and is at rest (`circuit_quiescent`). The layout is
the usual one for reading a bulb; the bulb is waxed so that it does not oxidise (oxidation
changes the block and would be seen too; random ticks are not part of this run).

Checked against the server: the level is also a recorded scenario,
`conformance/data/scenarios/observer/watches-bulb.json`, with the inputs of this file (some of them
repeated), so the conformance driver compares the model with the real server on it, game tick by
game tick. That tests the model; it is not part of the proof.
-/

set_option Elab.async false

namespace Redstone.Theorems.Observer.WatchesBulb

open Redstone.Theorems.Pulse

/-- The position of the lever. -/
def lever : Pos := ⟨0, 1, 0⟩

/-- The copper bulb. -/
def bulb : Pos := ⟨1, 1, 0⟩

/-- The observer, with its face towards the bulb. -/
def observer : Pos := ⟨2, 1, 0⟩

/-- The lamp behind the observer. -/
def lamp : Pos := ⟨3, 1, 0⟩

/-- The bulb with its two properties. -/
def bulbState (lit powered : Bool) : Block := .copperBulb .waxed_copper_bulb ⟨lit, powered⟩

/-- The lever beside the bulb, the observer in front of the bulb, the lamp behind the
observer; everything off. -/
def circuit : Level :=
  .ofCells [(⟨0, 0, 0⟩, .plain .stone), (lever, .lever ⟨.floor, .north, false⟩),
    (bulb, bulbState false false), (observer, .observer ⟨.west, false⟩),
    (lamp, .redstoneLamp ⟨false⟩)]

/-- The lever is used before the game ticks 1, 9, 17 and 25; two more game ticks at the end;
34 game ticks. -/
def schedule : Schedule :=
  .first [.use lever .up] 8 ++ .first [.use lever .up] 8 ++ .first [.use lever .up] 8 ++
    .first [.use lever .up] 8 ++ Schedule.idle 2

checkpoints state := schedule from circuit

/-- The bulb, whether the observer is on, and the lamp. -/
def observe (l : Level) : Option (Block × Bool × Block) := do
  return (l.blockAt bulb, ← observerOn l observer, l.blockAt lamp)

/-- The eight game ticks after a use of the lever that leaves the bulb in the state `b`: the
observer is on in the second and the third, the lamp is lit from the second to the seventh. -/
def edge (b : Block) : List (Option (Block × Bool × Block)) :=
  [some (b, false, .redstoneLamp ⟨false⟩), some (b, true, .redstoneLamp ⟨true⟩),
    some (b, true, .redstoneLamp ⟨true⟩), some (b, false, .redstoneLamp ⟨true⟩),
    some (b, false, .redstoneLamp ⟨true⟩), some (b, false, .redstoneLamp ⟨true⟩),
    some (b, false, .redstoneLamp ⟨true⟩), some (b, false, .redstoneLamp ⟨false⟩)]

/-- The level as loaded is at rest. -/
theorem circuit_quiescent :
    circuit.Quiescent ∧
      observe circuit = some (bulbState false false, false, .redstoneLamp ⟨false⟩) := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **One pulse for every edge of the lever.** The bulb, the observer and the lamp after each
of the game ticks 1 to 32: four uses of the lever take the bulb through lit and powered, lit,
powered, and neither, and after each of them the observer gives one pulse. -/
theorem one_pulse_per_edge :
    after observe schedule circuit (List.range' 1 32) =
        edge (bulbState true true) ++ edge (bulbState true false) ++
          edge (bulbState false true) ++ edge (bulbState false false) ∧
      (rules.runSchedule (schedule.take 32) circuit).overflow = false := by
  unfold_ticks 1 32
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 32
  circuit_decide

assert_standard_axioms one_pulse_per_edge

/-- **Back to rest.** After the four uses the level has the blocks it started with, and stays
as it is for ever. -/
theorem back_to_rest (n : ℕ) :
    (rules.runSchedule schedule circuit).world = circuit.world ∧
      observe (rules.steps n (rules.runSchedule schedule circuit)) =
        some (bulbState false false, false, .redstoneLamp ⟨false⟩) ∧
      (rules.steps n (rules.runSchedule schedule circuit)).overflow = false := by
  rw [state_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [observe, observerOn, Level.blockAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms back_to_rest

end Redstone.Theorems.Observer.WatchesBulb
