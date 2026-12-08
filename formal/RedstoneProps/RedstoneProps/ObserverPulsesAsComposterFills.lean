import RedstoneProps.ButtonGivesFixedLengthPulse.TraceTicks

/-!
# An observer that watches a composter fill

```
y = 1:   K  <O  M      K composter, O observer with its face towards the composter,
x =      0   1  2      M redstone lamp
```

A composter has nine levels, 0 to 8, in its block state. Every item that composts raises the
level by one up to 7; 20 game ticks after it reaches 7 the composter ripens to level 8 by a
scheduled tick, and only then can the bone meal be taken (`ComposterBlock.addItem`,
`ComposterBlock.tick`). An observer in front of it sees every change of the level.

A player puts in seven pumpkin pies, 8 game ticks apart. A pumpkin pie composts with chance
1, so no pie is refused and the run does not depend on what the level's random number
generator gives (it is still advanced: the game draws a number for each item above level 0).

What is proved, for a run of 80 game ticks:

* `eight_pulses`: the level of the composter, whether the observer is on, and whether the lamp
  is lit, after each game tick. The level goes up by one in the game tick of each pie, and
  the observer answers each with one pulse (on in the second and third game tick after the
  pie; the lamp lit from the second to the seventh). **The eighth pulse comes without a
  pie**: the composter reaches level 8 in game tick 68, the tick it scheduled when the
  seventh pie arrived before game tick 49 (20 game ticks, counted from the end of game tick
  48), and the observer is on after the game ticks 70 and 71. So seven items give eight
  pulses, and the last one says "ready".
* `full_for_ever`: after game tick 80 the level is at rest with the composter at level 8, the
  observer off and the lamp dark, for ever (until the bone meal is taken).

Not here: taking the bone meal. The composter then drops an item entity, and a level with an
entity has no checkpoint (`formal/RedstoneProps/README.md`); the model does it (the observer sees
the level go back to 0 and fires a ninth time), and no theorem states it. Items that compost
with a chance below 1 depend on the random number generator and are not stated either. The
composter filled by a hopper is in
`formal/RedstoneProps/RedstoneProps/HoppersFillAndEmptyComposter.lean`.

The level is loaded raw with the composter empty and is at rest (`circuit_quiescent`). The
layout is the usual one for a composter that reports its progress.

Checked against the server: the level is also a recorded scenario,
`conformance/data/scenarios/observer/watches-composter.json`, with the inputs of this file (some of
them repeated), so the conformance driver compares the model with the real server on it, game tick
by game tick. That tests the model; it is not part of the proof.
-/

set_option Elab.async false

namespace Redstone.Theorems.Observer.WatchesComposter

open Redstone.Theorems.Pulse

/-- The composter. -/
def composter : Pos := ⟨0, 1, 0⟩

/-- The observer, with its face towards the composter. -/
def observer : Pos := ⟨1, 1, 0⟩

/-- The lamp behind the observer. -/
def lamp : Pos := ⟨2, 1, 0⟩

/-- An empty composter, the observer in front of it, the lamp behind the observer. -/
def circuit : Level :=
  .ofCells [(composter, .composter ⟨0⟩), (observer, .observer ⟨.west, false⟩),
    (lamp, .redstoneLamp ⟨false⟩)]

/-- A player uses a pumpkin pie on the composter. -/
def pie : Input := .useItem composter .up "minecraft:pumpkin_pie"

/-- A pie before each of the game ticks 1, 9, ..., 49; then 24 game ticks more; 80 game
ticks. -/
def schedule : Schedule :=
  .first [pie] 8 ++ .first [pie] 8 ++ .first [pie] 8 ++ .first [pie] 8 ++ .first [pie] 8 ++
    .first [pie] 8 ++ .first [pie] 8 ++ Schedule.idle 24

checkpoints state := schedule from circuit

/-- The level of the composter at `composter`; 99 if there is none. -/
def level (l : Level) : ℕ :=
  match l.blockAt composter with
  | .composter s => s.level.val
  | _ => 99

/-- The level of the composter, whether the observer is on, and whether the lamp is lit;
`none` unless the observer and the lamp are in their places. -/
def observe (l : Level) : Option (ℕ × Bool × Bool) :=
  match l.blockAt observer, l.blockAt lamp with
  | .observer s, .redstoneLamp t => some (level l, s.powered, t.lit)
  | _, _ => none

/-- The eight game ticks after the composter has come to level `k`: the observer is on in the
second and the third, the lamp is lit from the second to the seventh. -/
def step (k : ℕ) : List (ℕ × Bool × Bool) :=
  [(k, false, false), (k, true, true), (k, true, true), (k, false, true), (k, false, true),
    (k, false, true), (k, false, true), (k, false, false)]

/-- The level as loaded is at rest. -/
theorem circuit_quiescent : circuit.Quiescent ∧ observe circuit = some (0, false, false) := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **Seven pies, eight pulses.** (level, observer on, lamp lit) after each of the game ticks 1
to 80, with the observer and the lamp in their places. Each pie raises the level in its game tick and is answered by one pulse; the composter
stays at 7 until game tick 67, is at 8 from game tick 68, and the observer answers that too. -/
theorem eight_pulses :
    after observe schedule circuit (List.range' 1 80) =
        (step 1 ++ step 2 ++ step 3 ++ step 4 ++ step 5 ++ step 6 ++ step 7 ++
          List.replicate 11 (7, false, false) ++ List.replicate 2 (8, false, false) ++
          List.replicate 2 (8, true, true) ++ List.replicate 4 (8, false, true) ++
          List.replicate 5 (8, false, false)).map some ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  unfold_ticks 1 80
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 80
  rw [state_run]
  circuit_decide

assert_standard_axioms eight_pulses

/-- **Full, for ever.** After game tick 80 the level is at rest: the composter stays at level
8, the observer off and the lamp dark, for any number of further game ticks. -/
theorem full_for_ever (n : ℕ) :
    observe (rules.steps n (rules.runSchedule schedule circuit)) = some (8, false, false) ∧
      (rules.steps n (rules.runSchedule schedule circuit)).overflow = false := by
  rw [state_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [observe, level, Level.blockAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms full_for_ever

end Redstone.Theorems.Observer.WatchesComposter
