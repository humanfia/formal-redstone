import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# The fade-out pulse extender with longer loops

`formal/RedstoneProps/RedstoneProps/FadeOutExtenderStretchesPulse.lean` has the loop of two
comparators joined at each end by two pieces of redstone dust: a signal loses two with every lap,
and the output outlasts the input by 30 game ticks. Here the two comparators stand further apart, so
that each end of the loop has three pieces of dust, or four:

```
y = 1, seen from above, x to the right, on stone

      three pieces at each end        four pieces at each end
z = 0:   L  a  >  b                      L  a  >  b
z = 1:      w  .  e                      w  .  e
z = 2:      w  <  e                      w  .  e
z = 3:                                   w  <  e
    x = -2 -1  0  1                  x = -1  0  1    (the lever L at x = -2)

L: the lever (the input)    >: the comparator that reads `a` and emits into `b`
<: the comparator that reads the last `e` and emits into the last `w`
a, w: the dust of the west end    b, e: the dust of the east end; `b` is the output
```

Every piece of dust after the first of an end has one less than the piece before it, and a
comparator passes on what it reads, so a signal loses `2 (n - 1)` with every lap when each end
has `n` pieces: 2 in `FadeOutExtender.lean`, 4 and 6 here. A lap is four game ticks, two for
each comparator.

| pieces at each end | loss per lap | the output after the input has gone | outlasts the input by |
|---|---|---|---|
| 2 (`FadeOutExtender.lean`) | 2 | 13, 11, 9, 7, 5, 3, 1 | 30 game ticks |
| 3 (`three`) | 4 | 11, 7, 3 | 14 game ticks |
| 4 (`four`) | 6 | 9, 3 | 10 game ticks |

So a longer loop makes a *shorter* extension: the delay is in the comparators, and the dust only
takes strength away.

What is proved, about the real rules of the model, for each of the two loops:

* `circuit_quiescent`: the level as built, with everything off, is at rest.
* `charged_for_ever`: the lever is switched on before game tick 1; after game tick 6 the level
  is at rest with the output at 15, for ever while the lever is on.
* `fade_out`: the lever is switched off before game tick 7. The power of the output after
  every game tick from 7 on: 15 in game tick 7 (the first comparator has not followed yet),
  then each strength of the table for four game ticks, then 0.
* `dark`: at the end of the run the blocks are those the circuit was built with and the level
  is at rest.

Not proved: a theorem about the decay as a function of the loop. The three loops are three
evaluations; the rule "`2 (n - 1)` per lap" is read off them, not proved for every `n`. Loops
with a different number of pieces at the two ends were not built: with the two comparators
side by side the ends have the same length.
-/

set_option Elab.async false

namespace Redstone.Theorems.Pulse.FadeOutLonger

/-- The lever: the input. -/
def lever : Pos := ⟨-2, 1, 0⟩

/-- The dust at the output of the first comparator: the output of the circuit. -/
def out : Pos := ⟨1, 1, 0⟩

/-- The power of the output. -/
def power (l : Level) : Option ℕ := l.dustPower out

theorem power_advance (l : Level) (n : ℕ) : power (l.advance n) = power l := rfl

assert_standard_axioms power_advance

/-- Stone under the lever and under the two columns of dust, for the rows `0` to `rows - 1`,
and under the two comparators. -/
def floor (rows : ℕ) : List (Pos × Block) :=
  ((List.range rows).flatMap fun z =>
    [(⟨-2, 0, z⟩, Block.plain .stone), (⟨-1, 0, z⟩, Block.plain .stone),
      (⟨1, 0, z⟩, Block.plain .stone)]) ++
    [(⟨0, 0, 0⟩, Block.plain .stone), (⟨0, 0, (rows : ℤ) - 1⟩, Block.plain .stone)]

/-- A piece of dust that runs north and south, without power. -/
def dustNS : Block :=
  blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=side,west=none]"

namespace Three

/-- The loop with three pieces of dust at each end, everything off. -/
def circuit : Level :=
  .ofCells (floor 3 ++ [
    (lever, .lever ⟨.floor, .north, false⟩),
    (⟨-1, 1, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=side,west=side]"),
    (⟨0, 1, 0⟩, .comparator ⟨.west, .compare, false⟩),
    (out, blk% "minecraft:redstone_wire[east=none,north=none,power=0,south=side,west=side]"),
    (⟨-1, 1, 1⟩, dustNS),
    (⟨1, 1, 1⟩, dustNS),
    (⟨-1, 1, 2⟩, blk% "minecraft:redstone_wire[east=side,north=side,power=0,south=none,west=none]"),
    (⟨0, 1, 2⟩, .comparator ⟨.east, .compare, false⟩),
    (⟨1, 1, 2⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=none,west=side]")])

/-- The lever is switched on before game tick 1 and off before game tick 7; 24 game ticks. -/
def schedule : Schedule := .first [.use lever .up] 6 ++ Schedule.first [.use lever .up] 18

checkpoints state := schedule from circuit

/-- The circuit as built is at rest, with the output off. -/
theorem circuit_quiescent : circuit.Quiescent ∧ power circuit = some 0 := by circuit_decide

assert_standard_axioms circuit_quiescent

/-- **While the input is on the output is at 15**, for ever: the level is at rest after game
tick 6. -/
theorem charged_for_ever (n : ℕ) :
    power (rules.steps n (rules.runSchedule (schedule.take 6) circuit)) = some 15 ∧
      (rules.steps n (rules.runSchedule (schedule.take 6) circuit)).overflow = false := by
  rw [state_run_6, rules.steps_of_quiescent (by circuit_decide), power_advance,
    Level.overflow_advance]
  circuit_decide

assert_standard_axioms charged_for_ever

/-- **The fade-out.** The lever is switched off before game tick 7. The output has 15 after
game tick 7, then 11, 7 and 3 for four game ticks each, and nothing from game tick 20 on: it
outlasts the input by 14 game ticks. -/
theorem fade_out :
    after power schedule circuit (List.range' 7 18) =
        [some 15] ++ List.replicate 4 (some 11) ++ List.replicate 4 (some 7) ++
          List.replicate 4 (some 3) ++ List.replicate 5 (some 0) ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [show List.range' 7 18 = [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
    24] from by decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 7 24
  rw [state_run]
  circuit_decide

assert_standard_axioms fade_out

/-- **Dark again.** After game tick 24 the blocks are those the circuit was built with and the
level is at rest. -/
theorem dark :
    (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).Quiescent := by
  rw [state_run]
  circuit_decide

assert_standard_axioms dark

end Three

namespace Four

/-- The loop with four pieces of dust at each end, everything off. -/
def circuit : Level :=
  .ofCells (floor 4 ++ [
    (lever, .lever ⟨.floor, .north, false⟩),
    (⟨-1, 1, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=side,west=side]"),
    (⟨0, 1, 0⟩, .comparator ⟨.west, .compare, false⟩),
    (out, blk% "minecraft:redstone_wire[east=none,north=none,power=0,south=side,west=side]"),
    (⟨-1, 1, 1⟩, dustNS),
    (⟨1, 1, 1⟩, dustNS),
    (⟨-1, 1, 2⟩, dustNS),
    (⟨1, 1, 2⟩, dustNS),
    (⟨-1, 1, 3⟩, blk% "minecraft:redstone_wire[east=side,north=side,power=0,south=none,west=none]"),
    (⟨0, 1, 3⟩, .comparator ⟨.east, .compare, false⟩),
    (⟨1, 1, 3⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=none,west=side]")])

/-- The lever is switched on before game tick 1 and off before game tick 7; 20 game ticks. -/
def schedule : Schedule := .first [.use lever .up] 6 ++ Schedule.first [.use lever .up] 14

checkpoints state := schedule from circuit

/-- The circuit as built is at rest, with the output off. -/
theorem circuit_quiescent : circuit.Quiescent ∧ power circuit = some 0 := by circuit_decide

assert_standard_axioms circuit_quiescent

/-- **While the input is on the output is at 15**, for ever: the level is at rest after game
tick 6. -/
theorem charged_for_ever (n : ℕ) :
    power (rules.steps n (rules.runSchedule (schedule.take 6) circuit)) = some 15 ∧
      (rules.steps n (rules.runSchedule (schedule.take 6) circuit)).overflow = false := by
  rw [state_run_6, rules.steps_of_quiescent (by circuit_decide), power_advance,
    Level.overflow_advance]
  circuit_decide

assert_standard_axioms charged_for_ever

/-- **The fade-out.** The lever is switched off before game tick 7. The output has 15 after
game tick 7, then 9 and 3 for four game ticks each, and nothing from game tick 16 on: it
outlasts the input by 10 game ticks. -/
theorem fade_out :
    after power schedule circuit (List.range' 7 14) =
        [some 15] ++ List.replicate 4 (some 9) ++ List.replicate 4 (some 3) ++
          List.replicate 5 (some 0) ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [show List.range' 7 14 = [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] from by
    decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 7 20
  rw [state_run]
  circuit_decide

assert_standard_axioms fade_out

/-- **Dark again.** After game tick 20 the blocks are those the circuit was built with and the
level is at rest. -/
theorem dark :
    (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).Quiescent := by
  rw [state_run]
  circuit_decide

assert_standard_axioms dark

end Four

end Redstone.Theorems.Pulse.FadeOutLonger
