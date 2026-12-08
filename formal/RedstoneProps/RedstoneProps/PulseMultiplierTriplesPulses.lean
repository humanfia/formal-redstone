import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# A pulse multiplier: three pulses out for every change of the input

A split-path pulse multiplier made of observers. The Minecraft Wiki (`Redstone circuits/Pulse`,
"Pulse multiplier") names the strategy: "split the input pulse into multiple paths that arrive
at the output at different times". The layout below is this file's own: a chain of observers
winds around one stone block and carries the change of the input along; three observers
branch off the chain at different distances from the input and point into that block (the
fan-in), so the block, and the note block beside it, see the same change three times.

```
y = 1, seen from above (x to the east, z to the south); the lever stands on a stone block at
y = 0, nothing else needs a floor:

x =     -2   -1    0    1    2
z = -2:                       L        L  lever (the input)
z = -1:            N          c1       N  note block (the output), harp
z =  0:  c10  T3   X    T1    c2       X  stone block: the fan-in
z =  1:  c9        T2         c3       c1 … c10 the chain, each observer watching the one
z =  2:  c8   c7   c6   c5    c4          before it (c1 watches the lever)
                                       T1, T2, T3 the branches: each watches a chain
                                          observer and points into X
```

Directions (the face of an observer looks at the block it watches; it powers the block behind
it): `c1`, `c2`, `c3`, `c4` face north, `c5` to `c8` face east, `c9` and `c10` face south; `T1`
faces east (watches `c2`), `T2` south (watches `c6`), `T3` west (watches `c10`).

A change of the lever reaches `ck` after `2 k` game ticks; a branch fires two game ticks after
the chain observer it watches, for two game ticks, and powers `X` strongly, which powers the
note block. The branches watch `c2`, `c6` and `c10`, so the pulses come eight game ticks apart.
No redstone dust is used: the fan-in is the block.

What is proved, the lever being switched on before game tick 1 and off before game tick 27:

* switching on (`three_pulses_on`): `T1` is on after game ticks 6 and 7, `T2` after 14 and 15,
  `T3` after 22 and 23, each at no other of the game ticks 1 to 26; the note block is powered
  after exactly those six game ticks, so it plays three times;
* switching off (`three_pulses_off`): the same three pulses again, 26 game ticks later; so a
  pulse of the lever (on, then off) gives six pulses;
* at the end the level has its initial blocks and is at rest.

The number of branches is three here; a longer chain with more branches gives more pulses,
which is not a variable of the theorem (no frame rule). The level is loaded raw and is at rest.
-/

set_option Elab.async false

namespace Redstone.Theorems.Observer.PulseMultiplier

open Redstone.Theorems.Pulse

/-- The lever: the input. -/
def lever : Pos := ⟨2, 1, -2⟩

/-- The stone block into which the three branches point. -/
def fanIn : Pos := ⟨0, 1, 0⟩

/-- The note block beside it: the output. -/
def note : Pos := ⟨0, 1, -1⟩

/-- The three branches, in the order in which they fire. -/
def branches : List Pos := [⟨1, 1, 0⟩, ⟨0, 1, 1⟩, ⟨-1, 1, 0⟩]

/-- The observers of the chain, from the lever on, with the side each one faces. -/
def chain : List (Pos × Direction) :=
  [(⟨2, 1, -1⟩, .north), (⟨2, 1, 0⟩, .north), (⟨2, 1, 1⟩, .north), (⟨2, 1, 2⟩, .north),
    (⟨1, 1, 2⟩, .east), (⟨0, 1, 2⟩, .east), (⟨-1, 1, 2⟩, .east), (⟨-2, 1, 2⟩, .east),
    (⟨-2, 1, 1⟩, .south), (⟨-2, 1, 0⟩, .south)]

/-- The circuit, everything off. -/
def circuit : Level :=
  .ofCells ([(⟨2, 0, -2⟩, .plain .stone), (lever, .lever ⟨.floor, .north, false⟩),
      (fanIn, .plain .stone), (note, .note ⟨.harp, 0, false⟩),
      (⟨1, 1, 0⟩, .observer ⟨.east, false⟩), (⟨0, 1, 1⟩, .observer ⟨.south, false⟩),
      (⟨-1, 1, 0⟩, .observer ⟨.west, false⟩)] ++
    chain.map fun (p, d) => (p, .observer ⟨d, false⟩))

/-- The lever on before game tick 1 and off before game tick 27; 52 game ticks. -/
def schedule : Schedule := .first [.use lever .up] 26 ++ .first [.use lever .up] 26

/-- What is observed: which branches are on, and whether the note block is powered; `none`
unless the three branch observers and the note block are in their places, so that a branch
that is off or a note block that is not powered is the block itself, not a missing one. -/
def observe (l : Level) : Option (List Bool × Bool) :=
  match branches.mapM (fun p =>
      match l.blockAt p with
      | .observer s => some s.powered
      | _ => none), l.blockAt note with
  | some bs, .note s => some (bs, s.powered)
  | _, _ => none

/-- The three pulses after a change of the input, after each of 26 game ticks: the first
branch after the game ticks 6 and 7, the second after 14 and 15, the third after 22 and 23,
the note block powered with each. -/
def threePulses : List (Option (List Bool × Bool)) := List.map some <|
  List.replicate 5 ([false, false, false], false) ++
    List.replicate 2 ([true, false, false], true) ++
    List.replicate 6 ([false, false, false], false) ++
    List.replicate 2 ([false, true, false], true) ++
    List.replicate 6 ([false, false, false], false) ++
    List.replicate 2 ([false, false, true], true) ++
    List.replicate 3 ([false, false, false], false)

checkpoints state := schedule from circuit

/-- The circuit as built is at rest, with everything off. -/
theorem circuit_quiescent :
    circuit.Quiescent ∧ observe circuit = some ([false, false, false], false) := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **Switching on gives three pulses.** The output after each of the game ticks 1 to 26. -/
theorem three_pulses_on :
    after observe schedule circuit (List.range' 1 26) = threePulses ∧
      (rules.runSchedule (schedule.take 26) circuit).overflow = false := by
  rw [show List.range' 1 26 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26] from by decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 26
  circuit_decide

assert_standard_axioms three_pulses_on

/-- **Switching off gives three pulses too.** The output after each of the game ticks 27 to 52.
At the end the level has its initial blocks and is at rest. -/
theorem three_pulses_off :
    after observe schedule circuit (List.range' 27 26) = threePulses ∧
      (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [show List.range' 27 26 = [27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42,
    43, 44, 45, 46, 47, 48, 49, 50, 51, 52] from by decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 27 52
  rw [state_run]
  circuit_decide

assert_standard_axioms three_pulses_off

end Redstone.Theorems.Observer.PulseMultiplier
