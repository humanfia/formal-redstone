import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# A comparator combination lock: three levers, one right setting

A lock with three levers `A`, `B`, `C` and a lamp that lights for one setting of the levers
only: `A` on, `B` off, `C` on. The working part is one comparator in comparison mode: its rear
input is lever `A` (through two pieces of dust, so it has strength 14), and its two side
inputs are lever `B` and an inverter of lever `C` (each through one piece of dust, strength
15). A comparator in comparison mode passes its rear input when that is at least as strong as
both sides; since a side of 15 is stronger than the rear's 14, any wrong side blocks it. The
layout is this file's own, built on the comparison of a comparator, which the community uses
for such locks; it is not a design copied from a catalogue.

```
y = 1, seen from above (x to the east, z to the south), on a stone floor at y = 0:

          x = -3  -2  -1   0    1
z = -3:                    S             S stone, with lever C on top of it (y = 2)
z = -2:                    T             T redstone wall torch on the south face of S
z = -1:                    d             d dust
z =  0:       A   d   d    C>   M        A lever   C> comparator, rear west, output east
z =  1:                    d             M redstone lamp: the output
z =  2:                    B             B lever
```

The torch is lit while `C` is off, so `C` off feeds the comparator's north side; `B` on feeds
its south side.

Why dust: a comparator takes its side inputs from the *direct* signal of a lever or a torch
only (`SignalGetter.getControlInputSignal`), and a lever beside it or a torch beside it gives
none; dust gives its power. (A first layout of this file with the lever and the torch right
beside the comparator was open for every setting of `B` and `C`; that is the game's rule, not
the lock's.)

What is proved, for each of the eight settings, starting from the lock at rest with all
levers off and setting the levers in game tick 1 (`unlocks`, `stays_locked`):

* setting `A` on, `B` off, `C` on: the lamp lights after game tick 4 and stays lit;
* **every other setting: the lamp is dark after every one of the game ticks 1 to 12** (it does
  not flash on while the inputs settle), and is in its place;
* in each case the levers show the setting after game tick 12 and the level is then at rest, so
  the lamp stays as it is for ever.

So the truth table is complete for settings made from rest. Changing one lever of a lock that
is already set (a walk through the settings) is not stated.

The level is loaded raw and is at rest.
-/

set_option Elab.async false

namespace Redstone.Theorems.Misc.CombinationLock

open Redstone.Theorems.Pulse

/-- Lever `A`: must be on. -/
def leverA : Pos := ⟨-3, 1, 0⟩

/-- Lever `B`: must be off. -/
def leverB : Pos := ⟨0, 1, 2⟩

/-- Lever `C`: must be on. -/
def leverC : Pos := ⟨0, 2, -3⟩

/-- The comparator. -/
def comparator : Pos := ⟨0, 1, 0⟩

/-- The lamp: the output. -/
def lamp : Pos := ⟨1, 1, 0⟩

/-- The stone floor. -/
def floor : List (Pos × Block) :=
  [-3, -2, -1, 0, 1].flatMap fun x =>
    [-1, 0, 1, 2].map fun z => ((⟨x, 0, z⟩ : Pos), Block.plain .stone)

/-- The lock, all levers off: the torch is lit. -/
def circuit : Level :=
  .ofCells (floor ++ [
    (leverA, .lever ⟨.floor, .north, false⟩),
    (⟨-2, 1, 0⟩, .redstoneWire ⟨.side, .none, 0, .none, .side⟩),
    (⟨-1, 1, 0⟩, .redstoneWire ⟨.side, .none, 0, .none, .side⟩),
    (comparator, .comparator ⟨.west, .compare, false⟩),
    (lamp, .redstoneLamp ⟨false⟩),
    (⟨0, 1, 1⟩, .redstoneWire ⟨.none, .side, 0, .side, .none⟩),
    (leverB, .lever ⟨.floor, .north, false⟩),
    (⟨0, 1, -3⟩, .plain .stone), (leverC, .lever ⟨.floor, .north, false⟩),
    (⟨0, 1, -2⟩, .redstoneWallTorch ⟨.south, true⟩),
    (⟨0, 1, -1⟩, .redstoneWire ⟨.none, .side, 15, .side, .none⟩)])

/-- The levers to use for the setting `a`, `b`, `c` (from all off). -/
def flips (a b c : Bool) : List Input :=
  (if a then [.use leverA .up] else []) ++ (if b then [.use leverB .up] else []) ++
    (if c then [.use leverC .up] else [])

/-- Set the levers in game tick 1, then 11 game ticks more. -/
def setting (a b c : Bool) : Schedule := .first (flips a b c) 12

/-- The eight settings, `A B C` with `T` for on and `F` for off. -/
def setFFF : Schedule := setting false false false
/-- See `setFFF`. -/
def setFFT : Schedule := setting false false true
/-- See `setFFF`. -/
def setFTF : Schedule := setting false true false
/-- See `setFFF`. -/
def setFTT : Schedule := setting false true true
/-- See `setFFF`. -/
def setTFF : Schedule := setting true false false
/-- See `setFFF`. -/
def setTFT : Schedule := setting true false true
/-- See `setFFF`. -/
def setTTF : Schedule := setting true true false
/-- See `setFFF`. -/
def setTTT : Schedule := setting true true true

/-- The lamp (the block itself: a dark lamp is a lamp in its place). -/
def observe (l : Level) : Block := l.blockAt lamp

/-- The three levers, and whether the level is at rest. -/
def settled (l : Level) : Option (Bool × Bool × Bool × Bool) := do
  return (← leverOn l leverA, ← leverOn l leverB, ← leverOn l leverC, decide l.Quiescent)

/-- A dark lamp. -/
abbrev dark : Block := .redstoneLamp ⟨false⟩

/-- A lit lamp. -/
abbrev lit : Block := .redstoneLamp ⟨true⟩

checkpoints fff := setFFF from circuit
checkpoints fft := setFFT from circuit
checkpoints ftf := setFTF from circuit
checkpoints ftt := setFTT from circuit
checkpoints tff := setTFF from circuit
checkpoints tft := setTFT from circuit
checkpoints ttf := setTTF from circuit
checkpoints ttt := setTTT from circuit

/-- The lock as built is at rest, with the lamp dark. -/
theorem circuit_quiescent : circuit.Quiescent ∧ observe circuit = dark := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- The game ticks 1 to 12. -/
theorem ticks : List.range' 1 12 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide

/-- **The right setting opens the lock.** `A` on, `B` off, `C` on: the lamp is dark after game
ticks 1 to 3 and lit from game tick 4 on; after game tick 12 the levers are so set and the
level is at rest. -/
theorem unlocks :
    after observe setTFT circuit (List.range' 1 12) =
        List.replicate 3 dark ++ List.replicate 9 lit ∧
      settled (rules.runSchedule setTFT circuit) = some (true, false, true, true) ∧
      (rules.runSchedule setTFT circuit).overflow = false := by
  simp only [ticks, after, List.map_cons, List.map_nil]
  rw_runs tft 1 12
  rw [tft_run]
  circuit_decide

assert_standard_axioms unlocks

/-- **Every wrong setting keeps the lock shut.** For each of the seven other settings the lamp
is dark after every one of the game ticks 1 to 12; after game tick 12 the levers show the
setting and the level is at rest. -/
theorem stays_locked :
    after observe setFFF circuit (List.range' 1 12) = List.replicate 12 dark ∧
      settled (rules.runSchedule setFFF circuit) = some (false, false, false, true) ∧
      after observe setFFT circuit (List.range' 1 12) = List.replicate 12 dark ∧
      settled (rules.runSchedule setFFT circuit) = some (false, false, true, true) ∧
      after observe setFTF circuit (List.range' 1 12) = List.replicate 12 dark ∧
      settled (rules.runSchedule setFTF circuit) = some (false, true, false, true) ∧
      after observe setFTT circuit (List.range' 1 12) = List.replicate 12 dark ∧
      settled (rules.runSchedule setFTT circuit) = some (false, true, true, true) ∧
      after observe setTFF circuit (List.range' 1 12) = List.replicate 12 dark ∧
      settled (rules.runSchedule setTFF circuit) = some (true, false, false, true) ∧
      after observe setTTF circuit (List.range' 1 12) = List.replicate 12 dark ∧
      settled (rules.runSchedule setTTF circuit) = some (true, true, false, true) ∧
      after observe setTTT circuit (List.range' 1 12) = List.replicate 12 dark ∧
      settled (rules.runSchedule setTTT circuit) = some (true, true, true, true) ∧
      (rules.runSchedule setFFF circuit).overflow = false ∧
      (rules.runSchedule setFFT circuit).overflow = false ∧
      (rules.runSchedule setFTF circuit).overflow = false ∧
      (rules.runSchedule setFTT circuit).overflow = false ∧
      (rules.runSchedule setTFF circuit).overflow = false ∧
      (rules.runSchedule setTTF circuit).overflow = false ∧
      (rules.runSchedule setTTT circuit).overflow = false := by
  simp only [ticks, after, List.map_cons, List.map_nil]
  rw_runs fff 1 12
  rw_runs fft 1 12
  rw_runs ftf 1 12
  rw_runs ftt 1 12
  rw_runs tff 1 12
  rw_runs ttf 1 12
  rw_runs ttt 1 12
  rw [fff_run, fft_run, ftf_run, ftt_run, tff_run, ttf_run, ttt_run]
  circuit_decide

assert_standard_axioms stays_locked

/-- The lamp and the flag `overflow` after `n` further game ticks of a run. -/
def later (n : ℕ) (s : Schedule) : Block × Bool :=
  ((rules.steps n (rules.runSchedule s circuit)).blockAt lamp,
    (rules.steps n (rules.runSchedule s circuit)).overflow)

/-- The lamp and `overflow` of a level that is at rest do not change. -/
theorem later_of_quiescent {n : ℕ} {s : Schedule} {l : Level}
    (hrun : rules.runSchedule s circuit = l) (h : l.Quiescent) :
    later n s = (l.blockAt lamp, l.overflow) := by
  rw [later, hrun, rules.blockAt_steps_of_quiescent h, rules.overflow_steps_of_quiescent h]

assert_standard_axioms later_of_quiescent

/-- **The lamp for ever.** After the levers are set, the lamp stays as it is for every number of
further game ticks, lit for the right setting and dark for every other, and the model reaches
no bound. -/
theorem for_ever (n : ℕ) :
    later n setTFT = (lit, false) ∧ later n setFFF = (dark, false) ∧
      later n setFFT = (dark, false) ∧ later n setFTF = (dark, false) ∧
      later n setFTT = (dark, false) ∧ later n setTFF = (dark, false) ∧
      later n setTTF = (dark, false) ∧ later n setTTT = (dark, false) := by
  rw [later_of_quiescent tft_run (by circuit_decide),
    later_of_quiescent fff_run (by circuit_decide), later_of_quiescent fft_run (by circuit_decide),
    later_of_quiescent ftf_run (by circuit_decide), later_of_quiescent ftt_run (by circuit_decide),
    later_of_quiescent tff_run (by circuit_decide), later_of_quiescent ttf_run (by circuit_decide),
    later_of_quiescent ttt_run (by circuit_decide)]
  circuit_decide

assert_standard_axioms for_ever

end Redstone.Theorems.Misc.CombinationLock
